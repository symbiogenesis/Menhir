"""The inputs of the runtime suite. They are generated once and shared by all builds."""

from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
from pathlib import Path

from harness import BenchmarkError, Build, file_digest, run


@dataclass(frozen=True)
class Input:
    arguments: tuple  # the command-line arguments that precede the number of passes
    label: str  # for the tables
    description: str  # for the notes
    sha256: dict  # the digest of every input file


class Random:
    """A linear congruential generator, so that the inputs do not depend on Python's."""

    def __init__(self, seed: int):
        self.state = seed

    def below(self, bound: int) -> int:
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) % 2**64
        return (self.state >> 33) % bound


# ------------------------------------------------------------------------------
# Random sentences, produced by `menhir --random-sentence`, as in benchmarks/Makefile.


SENTENCES = {}


def sentences(build: Build, grammar, seeds, length: int, where: Path, jobs: int) -> list:
    """Random sentences of a grammar, as lists of token names. They are generated once."""
    key = (grammar.name, tuple(seeds), length)
    if key not in SENTENCES:
        SENTENCES[key] = generate_sentences(build, grammar, seeds, length, where, jobs)
    return SENTENCES[key]


def generate_sentences(build: Build, grammar, seeds, length: int, where: Path, jobs: int) -> list:
    def sentence(seed):
        completed = run(
            [build.menhir, grammar.directory / "parser.mly", "--random-sentence", "main",
             "--random-seed", seed, "--random-sentence-length", length],
            where,
        )
        words = completed.stdout.decode().split()
        if not words or words[0] != "main:":
            raise BenchmarkError(f"unexpected output of --random-sentence for {grammar.name}")
        return words[1:]

    with ThreadPoolExecutor(max_workers=jobs) as pool:
        return list(pool.map(sentence, seeds))


def mutate(sentence: list, rng: Random) -> list:
    """Damage a sentence in one place. Its last token, which ends the input, stays last."""
    mutated = list(sentence)
    if len(mutated) < 4:
        return mutated
    operation = rng.below(3)
    if operation == 0:
        del mutated[rng.below(len(mutated) - 1)]
    elif operation == 1:
        index = rng.below(len(mutated) - 1)
        mutated.insert(index, mutated[index])
    else:
        index = rng.below(len(mutated) - 2)
        mutated[index], mutated[index + 1] = mutated[index + 1], mutated[index]
    return mutated


# ------------------------------------------------------------------------------
# Lines of arithmetic, some of which contain a syntax error, for the grammar `recovery`.


def expression(rng: Random, depth: int) -> list:
    choice = rng.below(10)
    if depth == 0 or choice < 3:
        return ["INT"]
    if choice < 5:
        return ["LPAREN", *expression(rng, depth - 1), "RPAREN"]
    if choice < 6:
        return ["MINUS", *expression(rng, depth - 1)]
    operator = ("PLUS", "MINUS", "TIMES", "DIV")[rng.below(4)]
    return [*expression(rng, depth - 1), operator, *expression(rng, depth - 1)]


def lines(count: int, damaged_one_in: int) -> tuple:
    """Lines of arithmetic. An unmatched RPAREN is inserted in some of them.

    An unmatched closing parenthesis is always rejected where it stands or at
    a later closing parenthesis, never at the end of the line; the oracle of
    the grammar `recovery` relies on this.
    """
    rng = Random(2026)
    tokens, damaged = [], 0
    for _ in range(count):
        line = expression(rng, 6)
        if rng.below(damaged_one_in) == 0:
            line.insert(rng.below(len(line) + 1), "RPAREN")
            damaged += 1
        tokens += [*line, "EOL"]
    tokens.append("EOF")
    return tokens, damaged


# ------------------------------------------------------------------------------
# JSON text, for the end-to-end workload.


WORDS = (
    "alpha", "beta", "gamma", "delta", "parser", "state", "token", "reduce", "shift",
    "lookahead", "automaton", "grammar", "menhir", "stack", "goto", "item",
)
ESCAPES = (('\\"', '"'), ("\\\\", "\\"), ("\\n", "\n"), ("\\t", "\t"), ("\\/", "/"))


class JsonWriter:
    """Writes JSON text and records what a correct parser must find in it."""

    def __init__(self, seed: int):
        self.rng = Random(seed)
        self.parts = []
        self.summary = dict.fromkeys(
            ("tokens", "objects", "arrays", "strings", "ints", "floats", "bools", "nulls",
             "fields", "int_sum", "string_bytes"), 0)

    def token(self, text: str) -> None:
        self.parts.append(text)
        self.summary["tokens"] += 1

    def space(self, text: str) -> None:
        self.parts.append(text)

    def string(self) -> None:
        encoded, decoded = [], 0
        for index in range(1 + self.rng.below(4)):
            if index > 0:
                encoded.append(" ")
                decoded += 1
            if self.rng.below(8) == 0:
                escape, character = ESCAPES[self.rng.below(len(ESCAPES))]
                encoded.append(escape)
                decoded += len(character)
            word = WORDS[self.rng.below(len(WORDS))]
            encoded.append(word)
            decoded += len(word)
        self.token('"' + "".join(encoded) + '"')
        self.summary["string_bytes"] += decoded

    def value(self, depth: int, indent: str) -> None:
        choice = self.rng.below(12)
        if depth > 0 and choice < 2:
            self.object(depth - 1, indent, 1 + self.rng.below(5))
        elif depth > 0 and choice < 4:
            self.summary["arrays"] += 1
            self.token("[")
            for index in range(self.rng.below(7)):
                if index > 0:
                    self.token(",")
                    self.space(" ")
                self.value(depth - 1, indent)
            self.token("]")
        elif choice < 6:
            self.summary["strings"] += 1
            self.string()
        elif choice < 9:
            number = self.rng.below(2_000_000) - 1_000_000
            self.summary["ints"] += 1
            self.summary["int_sum"] += number
            self.token(str(number))
        elif choice < 10:
            self.summary["floats"] += 1
            sign = "-" if self.rng.below(4) == 0 else ""
            exponent = ("", "e3", "E-2", "e+1")[self.rng.below(4)]
            self.token(f"{sign}{self.rng.below(10_000)}.{self.rng.below(1000):03d}{exponent}")
        elif choice < 11:
            self.summary["bools"] += 1
            self.token(("true", "false")[self.rng.below(2)])
        else:
            self.summary["nulls"] += 1
            self.token("null")

    def object(self, depth: int, indent: str, fields: int) -> None:
        self.summary["objects"] += 1
        self.token("{")
        inner = indent + "  "
        for index in range(fields):
            if index > 0:
                self.token(",")
            self.space("\n" + inner)
            self.summary["fields"] += 1
            self.string()
            self.token(":")
            self.space(" ")
            self.value(depth, inner)
        self.space("\n" + indent)
        self.token("}")

    def document(self, records: int) -> str:
        self.summary["arrays"] += 1
        self.token("[")
        for index in range(records):
            if index > 0:
                self.token(",")
            self.space("\n  ")
            self.object(3, "  ", 2 + self.rng.below(5))
        self.space("\n")
        self.token("]")
        self.space("\n")
        self.summary["tokens"] += 1  # the end of the input
        return "".join(self.parts)


# ------------------------------------------------------------------------------
# The synthetic GLR grammar and its workloads.


def write_synthetic_grammar(path: Path) -> None:
    # The 2,000 alternatives that no input uses make the automaton large
    # without changing how many tokens the workloads read.
    alternatives = range(2_000)
    grammar = ["%token A PLUS P EOF AMB ISL LP RP"]
    grammar += [f"%token B{i}" for i in alternatives]
    grammar += ["%start <int> main", "%type <int> run expr items", "%%", "main:"]
    grammar += [
        "| n = run EOF { n }",
        "| AMB n = expr EOF { n }",
        "| ISL n = items EOF { n }",
    ]
    grammar += [f"| B{i} EOF {{ 0 }}" for i in alternatives]
    grammar += [
        "%merge { fun _ _ -> assert false }",
        "run: A { 1 } | n = run A { n + 1 }",
        "%merge { fun _ _ -> assert false }",
        "items: { 0 } | n = items A { n + 1 } | n = items LP e = expr RP { n + e }",
        "%merge { fun _ _ -> assert false }",
        "expr:",
        "| A { 1 }",
        "| l = expr PLUS r = expr { l * r }",
        "| l = expr PLUS" + " P" * 16 + " r = expr { l * r }",
        "%merge { ( + ) }",
    ]
    path.write_text("\n".join(grammar) + "\n", encoding="utf-8")


# For every synthetic workload: its label, the number of parses per timed pass,
# and the number of passes.
SYNTHETIC = {
    "short": ("per-parse setup cost: 2-token input, automaton with 2,000 unused alternatives",
              20_000, 5),
    "long": ("deterministic: 100,001 tokens", 1, 20),
    "fork": ("ambiguous: 100 operands, every bracketing valid", 1, 4),
    "fork-long": ("ambiguous: 100 operands, 16 padding tokens per operator", 1, 4),
    "islands": ("into and out of ambiguity: 2,000 ambiguous islands of 5 operands "
                "between deterministic runs of 20 tokens", 1, 20),
}
SYNTHETIC_REPEATS = {kind: repeats for kind, (_, _, repeats) in SYNTHETIC.items()}


# ------------------------------------------------------------------------------


def write(path: Path, text: str) -> str:
    path.write_text(text, encoding="utf-8", newline="\n")
    return file_digest(path)


def make(build: Build, grammar, kind: str, directory: Path, jobs: int) -> Input:
    """Create the input `kind` of a grammar, using `build` where Menhir is needed."""
    if grammar.name == "synthetic":
        description, batch, _ = SYNTHETIC[kind]
        return Input((kind, str(batch)), description, description, {})

    where = directory / grammar.name
    where.mkdir(parents=True, exist_ok=True)
    path = where / f"{kind}.tokens"

    if kind == "large":
        (sentence,) = sentences(build, grammar, [0], 100_000, where, jobs)
        digest = write(path, " ".join(sentence) + "\n")
        return Input(
            (str(path),), "1 sentence of 100k tokens",
            "one random sentence with a goal length of 100,000 tokens "
            "(`menhir --random-sentence main --random-seed 0`)",
            {path.name: digest},
        )
    if kind in ("small", "errors"):
        small = sentences(build, grammar, range(100), 1_000, where, jobs)
        if kind == "small":
            digest = write(path, "".join(" ".join(sentence) + "\n" for sentence in small))
            return Input(
                (str(path),), "100 sentences of 1k tokens",
                "100 random sentences with a goal length of 1,000 tokens (seeds 0 to 99), "
                "each parsed separately",
                {path.name: digest},
            )
        rng = Random(37749)
        damaged = [mutate(sentence, rng) for sentence in small]
        digest = write(path, "".join(" ".join(sentence) + "\n" for sentence in damaged))
        return Input(
            (str(path),), "100 damaged sentences of 1k tokens",
            "the same 100 sentences after deleting, duplicating or swapping one token in each; "
            "a parse ends at the first syntax error, and tokens are counted up to that point",
            {path.name: digest},
        )
    if kind == "lines":
        tokens, damaged = lines(4_000, 5)
        digest = write(path, " ".join(tokens) + "\n")
        return Input(
            (str(path),), f"4,000 lines, {damaged} with a syntax error",
            f"4,000 lines of arithmetic ({len(tokens):,} tokens); an unmatched closing parenthesis "
            f"is inserted in {damaged} of them, and the parser must skip each damaged line",
            {path.name: digest},
        )
    if kind == "text":
        writer = JsonWriter(9)
        text = writer.document(4_000)
        path = where / "document.json"
        expectations = where / "document.expected"
        digests = {
            path.name: write(path, text),
            expectations.name: write(
                expectations, "".join(f"{name} {count}\n" for name, count in writer.summary.items())),
        }
        return Input(
            (str(path), str(expectations)),
            f"JSON text, {len(text.encode()) / 1e6:.1f} MB",
            f"a JSON document of {len(text.encode()):,} bytes and {writer.summary['tokens']:,} tokens, "
            "read by an ocamllex lexer that maintains line numbers; the semantic actions store "
            "the location of every value and key",
            digests,
        )
    raise BenchmarkError(f"unknown input {kind} for {grammar.name}")
