# rocq-minicalc : a little demo of Lexing/Parsing in Rocq

Pierre Letouzey, 2019

License: CC0

This is a toy demo of the Rocq backend of `menhir`.

This micro-grammar recognizes arithmetic expressions : numbers, idents, `+` `*` `-` `/` and parentheses.
We provide a hand-written lexer and an example that displays `OK` during compilation.
Run `make test` to compile regression proofs for the completeness certificate,
arithmetic precedence and associativity, the remaining input after an accepted
prefix, syntax rejection, fuel exhaustion, and the safety validator's state
prefix checks.
A second grammar exercises nullable productions with multiple start symbols.

The completeness tests exercise missing and repeated cache identifiers.
An altered certificate with empty lookahead lists must fail validation.
