(* The measurement loop shared by the parser runtime benchmarks.

   A benchmark executable performs [units] independent parses per pass
   (one per input sentence) and repeats the pass [repeats] times. Every
   parse is timed on its own, so that the verification of its result,
   which takes place between two parses, is excluded from the timings.
   The verification must not allocate on the OCaml heap, because the GC
   counters are sampled around the whole loop. *)

(* The result of a parse, as reported by the API under test. A rejection
   carries the start and end positions of the offending token. *)

type 'a result =
  | Accepted of 'a
  | Rejected of Lexing.position * Lexing.position

(* The outcome of a parse, as recorded and compared by the drivers. A
   syntax error carries the index of the offending token. *)

type 'a outcome =
  | Value of 'a
  | Syntax_error of int

(* A verification failure is fatal. The exit code 3 is not used by the
   OCaml runtime, so the harness can tell a failed verification apart
   from an uncaught exception. *)

let fail format =
  Printf.ksprintf (fun message ->
    prerr_endline ("benchmark verification failed: " ^ message);
    exit 3
  ) format

(* [peak_rss_kib()] is the peak resident set size of this process, in KiB,
   or 0 if the kernel does not expose it. It is read in the process itself
   because the figure that a parent obtains via [wait4] is bounded below
   by the parent's own size at the time of the fork. *)

let peak_rss_kib () =
  match open_in "/proc/self/status" with
  | exception Sys_error _ -> 0
  | channel ->
      let rec scan () =
        match input_line channel with
        | exception End_of_file -> 0
        | line ->
            match Scanf.sscanf line "VmHWM: %d kB" (fun kib -> kib) with
            | kib -> kib
            | exception (Scanf.Scan_failure _ | Failure _ | End_of_file) ->
                scan ()
      in
      let kib = scan () in
      close_in channel;
      kib

(* [measure ~repeats ~units ~tokens ~rejected ~digest ~run ~check] runs the
   timed loop and prints one line of JSON on the standard output channel.

   [run i] performs parse number [i] and returns its result. [check i v]
   verifies this result; it must not allocate. [tokens] is the number of
   tokens consumed by one pass, and [rejected] is the number of parses of
   one pass that end with a syntax error. [digest] identifies the verified
   reference results, so that the harness can compare them across
   executables.

   The numbers of allocated words come from [Gc.counters], which is exact.
   In OCaml 5, the corresponding fields of [Gc.quick_stat] advance only when
   a minor collection takes place, so their difference can miss up to one
   minor heap of allocation. *)

let measure ~repeats ~units ~tokens ~rejected ~digest
    ~(run : int -> 'a) ~(check : int -> 'a -> unit) =
  Gc.full_major ();
  let before = Gc.quick_stat () in
  let minor0, promoted0, major0 = Gc.counters () in
  let cpu = ref 0.0 and wall = ref 0.0 and best = ref infinity in
  for _ = 1 to repeats do
    let pass = ref 0.0 in
    for i = 0 to units - 1 do
      let wall0 = Unix.gettimeofday () in
      let cpu0 = Sys.time () in
      let v = run i in
      let cpu1 = Sys.time () in
      let wall1 = Unix.gettimeofday () in
      pass := !pass +. (cpu1 -. cpu0);
      wall := !wall +. (wall1 -. wall0);
      check i v
    done;
    cpu := !cpu +. !pass;
    if !pass < !best then best := !pass
  done;
  let minor1, promoted1, major1 = Gc.counters () in
  let after = Gc.quick_stat () in
  Printf.printf
    "{\"units\": %d, \"repeats\": %d, \"tokens\": %d, \"rejected\": %d, \
      \"digest\": \"%s\", \
      \"cpu_seconds\": %.9f, \"best_pass_cpu_seconds\": %.9f, \
      \"wall_seconds\": %.9f, \"word_bytes\": %d, \
      \"minor_words\": %.0f, \"promoted_words\": %.0f, \"major_words\": %.0f, \
      \"minor_collections\": %d, \"major_collections\": %d, \
      \"compactions\": %d, \"top_heap_words\": %d, \"peak_rss_kib\": %d}\n"
    units repeats tokens rejected digest
    !cpu !best !wall (Sys.word_size / 8)
    (minor1 -. minor0)
    (promoted1 -. promoted0)
    (major1 -. major0)
    (after.Gc.minor_collections - before.Gc.minor_collections)
    (after.Gc.major_collections - before.Gc.major_collections)
    (after.Gc.compactions - before.Gc.compactions)
    after.Gc.top_heap_words
    (peak_rss_kib ())

(* [digest_of_value v] is a digest of the structure of [v]. Sharing is
   ignored, so two structurally equal values have the same digest. *)

let digest_of_value v =
  Digest.to_hex (Digest.string (Marshal.to_string v [Marshal.No_sharing]))
