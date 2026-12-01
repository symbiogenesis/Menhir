open MenhirSdk

let check_deterministic () =
  let module G = Cmly_read.Read (struct
    let filename = "grammar.cmly"
  end) in
  let has_rule name syntax =
    List.exists (fun (n, _) -> n = name) (G.Surface.Syntax.rules syntax)
  in
  assert (has_rule "binop" G.Surface.before_inlining);
  assert (not (has_rule "binop" G.Surface.postprocessed));

  let silent_trans_right = ref 0 in
  let silent_trans_left = ref 0 in
  let silent_red = ref 0 in
  let severe_red = ref 0 in
  let extra_red = ref 0 in

  G.Lr1.iter (fun s ->
    List.iter (fun (_t, target) ->
      match target with
      | Either.Right _lr1 -> incr silent_trans_right
      | Either.Left lr0 ->
          (* Check the LR(0) core is a valid index. *)
          ignore (G.Lr0.items lr0);
          incr silent_trans_left
    ) (G.Lr1.silent_transition_conflicts s);
    List.iter (fun (_t, prods) ->
      assert (prods <> []);
      incr silent_red
    ) (G.Lr1.silent_reduction_conflicts s);
    List.iter (fun (_t, prods) ->
      assert (prods <> []);
      incr severe_red
    ) (G.Lr1.severe_reduction_conflicts s);
    List.iter (fun (_t, prod) ->
      (* Every extra reduction must also be present in get_reductions. *)
      assert (List.exists (fun (_t', p') -> G.Production.equal prod p')
                (G.Lr1.get_reductions s));
      incr extra_red
    ) (G.Lr1.extra_reductions s)
  );

  assert (!silent_trans_right > 0);
  assert (!silent_trans_left > 0);
  assert (!silent_red > 0);
  assert (!severe_red > 0);
  assert (!extra_red > 0)

let check_glr () =
  let module G = Cmly_read.Read (struct
    let filename = "glr_grammar.cmly"
  end) in
  let multi_reduce = ref false in
  G.Lr1.iter (fun s ->
    let reds = G.Lr1.get_reductions s in
    let by_term = Hashtbl.create 8 in
    List.iter (fun (t, p) ->
      let cur = try Hashtbl.find by_term t with Not_found -> [] in
      Hashtbl.replace by_term t (p :: cur)
    ) reds;
    Hashtbl.iter (fun _t ps ->
      if List.length ps > 1 then multi_reduce := true
    ) by_term;
    assert (G.Lr1.severe_reduction_conflicts s = [])
  );
  assert !multi_reduce

let () =
  check_deterministic ();
  check_glr ()
