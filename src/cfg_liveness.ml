open Cfg
module Set = Collections.StringSet

(* Liveness analysis*)

(* [vars_in_expr e] returns the set of variables that appear in [e].*)
let rec vars_in_expr (e: expr) =
  match e with
  | Eint _ -> Set.empty
  | Evar x -> Set.singleton x
  | Ebinop (_, e1, e2) -> Set.union (vars_in_expr e1) (vars_in_expr e2)
  | Eunop (_, e1) -> vars_in_expr e1

(* [live_after_node cfg n] returns all live variables after the
   node [n] in a CFG [cfg]. [lives] is the current state of the analysis,
   that is to say a table whose keys are node identifiers of the CFG and
   the values are the sets of live variables before each node.*)
let live_after_node cfg n (lives: (int, Set.t) Hashtbl.t) : Set.t =
  Collections.IntSet.fold
    (fun s acc ->
       let in_s = match Hashtbl.find_opt lives s with
       |Some v -> v
       |None -> Set.empty
       in
       Set.union acc in_s)
    (succs cfg n)
    Set.empty

(* [live_cfg_node node live_after] returns all live variables
   before a node [node], given the set [live_after] of variables
   alive after this node.*)
let live_cfg_node (node: cfg_node) (live_after: Set.t) =
  match node with
  | Cassign (x, e, _) -> 
   let out_sans_x = Set.remove x live_after in
   Set.union (vars_in_expr e) out_sans_x
  | Cprint (e, _) -> Set.union (vars_in_expr e) live_after
  | Creturn e -> Set.union (vars_in_expr e) live_after
  | Ccmp (e, _, _) -> Set.union (vars_in_expr e) live_after
  | Cnop _ -> live_after

(* [live_cfg_nodes cfg lives] performs one iteration of the fixed point calculation.

   This function updates the current analysis state [lives] and returns a
   boolean indicating whether the computation progressed during this iteration
   (i.e. whether the set of live variables before at least one node changed). *)
let live_cfg_nodes cfg (lives : (int, Set.t) Hashtbl.t) =
  let changed = ref false in
  Hashtbl.iter
    (fun n node ->
       let out_n = live_after_node cfg n (lives) in
       let new_in = live_cfg_node node out_n in
       let old_in = match Hashtbl.find_opt lives n with
       | Some v -> v
       | None -> Set.empty
       in
       if not(Set.equal new_in old_in) then changed := true;
       Hashtbl.replace lives n new_in)
    cfg;
  !changed

(* [live_cfg_fun f] calculates the set of live variables before each node
   of the CFG by iterating [live_cfg_nodes] until a fixed point is reached.
   *)
let live_cfg_fun (f: cfg_fun) : (int, Set.t) Hashtbl.t =
  let lives = Hashtbl.create 17 in
  while live_cfg_nodes f.cfgfunbody lives do
   ()
  done;
 lives
