open Ast
open Elang
open Prog
open Report
open Options
open Elang_print
open Utils

let tag_is_binop =
  function
    Tadd -> true
  | Tsub -> true
  | Tmul -> true
  | Tdiv -> true
  | Tmod -> true
  | Txor -> true
  | Tcle -> true
  | Tclt -> true
  | Tcge -> true
  | Tcgt -> true
  | Tceq -> true
  | Tne  -> true
  | _    -> false

let binop_of_tag =
  function
    Tadd -> Eadd
  | Tsub -> Esub
  | Tmul -> Emul
  | Tdiv -> Ediv
  | Tmod -> Emod
  | Txor -> Exor
  | Tcle -> Ecle
  | Tclt -> Eclt
  | Tcge -> Ecge
  | Tcgt -> Ecgt
  | Tceq -> Eceq
  | Tne -> Ecne
  | _ -> assert false

(* [make_eexpr_of_ast a] builds an expression corresponding to a tree [a]. If
   the tree is not well-formed, fails with an [Error] message. *)
let rec make_eexpr_of_ast (typ_var : (string, unit) Hashtbl.t) (a: tree) : expr res =
  let res =
    match a with
    | Node(t, [e1; e2]) when tag_is_binop t ->
      make_eexpr_of_ast typ_var e1 >>= fun e1 ->
      make_eexpr_of_ast typ_var e2 >>= fun e2 ->
      OK (Ebinop (binop_of_tag t, e1, e2))
    | Node(Tneg, [e]) ->
      make_eexpr_of_ast typ_var e >>= fun e ->
      OK (Eunop (Eneg, e))
    | IntLeaf i -> OK (Eint i)
    | StringLeaf x ->
      if Hashtbl.mem typ_var x
      then OK (Evar x)
      else Error (Printf.sprintf "Unknown variable %s" x)
    | _ -> Error (Printf.sprintf "Unacceptable ast in make_eexpr_of_ast %s"
                    (string_of_ast a))
  in
  match res with
    OK o -> res
  | Error msg -> Error (Format.sprintf "In make_eexpr_of_ast %s:\n%s"
                          (string_of_ast a) msg)

let rec make_einstr_of_ast (typ_var : (string, unit) Hashtbl.t) (a: tree) : instr res =
  let res =
    match a with
    | Node(Tassign, [StringLeaf x; e]) ->
      make_eexpr_of_ast typ_var e >>= fun e ->
      Hashtbl.replace typ_var x ();
      OK (Iassign (x, e))
    | Node(Tif, [c; i1; i2]) ->
      make_eexpr_of_ast typ_var c >>= fun c ->
      make_einstr_of_ast typ_var i1 >>= fun i1 ->
      make_einstr_of_ast typ_var i2 >>= fun i2 ->
      OK (Iif (c, i1, i2))
    | Node(Twhile, [c; i]) ->
      make_eexpr_of_ast typ_var c >>= fun c ->
      make_einstr_of_ast typ_var i >>= fun i ->
      OK (Iwhile (c, i))
    | Node(Tblock, l) ->
      list_map_res (make_einstr_of_ast typ_var) l >>= fun l ->
      OK (Iblock l)
    | Node(Treturn, [e]) ->
      make_eexpr_of_ast typ_var e >>= fun e ->
      OK (Ireturn e)
    | Node(Tprint, [e]) ->
      make_eexpr_of_ast typ_var e >>= fun e ->
      OK (Iprint e)
    | _ -> Error (Printf.sprintf "Unacceptable ast in make_einstr_of_ast %s"
                    (string_of_ast a))
  in
  match res with
    OK o -> res
  | Error msg -> Error (Format.sprintf "In make_einstr_of_ast %s:\n%s"
                          (string_of_ast a) msg)

let make_ident (a: tree) : string res =
  match a with
  | Node (Targ, [s]) ->
    OK (string_of_stringleaf s)
  | a -> Error (Printf.sprintf "make_ident: unexpected AST: %s"
                  (string_of_ast a))

let make_fundef_of_ast (a: tree) : (string * efun) res =
  match a with
  | Node (Tfundef, [StringLeaf fname; Node (Tfunargs, fargs); fbody]) ->
    list_map_res make_ident fargs >>= fun fargs ->
    let typ_var = Hashtbl.create 17 in
    List.iter (fun x -> Hashtbl.replace typ_var x ()) fargs;
    make_einstr_of_ast typ_var fbody >>= fun fbody ->
    OK (fname, { funargs = fargs; funbody = fbody })
  | _ ->
    Error (Printf.sprintf "make_fundef_of_ast: Expected a Tfundef, got %s."
             (string_of_ast a))

let make_eprog_of_ast (a: tree) : eprog res =
  match a with
  | Node (Tlistglobdef, []) ->
    Error "Cannot generate an empty E program."
  | Node (Tlistglobdef, l) ->
    list_map_res (fun a -> make_fundef_of_ast a >>= fun (fname, efun) -> OK (fname, Gfun efun)) l
  | _ ->
    Error (Printf.sprintf "make_fundef_of_ast: Expected a Tlistglobdef, got %s."
             (string_of_ast a))

let pass_elang ast =
  match make_eprog_of_ast ast with
  | Error msg ->
    record_compile_result ~error:(Some msg) "Elang";
    Error msg
  | OK  ep ->
    record_compile_result "Elang";
    OK ep
