tokens SYM_EOF SYM_IDENTIFIER<string> SYM_INTEGER<int> SYM_PLUS SYM_MINUS SYM_ASTERISK SYM_DIV SYM_MOD
tokens SYM_LPARENTHESIS SYM_RPARENTHESIS SYM_LBRACE SYM_RBRACE
tokens SYM_ASSIGN SYM_SEMICOLON SYM_RETURN SYM_IF SYM_WHILE SYM_ELSE SYM_COMMA SYM_PRINT
tokens SYM_EQUALITY SYM_NOTEQ SYM_LT SYM_LEQ SYM_GT SYM_GEQ
non-terminals S<tree> INSTR<tree> INSTRS<tree list> LINSTRS<tree list> ELSE<tree> EXPR<tree> FACTOR<tree>
non-terminals LPARAMS<tree list> REST_PARAMS<tree list>
non-terminals IDENTIFIER<tree> INTEGER<tree>
non-terminals FUNDEF<tree> FUNDEFS<tree list>
non-terminals ADD_EXPRS<(tag * tree) list> ADD_EXPR<tree>
non-terminals MUL_EXPRS<(tag * tree) list> MUL_EXPR<tree>
non-terminals CMP_EXPRS<(tag * tree) list> CMP_EXPR<tree>
non-terminals EQ_EXPRS<(tag * tree) list> EQ_EXPR<tree>
axiom S
{

  open Symbols
  open Ast
  open Utils

  (* The tail non-terminals collect operators from left to right.  Folding
     from the first term therefore gives the required left associativity. *)
  let resolve_associativity term other =
    List.fold_left
      (fun acc (operator, operand) -> Node (operator, [acc; operand]))
      term other

}

rules
S -> FUNDEFS SYM_EOF { Node (Tlistglobdef, $1) }

FUNDEFS -> FUNDEF FUNDEFS { $1 :: $2 }
FUNDEFS -> { [] }

FUNDEF -> IDENTIFIER SYM_LPARENTHESIS LPARAMS SYM_RPARENTHESIS SYM_LBRACE INSTRS SYM_RBRACE
  { Node (Tfundef, [Node (Tfunname, [$1]);
                     Node (Tfunargs, $3);
                     Node (Tfunbody, $6)]) }

LPARAMS -> IDENTIFIER REST_PARAMS { Node (Targ, [$1]) :: $2 }
LPARAMS -> { [] }

REST_PARAMS -> SYM_COMMA IDENTIFIER REST_PARAMS { Node (Targ, [$2]) :: $3 }
REST_PARAMS -> { [] }

INSTRS -> INSTR LINSTRS { $1 :: $2 }

LINSTRS -> INSTR LINSTRS { $1 :: $2 }
LINSTRS -> { [] }

INSTR -> SYM_LBRACE LINSTRS SYM_RBRACE
  { Node (Tblock, $2) }

INSTR -> IDENTIFIER SYM_ASSIGN EXPR SYM_SEMICOLON
  { Node (Tassign, [Node (Tassignvar, [$1]); $3]) }

INSTR -> SYM_RETURN EXPR SYM_SEMICOLON
  { Node (Treturn, [$2]) }

INSTR -> SYM_PRINT SYM_LPARENTHESIS EXPR SYM_RPARENTHESIS SYM_SEMICOLON
  { Node (Tprint, [$3]) }

INSTR -> SYM_IF SYM_LPARENTHESIS EXPR SYM_RPARENTHESIS SYM_LBRACE INSTRS SYM_RBRACE ELSE
       { Node (Tif, [$3; Node(Tblock, $6); $8]) }

INSTR -> SYM_WHILE SYM_LPARENTHESIS EXPR SYM_RPARENTHESIS INSTR
  { Node (Twhile, [$3; $5]) }

ELSE -> SYM_ELSE SYM_LBRACE LINSTRS SYM_RBRACE
  { Node (Tblock, $3) }
ELSE -> { NullLeaf }

IDENTIFIER -> SYM_IDENTIFIER { StringLeaf $1 }

INTEGER -> SYM_INTEGER { IntLeaf $1 }

EXPR -> EQ_EXPR EQ_EXPRS
  { resolve_associativity $1 $2 }

EQ_EXPR -> CMP_EXPR { $1 }

EQ_EXPRS -> SYM_EQUALITY CMP_EXPR EQ_EXPRS { (Tceq, $2) :: $3 }
EQ_EXPRS -> SYM_NOTEQ CMP_EXPR EQ_EXPRS { (Tne, $2) :: $3 }
EQ_EXPRS -> { [] }

CMP_EXPR -> ADD_EXPR CMP_EXPRS
  { resolve_associativity $1 $2 }

CMP_EXPRS -> SYM_LT ADD_EXPR CMP_EXPRS { (Tclt, $2) :: $3 }
CMP_EXPRS -> SYM_LEQ ADD_EXPR CMP_EXPRS { (Tcle, $2) :: $3 }
CMP_EXPRS -> SYM_GT ADD_EXPR CMP_EXPRS { (Tcgt, $2) :: $3 }
CMP_EXPRS -> SYM_GEQ ADD_EXPR CMP_EXPRS { (Tcge, $2) :: $3 }
CMP_EXPRS -> { [] }

ADD_EXPR -> MUL_EXPR ADD_EXPRS
  { resolve_associativity $1 $2 }

ADD_EXPRS -> SYM_PLUS MUL_EXPR ADD_EXPRS { (Tadd, $2) :: $3 }
ADD_EXPRS -> SYM_MINUS MUL_EXPR ADD_EXPRS { (Tsub, $2) :: $3 }
ADD_EXPRS -> { [] }

MUL_EXPR -> FACTOR MUL_EXPRS
  { resolve_associativity $1 $2 }

MUL_EXPRS -> SYM_ASTERISK FACTOR MUL_EXPRS { (Tmul, $2) :: $3 }
MUL_EXPRS -> SYM_DIV FACTOR MUL_EXPRS { (Tdiv, $2) :: $3 }
MUL_EXPRS -> SYM_MOD FACTOR MUL_EXPRS { (Tmod, $2) :: $3 }
MUL_EXPRS -> { [] }

FACTOR -> INTEGER { $1 }
FACTOR -> IDENTIFIER { $1 }
FACTOR -> SYM_LPARENTHESIS EXPR SYM_RPARENTHESIS { $2 }
FACTOR -> SYM_MINUS FACTOR { Node (Tneg, [$2]) }