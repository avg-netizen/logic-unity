import LogicUnity.CrossRepo.PointerCoverNormalOrder
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
namespace S2Check
def ns : List NONote := [(0 : NONote), ((NONote.ofNat 1)), ((NONote.ofNat 1) + (NONote.ofNat 1)), ((pow ((NONote.ofNat 1)))), ((pow ((NONote.ofNat 1))) + (NONote.ofNat 1)), ((pow ((NONote.ofNat 1))) + (pow ((NONote.ofNat 1)))), ((pow ((NONote.ofNat 1) + (NONote.ofNat 1)))), ((pow ((pow ((NONote.ofNat 1)))))), ((pow ((pow ((NONote.ofNat 1))))) + (pow ((NONote.ofNat 1)))), ((pow ((pow ((NONote.ofNat 1))) + (NONote.ofNat 1))) + (pow ((NONote.ofNat 1))) + (pow ((NONote.ofNat 1))) + (pow ((NONote.ofNat 1))))]
/-- identities of notations used in the proof of (S2), on all triples from `ns` -/
def ids : Bool := ns.all fun a =>
  decide (a + 0 = a) && decide (0 + a = a) && decide (a * pow 0 = a) && decide ((0 : NONote) * pow a = 0) &&
  decide (NONote.ofNat 1 * pow a = pow a) &&
  ns.all fun b => ns.all fun c =>
    decide ((a + b) + c = a + (b + c)) && decide ((a * pow b) * pow c = a * pow (b + c))
#eval (ids, ns.length)
-- (PW): the script read from the printed word of a notation has that notation as `cnf`
#eval ns.map fun a => decide (cnf (Script.read 3 (powerWord a.val)) = a)
-- (S2): one printed term compiles to one term with the same exponent and a comparator-equal atom
def kids : Fin 3 → Expr := ![Expr.seed, Expr.move 0 .seed .seed [], Expr.move 1 .seed .seed [(some .seed, 0)]]
def s2 (k : Fin 3) (f : NONote) : Bool :=
  match scriptToCnf 3 kids (Script.read 3 (digit 3 k.val f)) with
  | [(some u, e)] => decide (e = f) && (cmpExpr u (kids k) == .eq)
  | _ => false
#eval ns.map fun a => s2 0 a && s2 1 a && s2 2 a
end S2Check
