import LogicUnity.CrossRepo.BOPathPrimitiveWalk

/-!
# A finite-state description of one comparison round

Each cursor holds the current pattern and its unconsumed address.
The machine either records a decision, advances the longer pattern,
or consumes an entry at each of two equally long patterns.
-/

namespace LogicUnity.CrossRepo.BOPath.Primitive
open LogicUnity.TrackA.Raw
open Primrec
variable {X A B : Type} [Primcodable X] [Primcodable A] [Primcodable B]


open RawCallOrder

abbrev Side := Pat × Row
abbrev State := Option (Side × Side) × Bool

def stop (b : Bool) : State := (none,b)
def stay (u v : Side) : State := (some (u,v),false)

def consume (s : Side) : Side :=
  ((rawStep s.1 (s.2.headD 0)).getD s.1,s.2.tail)

def fire (u v : Side) : State :=
  if u.1.length < v.1.length then
    if v.2 = [] then stop true else stay u (consume v)
  else if v.1.length < u.1.length then
    if u.2 = [] then stop false else stay (consume u) v
  else if u.2 = [] then stop false
  else if v.2 = [] then stop (drops u.1 u.2)
  else stay (consume u) (consume v)

def step (s : State) : State :=
  let p := s.1.getD (([],[]),([],[]))
  if s.1.isSome then fire p.1 p.2 else s

def answer (s : State) : Bool :=
  let p := s.1.getD (([],[]),([],[]))
  if s.1.isSome then decide (p.1.1.length < p.2.1.length) else s.2

theorem consume_pr : Primrec consume :=
  (option_getD.comp (raw.comp fst ((head 0).comp snd)) fst).pair (list_tail.comp snd)

theorem stay_pr : Primrec₂ stay := (option_some.pair (const false)).to₂

theorem stop_pr : Primrec stop := (const none).pair Primrec.id

theorem fire_pr : Primrec₂ fire := by
  have l := fst (α:=Side) (β:=Side)
  have r := snd (α:=Side) (β:=Side)
  have x := list_length.comp (fst.comp l)
  have y := list_length.comp (fst.comp r)
  have a := Primrec.eq.comp (snd.comp l) (const [])
  have b := Primrec.eq.comp (snd.comp r) (const [])
  have u := consume_pr.comp l
  have v := consume_pr.comp r
  exact Primrec.ite (nat_lt.comp x y) (Primrec.ite b (const _) (stay_pr.comp l v))
    (Primrec.ite (nat_lt.comp y x) (Primrec.ite a (const _) (stay_pr.comp u r))
      (Primrec.ite a (const _) (Primrec.ite b (stop_pr.comp (Primrec.comp losses l))
        (stay_pr.comp u v))))

theorem state_pr : Primrec (fun s : State => s.1.getD (([],[]),([],[]))) :=
  option_getD.comp fst (const _)

theorem step_pr : Primrec step :=
  Primrec.ite (Primrec.eq.comp (option_isSome.comp fst) (const true))
    (Primrec.comp fire_pr state_pr) Primrec.id

theorem answer_pr : Primrec answer :=
  Primrec.ite (Primrec.eq.comp (option_isSome.comp fst) (const true))
    (nat_lt.decide.comp (list_length.comp (fst.comp (fst.comp state_pr)))
      (list_length.comp (fst.comp (snd.comp state_pr)))) snd


end LogicUnity.CrossRepo.BOPath.Primitive

#print axioms LogicUnity.CrossRepo.BOPath.Primitive.consume_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.fire_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.step_pr
#print axioms LogicUnity.CrossRepo.BOPath.Primitive.answer_pr
