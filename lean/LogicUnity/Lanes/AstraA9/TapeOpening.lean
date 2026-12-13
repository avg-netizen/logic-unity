import LogicUnity.Lanes.AstraA9.TapeChildren

namespace LogicUnity.Lanes.AstraA9.Tape
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawStableCopy RawTransientClosure
open LogicUnity.Lanes.AstraA7
open RawCallOrder (StepR rawStep)

def four := base++[w5 0 1 2 3]++[w4 2 3 4]
def six := four++[w6 0 1 2 3 5]++[seven 0 1 2 3 5 6]
def eight := six++[w6 0 1 2 5 7]++[face 0 1 2 3 5 7 8]
def nine : R := ([0,1,2,3,5,7,8,9,10],4)
def second := six++[w4 3 5 7]
def third := eight++[nine]
def post := eight++[w5 5 7 8 9]++[w4 8 9 10]

/-- The three exceptional last rows, including both nontrivial completions. -/
theorem opening :
    Stages.startTape 2=four++[w4 2 3 5] ∧
    Raw.case (Stages.startTape 2)=.M ∧
    copied (Stages.startTape 2)=some (four++[w5 0 1 3 5,w4 3 5 6]) ∧
    M (Stages.startTape 2)=some second ∧
    Raw.case second=.M ∧
    copied second=some (six++[w6 0 1 2 5 7,seven 0 1 2 5 7 8]) ∧
    fullcomp (six++[w6 0 1 2 5 7,seven 0 1 2 5 7 8]) 8=third ∧
    M second=some third ∧ Raw.case third=.M ∧ copied third=some post ∧ M third=some post := by
  decide

theorem opening_steps : StepR rawStep second (Stages.startTape 2) ∧
    StepR rawStep third second ∧ StepR rawStep post third := by
  obtain ⟨_,c,_,s,d,_,_,t,e,_,u⟩ := opening
  exact ⟨⟨0,by erw [rawStep,c];exact s⟩,⟨0,by erw [rawStep,d];exact t⟩,
    ⟨0,by erw [rawStep,e];exact u⟩⟩

theorem four_book : Book four :=
  (Book.base.snoc (.root rfl .seed)).snoc (.pair rfl ⟨base,0,1,rfl⟩)

theorem six_book : Book six ∧ Live six (.level 0 1 2) ∧
    Live six (.aim 3) ∧ Live six (.aim 5) := by
  have a : Live four (.level 0 1 2) :=
    (Live.seed.add (r:=w5 0 1 2 3) (by decide)).add (by decide)
  have b : Live four (.aim 3) :=
    (Live.fresh (P:=base) (r:=w5 0 1 2 3) rfl .root).add (by decide)
  let F := four++[w6 0 1 2 3 5]
  have q : Book F := four_book.snoc (.node rfl a (by decide) b)
  have l : Live F (.level 0 1 2) := a.add (by decide)
  have u : Live F (.link 3 5) := .fresh rfl .edge
  exact ⟨q.snoc (.sealRow rfl l (by decide) u),l.add (by decide),
    (u.aims q).1.add (by decide),(u.aims q).2.add (by decide)⟩

theorem eight_book : Book eight ∧ Live eight (.level 5 7 8) := by
  obtain ⟨q,l,a,b⟩ := six_book
  let F := six++[w6 0 1 2 5 7]
  have p : Book F := q.snoc (.node rfl l (by decide) b)
  have t : Live F (.level 0 1 2) := l.add (by decide)
  have v : Live F (.aim 3) := a.add (by decide)
  have u : Live F (.link 5 7) := .fresh rfl .edge
  exact ⟨p.snoc (.faceRow rfl t (by decide) v (by decide) u),.fresh rfl .faceLevel⟩

theorem post_book : Book post :=
  (eight_book.1.snoc (.root rfl eight_book.2)).snoc (.pair rfl ⟨eight,5,7,rfl⟩)

inductive Grammar : Pat → Prop
  | book {P} : Book P → Grammar P
  | first : Grammar (Stages.startTape 2)
  | next : Grammar second
  | last : Grammar third

end LogicUnity.Lanes.AstraA9.Tape
