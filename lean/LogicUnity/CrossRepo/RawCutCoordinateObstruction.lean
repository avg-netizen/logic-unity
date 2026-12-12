import LogicUnity.CrossRepo.RawPointerWords

/-! Absolute cut and opening width alone cannot give an
ordinal descent. Two genuine runs of the pure node
calculus give opposite transitions between the same
two pairs of coordinates. The tapes themselves differ. -/
namespace LogicUnity.CrossRepo.RawCutCoordinateObstruction

open Relation Ordinal LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo.RawPointerWords RawBLPWellFormed RawEarlierCut

def Dropping (P Q : Pat) : Prop :=
  (case P=.del ∨ case P=.successor) ∧ Q=P.dropLast

def Opening (P Q : Pat) : Prop :=
  Valid P ∧ Valid Q ∧ case P=.limit ∧ case Q=.limit ∧
    ∃ R m,E P (m+1)=some R ∧ ReflTransGen Dropping R Q

def coordinate (P : Pat) : ℕ×ℕ := (source P,span P)

def upStart : Pat := encode [0,0,4,3]
def upEnd : Pat := encode [0,0,4,0,0,7]

def downStart : Pat := encode [0,0,0,3,0,7]
def downEnd : Pat := encode [0,0,0,3]

theorem up : Opening upStart upEnd := by
  have p : Allowed [0,0,4,3] := by
    intro j fit
    have jCases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by simp at fit; omega
    rcases jCases with rfl|rfl|rfl|rfl <;> simp
  have v : Valid upStart := encode_valid_iff.mpr p
  have e : E upStart (0+1)=some upEnd := by decide
  have l : case upStart=.limit := by decide
  obtain ⟨R,re,rv⟩ := limit_E_total v l 1
  have eq := Option.some.inj (re.symm.trans e)
  exact ⟨v,eq ▸ rv,l,by decide,upEnd,0,e,.refl⟩

theorem down : Opening downStart downEnd := by
  have p : Allowed [0,0,0,3,0,7] := by
    intro j fit
    have jCases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 := by simp at fit; omega
    rcases jCases with rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  let R := encode [0,0,0,3,0,0]
  let S := encode [0,0,0,3,0]
  have v : Valid downStart := encode_valid_iff.mpr p
  have l : case downStart=.limit := by decide
  have e : E downStart (0+1)=some R := by dsimp only [R]; decide
  obtain ⟨T,te,tv⟩ := limit_E_total v l 1
  have eq := Option.some.inj (te.symm.trans e)
  have rV : Valid R := eq ▸ tv
  have one : Dropping R S := by dsimp only [Dropping,R,S]; decide
  have two : Dropping S downEnd := by dsimp only [Dropping,S]; decide
  have sV : Valid S := one.2.symm ▸ rV.dropLast (by dsimp only [R]; decide)
  have qV : Valid downEnd := two.2.symm ▸ sV.dropLast (by dsimp only [S]; decide)
  exact ⟨v,qV,l,by decide,R,0,e,(ReflTransGen.single one).tail two⟩

theorem no_coordinate_descent {T : Type*} [Preorder T] (score : ℕ×ℕ→T) :
    ¬ ∀ P Q,Opening P Q→score (coordinate Q)< score (coordinate P) := by
  intro rule
  have rising := rule upStart upEnd up
  have falling := rule downStart downEnd down
  have ua : coordinate upStart=(3,3) := by decide
  have ub : coordinate upEnd=(7,1) := by decide
  have da : coordinate downStart=(7,1) := by decide
  have db : coordinate downEnd=(3,3) := by decide
  rw [ua,ub] at rising
  rw [da,db] at falling
  exact (not_lt_of_ge falling.le) rising

end LogicUnity.CrossRepo.RawCutCoordinateObstruction

#print axioms LogicUnity.CrossRepo.RawCutCoordinateObstruction.no_coordinate_descent
