import LogicUnity.CrossRepo.StepwiseCoreOrder

/-! Successful reach results have a certified core code. Signed
tests refine the ordinal interval characterized by that cap;
cap computation and the source's connection theorem are not
confused with finite search or conventionally false errors. -/
namespace LogicUnity.CrossRepo.StepwiseCollapsingSyntax

theorem Code.reach_core {x c : Code} (h : x.reach=some c) : c.core=true := by
  unfold Code.reach at h
  split at h
  · contradiction
  · rename_i ok
    have xc : x.core=true := by simpa using ok
    split at h
    · rename_i u xu
      split at h
      · exact Option.some.inj h ▸ xc
      · obtain ⟨v,_,q⟩ := Option.bind_eq_some_iff.mp h
        split at q
        · rename_i good
          exact Option.some.inj q ▸ good
        · contradiction
    · exact Option.some.inj h ▸ xc

/-- Totality is an explicit premise for compiling a Boolean atlas;
without it the executable API returns Option rather than treating
lack of a cap as a negative reflection bit. -/
def TotalCaps := ∀ x : Core, ∃ c, x.val.reach=some c

def Core.cap (total : TotalCaps) (x : Core) : Core :=
  match h : x.val.reach with
  | none => False.elim (by obtain ⟨c,hc⟩ := total x;rw [h] at hc;contradiction)
  | some c => ⟨c,Code.reach_core h⟩

theorem Core.cap_reach (total : TotalCaps) (x : Core) :
    x.val.reach=some (x.cap total).val := by
  unfold Core.cap
  split
  · rename_i h
    obtain ⟨c,e⟩ := total x
    rw [h] at e
    contradiction
  · assumption

def Core.signedOne (total : TotalCaps) (x y : Core) : Bool :=
  x.val.cmp y.val != .gt && y.val.cmp (x.cap total).val != .gt

theorem Core.signedOne_execute (total : TotalCaps) (x y : Core) :
    x.val.rowOne y.val=some (x.signedOne total y) := by
  simp [Code.rowOne,y.2,Core.cap_reach total x,Core.signedOne]

theorem Core.signedOne_sound (M : Presentation) (total : TotalCaps) (x y : Core) :
    x.signedOne total y=true ↔ x.value M ≤ y.value M ∧ y.value M ≤ (x.cap total).value M := by
  simpa only [Core.signedOne,Bool.and_eq_true,bne_iff_ne] using
    (and_congr (Core.compare_le M x y) (Core.compare_le M y (x.cap total)))

#print axioms Code.reach_core
#print axioms Core.cap_reach
#print axioms Core.signedOne_sound
end LogicUnity.CrossRepo.StepwiseCollapsingSyntax
