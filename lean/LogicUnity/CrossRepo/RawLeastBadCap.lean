import LogicUnity.CrossRepo.RawLinearExpansion

/-! Abstract least-bad-cap argument. A model-changing
transition need not lower the old cap externally. It
must lower it below the transported cap in the new
world, where the old minimality statement still applies. -/
namespace LogicUnity.CrossRepo.RawLeastBadCap

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed RawCallOrder RawMacroLeaves

universe u v

abbrev Safe (P : Pat) : Prop := Acc (StepR rawStep) P

def Below {World : Type u} {Cap : Type v} [LT Cap]
    (certifies : World→Cap→Pat→Prop) (W : World) (c : Cap) : Prop :=
  ∀ b, b < c →∀ Q,certifies W b Q→Safe Q

structure Transition {World : Type u} {Cap : Type v} [LT Cap]
    (certifies : World→Cap→Pat→Prop) (W : World) (c : Cap) (Q : Pat) where
  nextWorld : World
  image : Cap
  child : Cap
  below : child < image
  certified : certifies nextWorld child Q
  transfer : Below certifies W c→Below certifies nextWorld image

structure Transport (World : Type u) (Cap : Type v) [LT Cap] where
  certifies : World→Cap→Pat→Prop
  cap_wf : WellFounded ((·<·) : Cap→Cap→Prop)
  realize : ∀ W c P Q,certifies W c P→StepR rawStep Q P→
    Nonempty (Transition certifies W c Q)

theorem Transport.safe {World : Type u} {Cap : Type v} [LT Cap]
    (S : Transport World Cap) {W : World} {c : Cap} {P : Pat} (good : S.certifies W c P) :
    Safe P := by
  classical
  by_contra bad
  let A : Set Cap := {b | ∃ Q,S.certifies W b Q ∧ ¬Safe Q}
  obtain ⟨d,mem,first⟩ := S.cap_wf.has_min A ⟨c,P,good,bad⟩
  obtain ⟨X,witness,fails⟩ := mem
  have minimal : Below S.certifies W d := by
    intro b less Y cert
    by_contra lost
    exact first b ⟨Y,cert,lost⟩ less
  obtain ⟨Y,edge,childBad⟩ : ∃ Y,StepR rawStep Y X ∧ ¬Safe Y := by
    by_contra! normal
    exact fails (.intro _ normal)
  obtain ⟨T⟩ := S.realize W d X Y witness edge
  exact childBad (T.transfer minimal T.child T.below Y T.certified)

theorem Transport.rank {World : Type u} {Cap : Type v} [LT Cap]
    (S : Transport World Cap) {W : World} {c : Cap} {P : Pat} (valid : Valid P)
    (good : S.certifies W c P) :
    Ranked P :=
  (ranked_iff_acc valid).mpr (S.safe good)

end LogicUnity.CrossRepo.RawLeastBadCap

#print axioms LogicUnity.CrossRepo.RawLeastBadCap.Transport.rank
