import LogicUnity.CrossRepo.DotConeOwnerCompositionPending

namespace LogicUnity.CrossRepo.DotConeOwnerComposition
open DotConeForest (Term Form Cap Items Forest Body)
open O10Gain2 (rep)

/-- Native unit with a pending forest under the currently active copy head. -/
def copyPending {Γ} {G : Config Γ} (R : Ready G) (o : Form)
    (h : Bounded Γ.length o) (n : ℕ) (c : C Γ) : C Γ :=
  readScoped (zero R o h) c
    (pendingExact n (R.push o h) (active G o) (active_bounded G o) .z)

theorem copyPending_sound {Γ} {G : Config Γ} (R : Ready G) {o}
    (h : Bounded Γ.length o) (n : ℕ) {b c} (B : BS G o b c) :
    BS G o (.copy b (.unit .nil (Term.pending n))) (copyPending R o h n c) :=
  scoped_copy_sound (zero_sound R h)
    (pendingExact_sound n (R.push o h) (active_bounded G o) Value.nil) B

theorem copyPending_positive_sound {Γ} {G : Config Γ} (R : Ready G) {o}
    (h : Bounded Γ.length o) (n : ℕ) {b c} (B : BS G o b c) :
    BS G o (.copy b (.node (.unit .nil (Term.pending n)) .nil))
      (readScoped (zero R o h) c
        (.s (pendingExact n (R.push o h) (active G o) (active_bounded G o) .z))) :=
  scoped_copy_sound (zero_sound R h)
    (.leaf (pendingExact_sound n (R.push o h) (active_bounded G o) Value.nil)) B

#print axioms copyPending_sound
#print axioms copyPending_positive_sound
end LogicUnity.CrossRepo.DotConeOwnerComposition
