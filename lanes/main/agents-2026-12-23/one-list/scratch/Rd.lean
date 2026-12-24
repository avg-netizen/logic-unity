import LogicUnity.CrossRepo.RoadWeakBaseLstStd
open LogicUnity.CrossRepo LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Lst LogicUnity.CrossRepo.MainBench LogicUnity.CrossRepo.MainBenchMrp Ordinal Set
#print LogicUnity.CrossRepo.MainBench.Level.LeastCopy
#print Omc.LeastM
#print LeastB
#print Omr.Nam
#print Res.Pts
/-- control: the hypotheses can be met for every closed tuple; so a least copy among names is the name of a least copy of the pattern of y, and conversely -/
example {D L : Set ℕ} {φ : ℕ → Ordinal.{0}} {κ : Ordinal.{0}} (l : Lin (𝔐 := standard) D L) (R : Std.Rk D L φ κ) {B y : ℕ} (hB : B ∈ Pw (𝔐 := standard) D L) (hy : ClosedB (𝔐 := standard) D L B y) :
    ∃ P a, (rep fun x => Std.ev φ B + x).Copy P (ω ^ κ : Ordinal.{0}) a ∧ Omr.Nam D L φ y a ∧ ∀ c, LeastB (𝔐 := standard) D L B y c ↔ ∃ d, (rep fun x => Std.ev φ B + x).LeastCopy P (ω ^ κ : Ordinal.{0}) d ∧ Omr.Nam D L φ c d := by
  obtain ⟨P, a, h, n⟩ := patB_of l R hB hy
  exact ⟨P, a, h, n, fun c => leastB_true l R hB hy h n⟩
#print axioms leastM_true
#print axioms leastB_true
