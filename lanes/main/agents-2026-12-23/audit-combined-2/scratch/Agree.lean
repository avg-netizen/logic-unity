import LogicUnity.CrossRepo.RoadCrossRootMainMeasInX

/-! Audit, scratch: every linear order I, good or bad, agrees with the empty order in `sumLevel`. -/

namespace AuditTwo
open Set Ordinal Cardinal LogicUnity.CrossRepo LogicUnity.CrossRepo.MainBench LogicUnity.CrossRepo.MainMeasIn
open LogicUnity.CrossRepo.MainMeasExp (Fx patx)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainCoitPart LogicUnity.CrossRepo.MainCoitPart.Rel
universe u
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

theorem agree_empty (I J : Ix.{u}) [e : IsEmpty J.I] : (sumLevel hE H).Agree I J := by
  have np {D : SPat} (h : (sumLevel hE H).Occurs D J) : ∀ a, (.base (.closed a), true) ∉ patx D.1 := fun a m => by
    obtain ⟨x, hx⟩ := h
    have hx : ACop (kiS hE H J.I) (KP hE H J.I) All (patx D.1) x := hx
    obtain ⟨i, _⟩ := (hx.1 _ m).mpr rfl
    exact e.elim i
  intro p q _ hp _ hq
  obtain ⟨b, -, hb⟩ := sum_low hE H hp (np hp)
  obtain ⟨d, -, hd⟩ := sum_low hE H hq (np hq)
  exact ⟨_, _, _, _, (hb I).1, (hd I).1, (hb J).1, (hd J).1, fun i j => (jk_mono hE H I.I).le_iff_le.trans (jk_mono hE H J.I).le_iff_le.symm⟩
end AuditTwo
#print axioms AuditTwo.agree_empty
