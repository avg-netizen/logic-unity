import LogicUnity.CrossRepo.JointPinsProductWords

/-!
# Exact universal recognition, including equality of actions

There is no faithfulness assumption on the whole embedding algebra.
Faithfulness on named maps and the product return test follow from
the critical sequence.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Products
universe u v
variable {X : Type u} [LinearOrder X] {s : ℕ → X} {f : Name → X → X}
  {a b c : Name}
open LogicUnity.TrackA LaverFBridge RealizeQiSource
namespace Abstract
variable [WellFoundedLT X] {B : EmbeddingAlgebra X} (z : B.A) {i n : ℕ}
local notation "ax" => kappa B z
local notation "J" => uWord B z


def read (a : Name) := B.act (name z a)

theorem axis : Axis (ax) (read z) := by
  have h := axis_of («J»:=fun n => B.act (J n)) (R:=fun n => B.act (prev z n))
    (kappa_strictMono B z) (orbit_shift z)
    (fun n => B.act_app (J (n+1)) (J n))
    (fun n => (B.act_strictMono _).comp (kappa_strictMono B z))
  have u : family (fun n => B.act (J n)) (fun n => B.act (prev z n)) = read z := by
    funext a
    cases a <;> rfl
  rwa [u] at h

theorem complete : Complete (ax) (read z) := by
  refine ⟨axis z,?_⟩
  intro a b c e x
  simp only [Square,read,←positive z e,B.act_app]

theorem injective : Function.Injective (name z) :=
  fun _ _ h => (axis z).faithful (congrArg B.act h)

theorem crit_same {u v : B.A} (e : B.act u = B.act v) : B.crit u = B.crit v := by
  rcases lt_trichotomy (B.crit u) (B.crit v) with l|l|l
  · exact ((B.crit_lt u).ne' ((congrFun e _).trans (B.crit_fix v _ l))).elim
  · exact l
  exact ((B.crit_lt v).ne' ((congrFun e.symm _).trans (B.crit_fix u _ l))).elim

theorem acts_iff :
    B.act (B.app (name z a) (name z b)) = B.act (name z c) ↔ a.prod b = some c := by
  refine ⟨fun e => ?_,fun h => congrArg B.act (positive z h)⟩
  apply (complete z).fits.mpr
  have q := crit_same e
  rw [B.crit_app,crit,crit] at q
  refine ⟨q,fun x => ?_⟩
  simp only [Square,read,←e,B.act_app]

theorem exact :
    B.app (name z a) (name z b) = name z c ↔ a.prod b = some c :=
  ⟨fun e => (acts_iff z).mp (congrArg B.act e),positive z⟩

theorem iff_probe :
    B.app (name z a) (name z b) = name z c ↔ Probe (ax) (read z) a b c :=
  (exact z).trans ((complete z).fits.trans (complete z).finite.symm)

theorem outside :
    a.prod b = none ↔ ∀ c, B.act (B.app (name z a) (name z b)) ≠ B.act (name z c) := by
  simp only [ne_eq,acts_iff]
  cases a.prod b <;> simp

theorem transfer {Y : Type v} [LinearOrder Y] {t : ℕ → Y} {g : Name → Y → Y}
    (h : Complete t g) :
    B.app (name z a) (name z b) = name z c ↔ Probe t g a b c :=
  (exact z).trans (h.fits.trans h.finite.symm)

end Abstract


end Products

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Abstract.axis
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Abstract.complete
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Abstract.injective
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Abstract.acts_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Abstract.exact
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Abstract.iff_probe
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Abstract.outside
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Abstract.transfer
