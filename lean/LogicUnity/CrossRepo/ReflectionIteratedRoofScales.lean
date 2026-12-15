import LogicUnity.CrossRepo.ReflectionTransfiniteWaveInduction

/-! Uniform first-order roof-scale tests. These do not assume the
proposed classification at every scale. The exclusion theorem takes
cofinality at the target and disappearance in shorter views as explicit
premises, separating the mathematical limit argument from that
classification. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.IteratedRoofScales

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary

abbrev O := Ordinal.{0}

def cofinal (P : O → Prop) (z : O) : Prop :=
  ∀ q < z, ∃ y, q<y ∧ y<z ∧ P y

def scaleTest : ℕ → Unary
  | 0 => roof
  | k+1 => scaleTest k ⊓ cofinalBelow Symbol.lt (scaleTest k)

def AtScale : ℕ → O → Prop
  | 0, z => Roof z
  | k+1, z => AtScale k z ∧ cofinal (AtScale k) z

private theorem cofinal_view {p : Unary} {P : O → Prop} {c z : O} (zc : z≤c)
    (high : Bool) (loc : ∀ {y : O}, ∀ yz : y<z,
      @Holds language Empty (Point c) (structureOf (view Fact c high))
        p Empty.elim ⟨y,yz.le.trans zc⟩ ↔ P y) :
    @Holds language Empty (Point c) (structureOf (view Fact c high))
      (cofinalBelow Symbol.lt p) Empty.elim ⟨z,zc⟩ ↔ cofinal P z := by
  letI := structureOf (view Fact c high)
  rw [holds_cofinalBelow]
  constructor
  · intro h q qz
    obtain ⟨y,qy,yz,hy⟩ := h ⟨q,qz.le.trans zc⟩ qz
    exact ⟨y.val,qy,yz,(loc yz).mp hy⟩
  · intro h q qz
    obtain ⟨y,qy,yz,hy⟩ := h q.val qz
    exact ⟨⟨y,yz.le.trans zc⟩,qy,yz,(loc yz).mpr hy⟩

/-- The nth scale predicate is absolute strictly below the cap and
its roof conjunct is masked at the cap in either view. -/
theorem scale_view {c z : O} (zc : z≤c) (high : Bool) (k : ℕ) :
    @Holds language Empty (Point c) (structureOf (view Fact c high))
      (scaleTest k) Empty.elim ⟨z,zc⟩ ↔ z<c ∧ AtScale k z := by
  letI := structureOf (view Fact c high)
  induction k generalizing z with
  | zero => exact roof_view high zc
  | succ k ih =>
    change Holds (scaleTest k ⊓ cofinalBelow Symbol.lt (scaleTest k))
      Empty.elim (⟨z,zc⟩ : Point c) ↔ _
    unfold Holds
    rw [BoundedFormula.realize_inf]
    change (Holds (scaleTest k) Empty.elim (⟨z,zc⟩ : Point c) ∧
      Holds (cofinalBelow Symbol.lt (scaleTest k)) Empty.elim (⟨z,zc⟩ : Point c)) ↔ _
    have h₁ := ih zc
    have h₂ := cofinal_view zc high (p := scaleTest k) (P := AtScale k) (fun yz => by
      have yc := yz.trans_le zc
      exact (ih yc.le).trans ⟨fun v => v.2,fun v => ⟨yc,v⟩⟩)
    exact (and_congr h₁ h₂).trans and_assoc

/-- Cofinality is tested strictly below the designated point,
so it remains visible even at the actual cap. -/
theorem cofinal_scale_view {c z : O} (zc : z≤c) (high : Bool) (k : ℕ) :
    @Holds language Empty (Point c) (structureOf (view Fact c high))
      (cofinalBelow Symbol.lt (scaleTest k)) Empty.elim ⟨z,zc⟩ ↔ cofinal (AtScale k) z :=
  cofinal_view zc high (fun yz => by
    have yc := yz.trans_le zc
    simpa only [yc,true_and] using scale_view yc.le high k)

/-- An elementary cap map transfers cofinality of every fixed
finite scale, even though the cap itself cannot appear as a
visible roof. -/
theorem scale_cofinality_at_caps {e c : O} {high : Bool} (f : Map Fact e c high)
    (cap : (f.fn ⟨e,(show e≤e from le_rfl)⟩).val=c) (k : ℕ) :
    cofinal (AtScale k) c ↔ cofinal (AtScale k) e := by
  have eq : f.fn ⟨e,(show e≤e from le_rfl)⟩ = (⟨c,(show c≤c from le_rfl)⟩ : Point c) :=
    Subtype.ext cap
  have g := map_test f (cofinalBelow Symbol.lt (scaleTest k)) ⟨e,(show e≤e from le_rfl)⟩
  rw [eq,cofinal_scale_view,cofinal_scale_view] at g
  exact g

/-- Uniform limit obstruction: no cap map reaches a cap with all
finite scales cofinal if every shorter positive source cap
misses at least one scale. No first-order infinite conjunction
and no rank-existence assumption are used. -/
theorem no_fact_at_scale_limit {c : O}
    (full : ∀ k, cofinal (AtScale k) c)
    (short : ∀ e, 0<e → e<c → ∃ k, ∀ z<e, ¬ AtScale k z)
    {xs : List O} {l : ℕ} (last : xs.getLast?=some c) : ¬ Fact xs l := by
  intro f
  obtain ⟨_,_,_,e,_,_,ec,g,pins⟩ := (fact_iff_candidate last).mp f
  change Map Fact e c (l != 1) at g
  have ep : 0<e := by
    by_contra! h
    have ez : e=0 := le_antisymm h zero_le
    subst e
    exact (ne_of_gt ec) (pins.cap.symm.trans (zero_fixed g))
  obtain ⟨k,gap⟩ := short e ep ec
  obtain ⟨y,_,ye,step⟩ := (scale_cofinality_at_caps g pins.cap k).mp (full k) 0 ep
  exact gap y ye step

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.IteratedRoofScales

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.IteratedRoofScales.scale_view
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.IteratedRoofScales.scale_cofinality_at_caps
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.IteratedRoofScales.no_fact_at_scale_limit
