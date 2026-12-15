import LogicUnity.CrossRepo.ReflectionFiniteScaleGrid

/-! Next-marker protection at every finite roof scale, independent
of the native specification of the geometric grids. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleTests

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary IteratedRoofScales IndexedRoofGrid TransfiniteNames
abbrev O := Ordinal.{0}

def scaleBoundary (h : ℕ) : Unary :=
  scaleTest h ⊔ cofinalBelow Symbol.lt (scaleTest h)

def levelTest (h : ℕ) : ℕ → Unary
  | 0 => scaleBoundary h
  | k+1 => levelTest h k ⊓ relativeCofinal (scaleBoundary h) (levelTest h k)

theorem scale_boundary_view {c z : O} (zc : z≤c) (high : Bool) (h : ℕ) :
    @Holds language Empty (Point c) (structureOf (view Fact c high))
      (scaleBoundary h) Empty.elim ⟨z,zc⟩ ↔
      (z<c ∧ AtScale h z) ∨ cofinal (AtScale h) z := by
  letI := structureOf (view Fact c high)
  unfold scaleBoundary Holds
  rw [BoundedFormula.realize_sup]
  exact or_congr (scale_view zc high h) (cofinal_scale_view zc high h)

theorem scale_level_visible {c z : O} (zc : z≤c) (high : Bool) (h k : ℕ)
    (visible : z<c ∨ cofinal (AtScale h) z) :
    @Holds language Empty (Point c) (structureOf (view Fact c high))
      (levelTest h k) Empty.elim ⟨z,zc⟩ ↔ IndexLevel (Closure (AtScale h)) k z := by
  letI := structureOf (view Fact c high)
  induction k generalizing z with
  | zero =>
    change Holds (scaleBoundary h) Empty.elim (⟨z,zc⟩ : Point c) ↔ Closure (AtScale h) z
    rw [scale_boundary_view zc high h]
    rcases visible with lt|cof
    · simp [Closure,Cof,cofinal,lt]
    · exact iff_of_true (Or.inr cof) (Or.inr cof)
  | succ k ih =>
    change Holds (levelTest h k ⊓ relativeCofinal (scaleBoundary h) (levelTest h k))
      Empty.elim (⟨z,zc⟩ : Point c) ↔ _
    unfold Holds
    rw [BoundedFormula.realize_inf]
    change (Holds (levelTest h k) Empty.elim (⟨z,zc⟩ : Point c) ∧
      Holds (relativeCofinal (scaleBoundary h) (levelTest h k))
      Empty.elim (⟨z,zc⟩ : Point c)) ↔ _
    rw [IndexLevel]
    apply and_congr (ih zc visible)
    rw [relative_realize (view Fact c high)]
    constructor
    · intro step q qz hq
      have qc := qz.trans_le zc
      obtain ⟨y,lo,hi,mark⟩ := step ⟨q,qc.le⟩ qz
        ((scale_boundary_view qc.le high h).mpr (by simpa [qc,Closure,Cof,cofinal] using hq))
      have yc := hi.trans_le zc
      exact ⟨y.val,lo,hi,(ih yc.le (Or.inl yc)).mp mark⟩
    · intro step q qz hq
      have qc := qz.trans_le zc
      have cl : Closure (AtScale h) q.val := by
        simpa [qc,Closure,Cof,cofinal] using (scale_boundary_view q.prop high h).mp hq
      obtain ⟨y,lo,hi,mark⟩ := step q.val qz cl
      have yc := hi.trans_le zc
      exact ⟨⟨y,yc.le⟩,lo,hi,(ih yc.le (Or.inl yc)).mpr mark⟩

/-- A finitely named next marker is fixed strictly below the source
cap, at every roof scale. The scale's actual grid need not be known
to use the transfer theorem. -/
theorem next_scale_marker_fixed {e c x y : O} {high : Bool} (f : Map Fact e c high)
    (cap : (f.fn ⟨e,(show e≤e from le_rfl)⟩).val=c) (xe : x≤e)
    (fix : (f.fn ⟨x,xe⟩).val=x) {h k : ℕ}
    (xy : x<y) (yc : y<c) (mark : IndexLevel (Closure (AtScale h)) k y)
    (least : ∀ z, x<z → z<y → ¬ IndexLevel (Closure (AtScale h)) k z) :
    ∃ ye : y<e, (f.fn ⟨y,ye.le⟩).val=y :=
  next_local_fixed f cap xe fix (levelTest h k) (IndexLevel (Closure (AtScale h)) k)
    (fun lt => scale_level_visible lt.le high h k (Or.inl lt)) xy yc mark least

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleTests

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleTests.scale_level_visible
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FiniteScaleTests.next_scale_marker_fixed
