import LogicUnity.CrossRepo.DotRecoverFullWindowTypes
namespace LogicUnity.CrossRepo.DotRecoverFullRefine
open Function DotRecoverFullWindowTypes

/-- A concrete order isomorphism between the rational line and
positive rationals, needed to refine independent windows at an
arbitrary common primary support coordinate. -/
def positive (x : ℚ) : ℚ :=
  if 0 ≤ x then x+1 else 1/(1-x)

theorem positive_pos (x : ℚ) : 0 < positive x := by
  unfold positive
  split
  · linarith
  · apply div_pos (by norm_num);linarith

theorem positive_mono : StrictMono positive := by
  intro x y H
  unfold positive
  split <;> split
  · linarith
  · rename_i X Y
    exact False.elim (Y (X.trans H.le))
  · rename_i X Y
    have Q : (1:ℚ)/(1-x)<1 := (div_lt_iff₀ (by linarith)).mpr (by linarith)
    linarith
  · rename_i X Y
    apply (div_lt_div_iff₀ (by linarith) (by linarith)).mpr
    linarith

theorem positive_surj {y : ℚ} (H : 0<y) : ∃ x,positive x=y := by
  by_cases Y : 1≤y
  · exact ⟨y-1, by simp [positive,sub_nonneg.mpr Y]⟩
  · refine ⟨1-1/y,?_⟩
    have L : (1:ℚ)<1/y := (lt_div_iff₀ H).mpr (by linarith)
    have N : ¬(0:ℚ)≤1-1/y := by linarith
    simp only [positive,if_neg N]
    field_simp
    ring

noncomputable def isoSurj {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (S : Surjective f) : α ≃o β :=
  { Equiv.ofBijective f ⟨f.injective,S⟩ with map_rel_iff' := f.le_iff_le }

noncomputable def posIso : ℚ ≃o Set.Ioi (0:ℚ) :=
  isoSurj
    (OrderEmbedding.ofStrictMono (fun x=>⟨positive x,positive_pos x⟩) positive_mono)
    (fun y=>by obtain ⟨x,E⟩:=positive_surj y.2;exact ⟨x,Subtype.ext E⟩)

noncomputable def above (r : ℚ) : ℚ ≃o Set.Ioi r :=
  isoSurj
    (OrderEmbedding.ofStrictMono (fun x=>⟨r+positive x,by change r<r+positive x;linarith [positive_pos x]⟩)
      (fun x y H=>by change r+positive x<r+positive y;linarith [positive_mono H]))
    (fun y=>by
      obtain ⟨x,E⟩:=positive_surj (show 0<y.val-r by have Y : r<y.val := y.2;linarith)
      exact ⟨x,Subtype.ext (by change r+positive x=y.val;rw [E];ring)⟩)

noncomputable def below (r : ℚ) : ℚ ≃o Set.Iio r :=
  isoSurj
    (OrderEmbedding.ofStrictMono (fun x=>⟨r-positive (-x),by change r-positive (-x)<r;linarith [positive_pos (-x)]⟩)
      (fun x y H=>by change r-positive (-x)<r-positive (-y);linarith [positive_mono (neg_lt_neg H)]))
    (fun y=>by
      obtain ⟨x,E⟩:=positive_surj (show 0<r-y.val by have Y : y.val<r := y.2;linarith)
      exact ⟨-x,Subtype.ext (by change r-positive (-(-x))=y.val;rw [neg_neg,E];ring)⟩)

/-- Glue arbitrary strict maps of the two new windows, fixing the
common anchor. No surjectivity is required. -/
noncomputable def glue (r : ℚ) (l h : ℚ → ℚ) (x : ℚ) : ℚ :=
  if L : x<r then below r (l ((below r).symm ⟨x,L⟩))
  else if H : r<x then above r (h ((above r).symm ⟨x,H⟩))
  else r

theorem glue_lower (r : ℚ) (l h : ℚ → ℚ) (x : ℚ) :
    glue r l h (below r x) = below r (l x) := by
  have L : (below r x).val<r := (below r x).2
  simp only [glue,dif_pos L]
  congr 2
  exact congrArg l ((below r).symm_apply_apply x)

theorem glue_upper (r : ℚ) (l h : ℚ → ℚ) (x : ℚ) :
    glue r l h (above r x) = above r (h x) := by
  have H : r<(above r x).val := (above r x).2
  simp only [glue,dif_neg (not_lt.mpr H.le),dif_pos H]
  congr 2
  exact congrArg h ((above r).symm_apply_apply x)

theorem glue_fix (r : ℚ) (l h : ℚ → ℚ) : glue r l h r=r := by simp [glue]

theorem glue_mono (r : ℚ) {l h : ℚ → ℚ} (L : StrictMono l) (H : StrictMono h) :
    StrictMono (glue r l h) := by
  intro x y XY
  unfold glue
  split
  · rename_i X
    split
    · rename_i Y
      exact (below r).strictMono (L ((below r).symm.strictMono XY))
    · split
      · exact (below r _).2.trans (above r _).2
      · exact (below r _).2
  · rename_i X
    split
    · rename_i X'
      rw [dif_neg (not_lt.mpr (X'.le.trans XY.le)),dif_pos (X'.trans XY)]
      exact (above r).strictMono (H ((above r).symm.strictMono XY))
    · rw [dif_neg (not_lt.mpr ((not_lt.mp X).trans XY.le)),dif_pos ((not_lt.mp X).trans_lt XY)]
      exact (above r _).2

#print axioms positive_surj
#print axioms above
#print axioms below
#print axioms glue_mono
#print axioms glue_lower
#print axioms glue_upper
end LogicUnity.CrossRepo.DotRecoverFullRefine
