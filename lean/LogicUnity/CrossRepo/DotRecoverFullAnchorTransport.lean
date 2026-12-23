import LogicUnity.CrossRepo.DotRecoverFullAnchor
namespace LogicUnity.CrossRepo.DotRecoverFullAnchorTransport
open Function DotRecoverFullWindowTypes DotRecoverFullRefine DotRecoverFullAnchor
variable {n : ℕ}

/-- Every tuple whose primary field is the given anchor is an
expanded residual tuple. The inverse uses only the normalized
window in which that field lies. -/
noncomputable def collapse (w : Fin (n+1)→ℕ) (p : Fin (n+1))
    (r : ℚ) (a : Fin (n+1)→ℚ) (A : Valid w a) (E : a p=r) (j : Fin n) : ℚ :=
  if W : w (p.succAbove j)≠w p then a (p.succAbove j)
  else if L : p.succAbove j<p then
    (below r).symm ⟨a (p.succAbove j),by rw [←E];exact A _ _ L (not_not.mp W)⟩
  else
    (above r).symm ⟨a (p.succAbove j),by
      have T : p<p.succAbove j := lt_of_le_of_ne (le_of_not_gt L) (Fin.succAbove_ne p j).symm
      rw [←E];exact A _ _ T (not_not.mp W).symm⟩

theorem collapse_coordinate (w : Fin (n+1)→ℕ) (p : Fin (n+1))
    (r : ℚ) (a : Fin (n+1)→ℚ) (A : Valid w a) (E : a p=r) (j : Fin n) :
    coordinate w p r j (collapse w p r a A E j)=a (p.succAbove j) := by
  unfold collapse coordinate
  split
  · rfl
  · split
    · exact congrArg Subtype.val ((below r).apply_symm_apply _)
    · exact congrArg Subtype.val ((above r).apply_symm_apply _)

theorem collapse_valid (w : Fin (n+1)→ℕ) (p : Fin (n+1))
    (r : ℚ) (a : Fin (n+1)→ℚ) (A : Valid w a) (E : a p=r) :
    Valid (field w p) (collapse w p r a A E) := by
  intro i j L W
  apply (coordinate_mono w p r j).lt_iff_lt.mp
  rw [←coordinate_same W r,collapse_coordinate,coordinate_same W r,collapse_coordinate]
  exact A _ _ (Fin.succAbove_lt_succAbove_iff.mpr L) (field_eq W).1

theorem expand_collapse (w : Fin (n+1)→ℕ) (p : Fin (n+1))
    (r : ℚ) (a : Fin (n+1)→ℚ) (A : Valid w a) (E : a p=r) :
    expand w p r (collapse w p r a A E)=a := by
  funext i
  rcases eq_or_ne i p with rfl|I
  · rw [expand_self,E]
  · obtain ⟨j,rfl⟩:=Fin.exists_succAbove_eq I
    rw [expand_other,collapse_coordinate]

/-- A family of maps of the refined windows acts on the old
unrefined windows by gluing at the common anchor. -/
noncomputable def liftFamily (k : ℕ) (r : ℚ) (f : ℕ→ℚ→ℚ) (j : ℕ) : ℚ→ℚ :=
  if j=k then glue r (f (2*k)) (f (2*k+1)) else f (2*j)

theorem liftFamily_mono (k : ℕ) (r : ℚ) {f : ℕ→ℚ→ℚ} (F : ∀ j,StrictMono (f j)) :
    ∀ j,StrictMono (liftFamily k r f j) := by
  intro j
  unfold liftFamily
  split
  · exact glue_mono _ (F _) (F _)
  · exact F _

theorem liftFamily_fix (k : ℕ) (r : ℚ) (f : ℕ→ℚ→ℚ) :
    liftFamily k r f k r=r := by simp [liftFamily,glue_fix]

theorem liftFamily_coordinate (w : Fin (n+1)→ℕ) (p : Fin (n+1))
    (r : ℚ) (f : ℕ→ℚ→ℚ) (j : Fin n) (x : ℚ) :
    liftFamily (w p) r f (w (p.succAbove j)) (coordinate w p r j x) =
      coordinate w p r j (f (field w p j) x) := by
  by_cases W : w (p.succAbove j)=w p
  · by_cases L : p.succAbove j<p
    · simp [liftFamily,coordinate,field,W,L,L.not_gt,glue_lower]
    · have H : p<p.succAbove j := lt_of_le_of_ne (le_of_not_gt L) (Fin.succAbove_ne _ _).symm
      simp [liftFamily,coordinate,field,W,L,H,glue_upper]
  · simp [liftFamily,coordinate,field,W]

theorem expand_equiv (w : Fin (n+1)→ℕ) (p : Fin (n+1))
    (r : ℚ) (f : ℕ→ℚ→ℚ) (b : Fin n→ℚ) :
    move w (liftFamily (w p) r f) (expand w p r b)=
      expand w p r (move (field w p) f b) := by
  funext i
  rcases eq_or_ne i p with rfl|I
  · unfold move
    rw [expand_self,expand_self,liftFamily_fix]
  · obtain ⟨j,rfl⟩:=Fin.exists_succAbove_eq I
    unfold move
    rw [expand_other,expand_other,liftFamily_coordinate]

#print axioms collapse_valid
#print axioms expand_collapse
#print axioms liftFamily_coordinate
#print axioms expand_equiv
end LogicUnity.CrossRepo.DotRecoverFullAnchorTransport
