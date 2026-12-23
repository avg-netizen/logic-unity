import LogicUnity.CrossRepo.DotRecoverFullAnchorTransport
namespace LogicUnity.CrossRepo.DotRecoverFullAnchorUniform
open Function DotRecoverFullWindowTypes DotRecoverFullRefine DotRecoverFullAnchor DotRecoverFullAnchorTransport
variable {n : ℕ}

/-- The coordinate decoder depends just on the new window ID,
not on the type or position of the original tuple. -/
noncomputable def decode (k : ℕ) (r : ℚ) (v : ℕ) (x : ℚ) : ℚ :=
  if v=2*k then (below r x).val else if v=2*k+1 then (above r x).val else x

theorem decode_mono (k : ℕ) (r : ℚ) (v : ℕ) : StrictMono (decode k r v) := by
  intro x y H
  unfold decode
  split
  · exact (below r).strictMono H
  · split
    · exact (above r).strictMono H
    · exact H

theorem coordinate_decode (w : Fin (n+1)→ℕ) (p : Fin (n+1)) (r : ℚ) (j : Fin n) (x : ℚ) :
    coordinate w p r j x=decode (w p) r (field w p j) x := by
  by_cases W : w (p.succAbove j)=w p
  · by_cases L : p.succAbove j<p
    · simp [coordinate,decode,field,W,L,L.not_gt]
    · have H : p<p.succAbove j := lt_of_le_of_ne (le_of_not_gt L) (Fin.succAbove_ne _ _).symm
      have N : 2*w p+1≠2*w p := by omega
      simp [coordinate,decode,field,W,L,H,N]
  · have A : 2*w (p.succAbove j)≠2*w p := by omega
    have B : 2*w (p.succAbove j)≠2*w p+1 := by omega
    simp [coordinate,decode,field,W,A,B]

def translate (k : ℕ) (r : ℚ) (j : ℕ) (x : ℚ) : ℚ :=
  if j=k then x+r else x

theorem translate_mono (k : ℕ) (r : ℚ) (j : ℕ) : StrictMono (translate k r j) := by
  intro x y H
  unfold translate
  split
  · linarith
  · exact H

theorem coordinate_translate (w : Fin (n+1)→ℕ) (p : Fin (n+1))
    (r : ℚ) (j : Fin n) (x : ℚ) :
    translate (w p) r (w (p.succAbove j)) (coordinate w p 0 j x)=coordinate w p r j x := by
  by_cases W : w (p.succAbove j)=w p
  · by_cases L : p.succAbove j<p
    · simp only [translate,coordinate,W,if_pos rfl,if_neg (show ¬w p≠w p from fun N=>N rfl),if_pos L]
      change 0-positive (-x)+r=r-positive (-x)
      ring
    · simp only [translate,coordinate,W,if_pos rfl,if_neg (show ¬w p≠w p from fun N=>N rfl),if_neg L]
      change 0+positive x+r=r+positive x
      ring
  · simp [translate,coordinate,W]

theorem translate_expand (w : Fin (n+1)→ℕ) (p : Fin (n+1)) (r : ℚ) (b : Fin n→ℚ) :
    move w (translate (w p) r) (expand w p 0 b)=expand w p r b := by
  funext i
  rcases eq_or_ne i p with rfl|I
  · unfold move
    rw [expand_self,expand_self]
    simp [translate]
  · obtain ⟨j,rfl⟩:=Fin.exists_succAbove_eq I
    unfold move
    rw [expand_other,expand_other,coordinate_translate]

theorem expand_inj (w : Fin (n+1)→ℕ) (p : Fin (n+1)) (r : ℚ) :
    Injective (expand w p r) := by
  intro a b H
  funext j
  have E := congrFun H (p.succAbove j)
  rw [expand_other,expand_other] at E
  exact (coordinate_mono w p r j).injective E

#print axioms coordinate_decode
#print axioms coordinate_translate
#print axioms translate_expand
#print axioms expand_inj
end LogicUnity.CrossRepo.DotRecoverFullAnchorUniform
