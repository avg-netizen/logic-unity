import LogicUnity.CrossRepo.RoadStem256Base

/-!
# The four base levels 0, 4, 8, 12 and the numeral 15

The generators 1, 16, 256, 4096 send their critical index b to b+1,
then b+2, then b+4. For 16 and 256 this is the translation by the
jump words 15 and 255. For 4096 it is read at height 17 from
255 ⋆ 16 = 4096. The numeral 15 has critical orbit 0, 4, 8, 16.
-/

namespace LogicUnity.CrossRepo.RoadStem256

open LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical
open AppFiniteSourceSupply RealizeTapePointwise RealizeTapePointwise.Width
open Proofs.III25 (value value_source)

variable {N i u v : ℕ} {w : LTerm}

theorem jump_slide (n : ℕ) (l : 2*2^n+1 ≤ N) (h : i ≤ 2^n) :
    actN N (jumpWord (2^n)) i = 2^n + i := by
  obtain ⟨_,a,d⟩ := (returns_pow n).actions
  have t := shift_interval a d (Nat.lt_succ_self _) h
  rw [actN_project l] at t
  omega

theorem sig_moved (h : actN N w 0 ≠ 0) : sigN N w = 0 := by
  by_contra! q
  exact h (actN_fix (Nat.pos_of_ne_zero q))

theorem lift_sig (l : 17 ≤ N) (h : sigN 17 w = v) (b : v < 17) : sigN N w = v := by
  rw [sigN_project l] at h
  omega

theorem lift_act (l : 17 ≤ N) (h : actN 17 w u = v) (b : v < 17) : actN N w u = v := by
  rw [actN_project l] at h
  omega

theorem returns12 : Returns 12 8 :=
  (Slide.divides (n:=2) (p:=8) ⟨2,rfl⟩).returns (returns_pow 2) le_rfl

section
variable (l : 17 ≤ N)
include l

theorem w15 : actN N (W 15) 0 = 4 ∧ actN N (W 15) 1 = 5 ∧ actN N (W 15) 2 = 6 ∧
    actN N (W 15) 4 = 8 := by
  have t : ∀ i, i ≤ 4 → actN N (W 15) i = 4+i :=
    fun i h => jump_slide (N:=N) 2 (by norm_num; omega) h
  exact ⟨t 0 (by decide),t 1 (by decide),t 2 (by decide),t 4 (by decide)⟩

theorem w255 : ∀ i, i ≤ 8 → actN N (W 255) i = 8+i :=
  fun i h => jump_slide (N:=N) 3 (by norm_num; omega) h

theorem ctx0 : Ctx N 0 := by
  obtain ⟨c,g₀,g₁,g₂,_⟩ := generator_small (N:=N) (by omega)
  exact ⟨l,by omega,.inl rfl,c,g₀,g₁,g₂⟩

theorem ctx4 : Ctx N 4 := by
  obtain ⟨c,g₀,g₁,g₂,_⟩ := generator_small (N:=N) (by omega)
  obtain ⟨a₀,a₁,a₂,a₄⟩ := w15 l
  have s := succ_sig (N:=N) (n:=15) (by decide)
  have e₀ := succ_act (N:=N) (n:=15) (by decide) 0
  have e₁ := succ_act (N:=N) (n:=15) (by decide) 1
  have e₂ := succ_act (N:=N) (n:=15) (by decide) 2
  rw [c,a₀] at s
  rw [a₀,g₀,a₁] at e₀
  rw [a₁,g₁,a₂] at e₁
  rw [a₂,g₂,a₄] at e₂
  exact ⟨l,by omega,.inr ⟨le_rfl,returns_pow 2⟩,s,e₀,e₁,e₂⟩

theorem ctx8 : Ctx N 8 := by
  obtain ⟨c,g₀,g₁,g₂,_⟩ := generator_small (N:=N) (by omega)
  have a := w255 l
  have s := succ_sig (N:=N) (n:=255) (by decide)
  have e₀ := succ_act (N:=N) (n:=255) (by decide) 0
  have e₁ := succ_act (N:=N) (n:=255) (by decide) 1
  have e₂ := succ_act (N:=N) (n:=255) (by decide) 2
  rw [c,a 0 (by decide)] at s
  rw [a 0 (by decide),g₀,a 1 (by decide)] at e₀
  rw [a 1 (by decide),g₁,a 2 (by decide)] at e₁
  rw [a 2 (by decide),g₂,a 4 (by decide)] at e₂
  exact ⟨l,by omega,.inr ⟨by decide,(returns_pow 2).upper⟩,s,e₀,e₁,e₂⟩

theorem ctx12 : Ctx N 12 := by
  have lin : Width.cell 17 255 16 = 4096 :=
    (returns_pow 3).linear (i:=16) (by decide) (by norm_num)
  obtain ⟨s,f⟩ := prod_act (N:=17) (a:=255) (g:=16) (c:=4096)
    ⟨by decide,by norm_num⟩ ⟨by decide,by norm_num⟩ ⟨by decide,by norm_num⟩ lin
  have C := ctx4 (N:=17) le_rfl
  have a := w255 (N:=17) le_rfl
  have f₀ := f 4
  have f₁ := f 5
  have f₂ := f 6
  rw [show sigN 17 (W 16) = 4 from C.gsig,a 4 (by decide)] at s
  rw [a 4 (by decide),show actN 17 (W 16) 4 = 5 from C.g₀,a 5 (by decide)] at f₀
  rw [a 5 (by decide),show actN 17 (W 16) 5 = 6 from C.g₁,a 6 (by decide)] at f₁
  rw [a 6 (by decide),show actN 17 (W 16) 6 = 8 from C.g₂,a 8 (by decide)] at f₂
  exact ⟨l,by omega,.inr ⟨by decide,returns12⟩,lift_sig l s (by decide),
    lift_act l f₀ (by decide),lift_act l f₁ (by decide),lift_act l f₂ (by decide)⟩

/-- The numeral 14 sends 1, 2, 4 to 4, 8, 16. -/
theorem w14 : sigN N (W 14) = 1 ∧ actN N (W 14) 1 = 4 ∧ actN N (W 14) 2 = 8 ∧
    actN N (W 14) 4 = 16 := by
  obtain ⟨_,g₀,g₁,g₂,_⟩ := generator_small (N:=N) (by omega)
  obtain ⟨a₀,a₁,a₂,a₄⟩ := w15 l
  obtain ⟨s,b₁⟩ := pair_actions (N:=N) (show 1 < 4 by decide) (by omega)
  have q := (Width.pair_square (q:=4) ⟨2,rfl⟩ returns_four).2.2
  have b₄ : actN N (W 14) 4 = 16 := lift_act l q (by decide)
  have e₁ := succ_act (N:=N) (n:=14) (by decide) 1
  rw [show actN N (W 14) 1 = 4 from b₁,g₁,a₄] at e₁
  exact ⟨s,b₁,e₁.symm,b₄⟩

theorem sig15 : Sig15 N := by
  obtain ⟨_,g₀,g₁,g₂,_⟩ := generator_small (N:=N) (by omega)
  obtain ⟨a₀,a₁,a₂,a₄⟩ := w15 l
  obtain ⟨_,b₁,b₂,b₄⟩ := w14 l
  have e₂ := succ_act (N:=N) (n:=14) (by decide) 2
  rw [b₂,g₂,b₄] at e₂
  exact ⟨sig_moved (by rw [a₀]; decide),a₀,a₄,e₂⟩

/-- The numeral 3840 sends 12 to 16. -/
theorem w3840 : actN N (W 3840) 12 = 16 := by
  have lin : Width.cell 17 255 15 = 3840 :=
    (returns_pow 3).linear (i:=15) (by decide) (by norm_num)
  obtain ⟨_,f⟩ := prod_act (N:=17) (a:=255) (g:=15) (c:=3840)
    ⟨by decide,by norm_num⟩ ⟨by decide,by norm_num⟩ ⟨by decide,by norm_num⟩ lin
  have a := w255 (N:=17) le_rfl
  have f₄ := f 4
  rw [a 4 (by decide),(w15 (N:=17) le_rfl).2.2.2,a 8 (by decide)] at f₄
  exact lift_act l f₄ (by decide)

end

end LogicUnity.CrossRepo.RoadStem256

#print axioms LogicUnity.CrossRepo.RoadStem256.ctx12
#print axioms LogicUnity.CrossRepo.RoadStem256.sig15
#print axioms LogicUnity.CrossRepo.RoadStem256.w3840
