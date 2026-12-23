import LogicUnity.CrossRepo.RealizeCompletionNonrigid

namespace LogicUnity.CrossRepo.DotWitnessReverseOrbit

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open RealizeQiUniversality RealizeAbstractTables RealizeCompletion

private theorem row5 {A : EmbeddingAlgebra ℕ} {w : A.A} {c i b p d : ℕ}
    (C : A.crit w = c) (X : A.act w c = b) (Y : A.act w i = p) (Z : A.act w b = d) :
    RowActs A w [c,i,b,p,d] 2 := by
  refine ⟨⟨by change 0 < (5 : ℕ); decide,C⟩,?_⟩
  intro n m
  have Q : n = 0 ∨ n = 1 ∨ n = 2 := by simp at m; omega
  rcases Q with rfl | rfl | rfl
  · exact X
  · exact Y
  · exact Z

/-- An actual reversal across ordered pin lists. It is stronger than
nonrigidity at a single input: the larger pin list can give a smaller
reply to the very same request. It does NOT assert that every possible
reply over the lower row is larger, or that either row is a minimal tape. -/
theorem actual_reverse_orbit (H : Leveled) {c a y : ℕ}
    (C : c < a) (Y : a+1 < y) :
    ∃ b p d : ℕ, y+1 < b ∧ b < p ∧ p < d ∧
      ∃ w w' : (initial H).A,
        RowActs (initial H) w [c,a,b,p,d] 2 ∧
        RowActs (initial H) w' [c,y,b,p,d] 2 ∧
        (initial H).act w' (y+1) < (initial H).act w (y+1) := by
  let E := initial H
  obtain ⟨g₀,gC,gY⟩ := jump H (show a < y by omega)
  let g := term E (root H) g₀
  have gca : E.crit g = a := gC
  have gay : E.act g a = y := gY
  let b := E.act g y
  have D₁ := E.act_strictMono g (Nat.lt_succ_self a)
  have D₂ := E.act_strictMono g Y
  change E.act g a < E.act g (a+1) at D₁
  have By : y+1 < b := by dsimp [b]; omega
  obtain ⟨f₀,fC,fB⟩ := jump H (show c < b by omega)
  let f := term E (root H) f₀
  have fc : E.crit f = c := fC
  have fb : E.act f c = b := fB
  let q := E.act f a
  let p := E.act f y
  let t := E.act f b
  let h := E.app f g
  let h₁ := E.app h h
  let h₂ := E.app h₁ h₁
  have Ch : E.crit h = q := by change E.crit (E.app f g) = _; rw [E.crit_app,gca]
  have Hp : E.act h q = p := by
    dsimp [h,q,p]
    rw [E.act_app,gay]
  have Ht : E.act h p = t := by
    dsimp [h,p,t,b]
    exact E.act_app f g y
  have C₁ : E.crit h₁ = p := square_critical Ch Hp
  have H₁ : E.act h₁ p = t := (square_agrees Hp).trans Ht
  have C₂ : E.crit h₂ = t := square_critical C₁ H₁
  have Eq₁ : E.act h₁ t = E.act h t := by
    have A := E.act_app h h p
    rwa [Ht] at A
  have Eq₂ : E.act h₂ t = E.act h t := (square_agrees H₁).trans Eq₁
  have BQ : b < q := fb.symm.trans_lt (E.act_strictMono f C)
  have QP : q < p := E.act_strictMono f (by omega)
  have PT : p < t := E.act_strictMono f (by omega)
  have HT : p < E.act h t := Hp.symm.trans_lt (E.act_strictMono h (QP.trans PT))
  have Cq : c < E.crit h := Ch.symm ▸ (show c < q by omega)
  have C₂t : c < E.crit h₂ := C₂.symm ▸ (show c < t by omega)
  have Bq : b < E.crit h := Ch.symm ▸ BQ
  have Bt : b < E.crit h₂ := C₂.symm ▸ (BQ.trans (QP.trans PT))
  have Pt : p < E.crit h₂ := C₂.symm ▸ PT
  let w := E.app h f
  let w' := E.app h₂ f
  have wc : E.crit w = c := by dsimp [w]; rw [E.crit_app,fc,E.crit_fix _ _ Cq]
  have wc' : E.crit w' = c := by dsimp [w']; rw [E.crit_app,fc,E.crit_fix _ _ C₂t]
  have wb : E.act w c = b := by dsimp [w]; rw [app_fixed Cq f,fb,E.crit_fix _ _ Bq]
  have wb' : E.act w' c = b := by dsimp [w']; rw [app_fixed C₂t f,fb,E.crit_fix _ _ Bt]
  have wa : E.act w a = p := by
    exact (app_fixed (Ch.symm ▸ (show a < q by omega)) f).trans Hp
  have wy : E.act w' y = p := by
    have Yt : y < E.crit h₂ := C₂.symm ▸ (show y < t by omega)
    exact (app_fixed Yt f).trans (E.crit_fix _ _ Pt)
  have wt : E.act w b = E.act h t := app_fixed Bq f
  have wt' : E.act w' b = E.act h t := (app_fixed Bt f).trans Eq₂
  refine ⟨b,p,E.act h t,By,BQ.trans QP,HT,w,w',row5 wc wb wa wt,row5 wc' wb' wy wt',?_⟩
  have Rt : y+1 < E.crit h₂ := C₂.symm ▸ (show y+1 < t by omega)
  have fixed : E.act w' (y+1) = E.act f (y+1) :=
    (app_fixed Rt f).trans (E.crit_fix h₂ _ (C₂.symm ▸ E.act_strictMono f By))
  have Rq : y+1 < E.crit h := by
    rw [Ch]
    exact By.trans BQ
  have high : E.act w (y+1) = E.act f (E.act g (y+1)) := by
    rw [app_fixed Rq f]
    exact E.act_app f g (y+1)
  rw [fixed,high]
  exact E.act_strictMono _ (By.trans (E.act_strictMono g (Nat.lt_succ_self y)))

#print axioms actual_reverse_orbit
end LogicUnity.CrossRepo.DotWitnessReverseOrbit
