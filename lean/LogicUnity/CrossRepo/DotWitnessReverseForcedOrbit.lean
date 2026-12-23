import LogicUnity.CrossRepo.DotWitnessReverseOrbit
import LogicUnity.CrossRepo.DotWitnessReverseGap
import LogicUnity.CrossRepo.RealizeTapePointwiseSlide

namespace LogicUnity.CrossRepo.DotWitnessReverseForcedOrbit

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open AppFiniteCriticalAction
open AppPartialCopy
open RealizeQiUniversality RealizeAbstractTables RealizeCompletion RealizeQiComparison RealizeTapeRecognition RealizeQiLeast
open RealizeTapePointwise (Slide)
open DotWitnessReverseGap (nat_expands)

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

private theorem slide_actual (H : Leveled) (n : ℕ) :
    ∃ f : (initial H).A, ∀ i ≤ 2^n, (initial H).act f i = 2^n + i := by
  let b := (2:ℕ)^n
  let N := b+b+1
  obtain ⟨w,S⟩ := (Slide.pow n) N (by change b+b < b+b+1; omega)
  refine ⟨term (initial H) (root H) w,?_⟩
  intro i I
  have h := (RealizeFiniteObservers.atom (initial H) (root H) N w).image i
    (show i ≤ N by change i ≤ b+b+1; change i ≤ b at I; omega)
  rw [S i I] at h
  simp only [initial_gamma] at h
  exact (min_eq_iff.mp h).elim (fun x => x.1) (fun x => by have e : N = b+i := x.1; dsimp [N] at e; omega)

/-- Arbitrarily far out in the gap this gives a separation from *all*
words of the smaller pin row, not simply a crossing of chosen words.
The complete-tape admissibility and lower dominance box are not claimed. -/
theorem forced_reverse_orbit (H : Leveled) {a y u : ℕ}
    (A : 0 < a) (AY : a < y) (YU : y < u) :
    ∃ b d : ℕ, u < b ∧ b+y < d ∧
      (∃ w : (initial H).A, RowActs (initial H) w [0,a,b,b+y,d] 2) ∧
      (∃ w : (initial H).A, RowActs (initial H) w [0,y,b,b+y,d] 2 ∧
        (initial H).act w u = b+u) ∧
      (∀ w : (initial H).A, RowActs (initial H) w [0,a,b,b+y,d] 2 →
        b+u < (initial H).act w u) := by
  let E := initial H
  obtain ⟨g₀,c₀,y₀⟩ := jump H AY
  let g' := term E (root H) g₀
  have c' : E.crit g' = a := c₀
  have y' : E.act g' a = y := y₀
  let k := E.act g' y
  have YK : y < k := y'.symm.trans_lt (E.act_strictMono g' AY)
  let n := u + k + 1
  let b := (2:ℕ)^n
  have nb : n < b := Nat.lt_two_pow_self
  have UB : u < b := by dsimp [n] at nb; omega
  have KB : k < b := by dsimp [n] at nb; omega
  obtain ⟨j₀,jc,jb⟩ := jump H KB
  let j := term E (root H) j₀
  let g := E.app j g'
  have jc' : E.crit j = k := jc
  have jb' : E.act j k = b := jb
  have ya : a < E.crit j := by rw [jc']; omega
  have yy : y < E.crit j := by rw [jc']; exact YK
  have gc : E.crit g = a := by dsimp [g]; rw [E.crit_app,c',E.crit_fix _ _ ya]
  have gy : E.act g a = y := by dsimp [g]; rw [app_fixed ya,y',E.crit_fix _ _ yy]
  have gb : E.act g y = b := (app_fixed yy g').trans jb'
  obtain ⟨f,S⟩ := slide_actual H n
  change ∀ i ≤ b, E.act f i = b+i at S
  have fb : E.act f 0 = b := by simpa using S 0 (Nat.zero_le b)
  have fc : E.crit f = 0 := by
    by_contra h
    have K := E.crit_fix f 0 (Nat.pos_of_ne_zero h)
    omega
  let q := b+a
  let p := b+y
  let t := b+b
  let h := E.app f g
  let h₁ := E.app h h
  let h₂ := E.app h₁ h₁
  have Ch : E.crit h = q := by dsimp [h,q]; rw [E.crit_app,gc,S a (by omega)]
  have Hp : E.act h q = p := by
    rw [show q = E.act f a from (S a (by omega)).symm]
    rw [E.act_app,gy]; exact S y (by omega)
  have Ht : E.act h p = t := by
    rw [show p = E.act f y from (S y (by omega)).symm]
    rw [E.act_app,gb]; exact S b le_rfl
  have C₁ : E.crit h₁ = p := square_critical Ch Hp
  have H₁ : E.act h₁ p = t := (square_agrees Hp).trans Ht
  have C₂ : E.crit h₂ = t := square_critical C₁ H₁
  have Eq₁ : E.act h₁ t = E.act h t := by
    have B := E.act_app h h p
    rwa [Ht] at B
  have Eq₂ : E.act h₂ t = E.act h t := (square_agrees H₁).trans Eq₁
  have Bq : b < E.crit h := by rw [Ch]; dsimp [q]; omega
  have Bt : b < E.crit h₂ := by rw [C₂]; dsimp [t]; omega
  have Pt : p < E.crit h₂ := by rw [C₂]; dsimp [p,t]; omega
  have Cq : 0 < E.crit h := (Nat.zero_le b).trans_lt Bq
  have Ct : 0 < E.crit h₂ := (Nat.zero_le b).trans_lt Bt
  have dP : p < E.act h t := Hp.symm.trans_lt (E.act_strictMono h (by dsimp [q,t]; omega))
  let w := E.app h f
  let v := E.app h₂ f
  have wc : E.crit w = 0 := by dsimp [w]; rw [E.crit_app,fc,E.crit_fix _ _ Cq]
  have vc : E.crit v = 0 := by dsimp [v]; rw [E.crit_app,fc,E.crit_fix _ _ Ct]
  have wb : E.act w 0 = b := by dsimp [w]; rw [app_fixed Cq f,fb,E.crit_fix _ _ Bq]
  have vb : E.act v 0 = b := by dsimp [v]; rw [app_fixed Ct f,fb,E.crit_fix _ _ Bt]
  have wa : E.act w a = p := by
    exact ((app_fixed ((show a < b by omega).trans Bq) f).trans
      (congrArg (E.act h) (S a (by omega)))).trans Hp
  have vy : E.act v y = p := by
    exact ((app_fixed ((show y < b by omega).trans Bt) f).trans
      (congrArg (E.act h₂) (S y (by omega)))).trans (E.crit_fix _ _ Pt)
  have wt : E.act w b = E.act h t :=
    (app_fixed Bq f).trans (congrArg (E.act h) (S b le_rfl))
  have vt : E.act v b = E.act h t :=
    ((app_fixed Bt f).trans (congrArg (E.act h₂) (S b le_rfl))).trans Eq₂
  have vu : E.act v u = b+u := by
    dsimp [v]
    rw [app_fixed (UB.trans Bt) f,S u UB.le,E.crit_fix h₂ _ (by rw [C₂]; dsimp [t]; omega)]
  refine ⟨b,E.act h t,UB,dP,⟨w,row5 wc wb wa wt⟩,⟨v,row5 vc vb vy vt,vu⟩,?_⟩
  intro z Z
  have ZE : E.act z a = b+y := Z.2 1 (by simp)
  have L := nat_expands (E.act_strictMono z) (show a ≤ u by omega)
  rw [ZE] at L
  change b+u < E.act z u
  omega

#print axioms forced_reverse_orbit

end LogicUnity.CrossRepo.DotWitnessReverseForcedOrbit
