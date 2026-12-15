import LogicUnity.CrossRepo.AppMovingSameCapNumeric

/-! The fixed region of the same-cap order. A state whose cap top is
below the stage pivot, or whose reverse depth is below the stage's dyadic
block `2^pivot`, keeps its depth under every later transport, so it is
accessible for `SameCapLess` by plain induction on depth. Consequently any
infinite same-cap descent lives strictly above the pivot and at depth at
least `2^pivot` at *every* index, not just eventually. -/
namespace LogicUnity.CrossRepo.AppMovingSameCapLow

open LogicUnity.TrackA LaverFBridge AppDyadicCritical AppDyadicOutputBound
open AppMovingObserverBarrier AppMovingObserver AppMovingRawLift AppSourceSupply
open AppMovingCapDichotomy AppMovingSameCapNumeric
open AppFirstMovingCap (depth)

variable {H : Leveled}

/-- Keys on which transport is the identity on depth. -/
def Fixed (H : Leveled) (x : ℕ × ℕ × ℕ) : Prop :=
  x.2.1<AppFirstMovingCap.pivot H x.1 ∨ x.2.2<2^(AppFirstMovingCap.pivot H x.1)

private theorem pivot_lt (n : ℕ) : AppFirstMovingCap.pivot H n<AppFirstMovingCap.pivot H (n+1) := by
  unfold AppFirstMovingCap.pivot
  exact kappa_strictMono _ _ (by omega)

theorem fixed_step {n k d : ℕ} (fx : Fixed H (n,k,d)) (hd : d<2^k) :
    Fixed H (n+1,topMap H n k,depthMap H n k d) ∧ depthMap H n k d=d ∧
      depthMap H n k d<2^(topMap H n k) := by
  rcases lt_or_ge k (AppFirstMovingCap.pivot H n) with low|high
  · obtain ⟨t,e⟩ := below_pivot_fix (H:=H) low hd
    refine ⟨Or.inl ?_,e,?_⟩
    · change topMap H n k<AppFirstMovingCap.pivot H (n+1)
      rw [t]; exact low.trans (pivot_lt n)
    · rw [t,e]; exact hd
  · have dl : d<2^(AppFirstMovingCap.pivot H n) := by
      rcases fx with f|f
      · exact absurd f (not_lt.mpr high)
      · exact f
    have e := depthMap_fix (H:=H) high dl
    have kl : k≤topMap H n k := by
      unfold topMap tr
      rw [←canonical_read_action]
      exact le_act _ _ k
    refine ⟨Or.inr ?_,e,?_⟩
    · change depthMap H n k d<2^(AppFirstMovingCap.pivot H (n+1))
      rw [e]
      exact dl.trans (Nat.pow_lt_pow_right (by decide) (pivot_lt n))
    · rw [e]
      exact hd.trans_le (Nat.pow_le_pow_right (by decide) kl)

theorem fixed_iter {n k d : ℕ} (fx : Fixed H (n,k,d)) (hd : d<2^k) (e : ℕ) :
    Fixed H (n+e,topIter H n k e,depthIter H n k d e) ∧ depthIter H n k d e=d ∧
      depthIter H n k d e<2^(topIter H n k e) := by
  induction e with
  | zero => exact ⟨fx,rfl,hd⟩
  | succ e ih =>
    obtain ⟨f,eq,lt⟩ := fixed_step ih.1 ih.2.2
    refine ⟨?_,?_,?_⟩
    · exact f
    · exact eq.trans ih.2.1
    · exact lt

theorem fixed_below {X Y : State H} (fx : Fixed H (key Y)) (go : SameCapLess X Y) :
    Fixed H (key X) ∧ depth X.localCap<depth Y.localCap := by
  obtain ⟨e,st,top,lt⟩ := sameCapLess_iff.mp go
  obtain ⟨f,eq,_⟩ := fixed_iter fx (depth_lt_pow Y.localCap) e
  refine ⟨?_,eq ▸ lt⟩
  change Fixed H (X.stage,X.localCap.top,depth X.localCap)
  change X.stage=Y.stage+e at st
  change X.localCap.top=_ at top
  rw [st,top]
  rcases f with f|f
  · exact Or.inl f
  · exact Or.inr (lt.trans f)

theorem acc_of_fixed (S : State H) (fx : Fixed H (key S)) : Acc SameCapLess S := by
  refine (InvImage.wf (fun S : State H => depth S.localCap) wellFounded_lt).induction
    (C:=fun s => Fixed H (key s) → Acc SameCapLess s) S ?_ fx
  intro y ih fy
  exact .intro y (fun x go => ih x (fixed_below fy go).2 (fixed_below fy go).1)

/-- Every element of an infinite same-cap descent is strictly above its
stage pivot, at reverse depth at least the stage's dyadic block. -/
theorem chain_outside_fixed (w : ℕ → State H) (step : ∀ i, SameCapLess (w (i+1)) (w i))
    (i : ℕ) : AppFirstMovingCap.pivot H (w i).stage<(w i).localCap.top ∧
      2^(AppFirstMovingCap.pivot H (w i).stage)≤depth (w i).localCap := by
  have notAcc : ¬Acc SameCapLess (w i) := by
    intro a
    exact (not_acc_iff_exists_descending_chain.mpr
      ⟨fun j => w (i+j),rfl,fun j => by simpa only [Nat.add_assoc] using step (i+j)⟩) a
  have nf : ¬Fixed H (key (w i)) := fun f => notAcc (acc_of_fixed _ f)
  unfold Fixed at nf
  push Not at nf
  obtain ⟨a,b⟩ := nf
  refine ⟨lt_of_le_of_ne a ?_,b⟩
  intro eq
  have := depth_lt_pow (w i).localCap
  change 2^(AppFirstMovingCap.pivot H (w i).stage)≤depth (w i).localCap at b
  rw [eq] at b
  omega

#print axioms fixed_iter
#print axioms acc_of_fixed
#print axioms chain_outside_fixed

end LogicUnity.CrossRepo.AppMovingSameCapLow
