import LogicUnity.CrossRepo.DeepPairs
import LogicUnity.CrossRepo.DeepSecondValue

/-! The exposed pointer over the first pair has rank exactly `longMinimum 1` (note A-R983).

`DeepPairs` gives `longMinimum 1 ≤ σ` for the rank σ of the exposed pointer over the
empty child block, σ being the supremum of the ranks `u n` of the tapes of n pairs.
Here every `u n` is shown to be below `longMinimum 1`, so σ is `longMinimum 1`. -/
namespace LogicUnity.CrossRepo.DeepPairsExact

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA5 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA4
open LogicUnity.CrossRepo BOGainLimit DepthHierarchy DepthLimits DeepPairs
open ParamChildBlockCofinality LongDepthKicks
open OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27 TransfiniteContexts
open scoped Ordinal

local notation "L" => longMinimum 1

private theorem tower_lt {x : O} (eps : (ω:O)^L = L) (h : x<L) : ω^ω^x<L := by
  have s := ((isNormal_opow one_lt_omega0).comp (isNormal_opow one_lt_omega0)).strictMono h
  have e : ((fun x : O => ω^x) ∘ fun x : O => ω^x) L = L := by
    change ω^ω^L = L
    rw [eps,eps]
  rw [e] at s
  exact s

/-- Every value of the recursion is below `longMinimum 1`. -/
theorem v_lt_long (n : ℕ) : v n<L := by
  obtain ⟨eps,fixed⟩ := longMinimum_one_depths.1
  have least := longMinimum_one_depths.2
  have c := calibrates 0
  induction n with
  | zero => rw [v_zero]; exact Proofs.N61.epsilon_pos eps
  | succ n ih =>
    have uL : u n<L := tower_lt eps ih
    have limU : IsSuccLimit (u n) :=
      isSuccLimit_opow_left isSuccLimit_omega0 (opow_pos _ omega0_pos).ne'
    have nf := ((good_depth (u n)).cal c).normal
    have zfix : ∀ i<u n,D i (scale 0) (D (u n) (scale 0) 0) = D (u n) (scale 0) 0 :=
      (range_limit limU c _).mp ⟨0,rfl⟩
    have zL : D (u n) (scale 0) 0<L :=
      (nf.strictMono (Proofs.N61.epsilon_pos eps)).trans_eq (fixed (u n) uL)
    have zeps : (ω:O)^(D (u n) (scale 0) 0) = D (u n) (scale 0) 0 :=
      ((good_depth 0).cal c).epsilon _ (zfix 0 (u_pos n))
    have vz : v n<D (u n) (scale 0) 0 := by
      by_contra h
      have le : D (u n) (scale 0) 0 ≤ v n := not_lt.mp h
      have vu : v n ≤ u n :=
        (right_le_opow _ one_lt_omega0).trans
          ((isNormal_opow one_lt_omega0).monotone (right_le_opow _ one_lt_omega0))
      have big : L ≤ D (u n) (scale 0) 0 :=
        least ⟨zeps,fun δ hδ => zfix δ (hδ.trans_le (le.trans vu))⟩
      exact ((big.trans le).not_gt ih).elim
    exact ((v_least n).2 ⟨vz,zfix⟩).trans_lt zL

theorem u_lt_long (n : ℕ) : u n<L :=
  tower_lt longMinimum_one_depths.1.1 (v_lt_long n)

/-- The exposed pointer over the empty child block has rank exactly `longMinimum 1`. -/
theorem pointer_exact {σ : O}
    (rank : HasRankRaw (BOReactivatedBridge.p5
      (ParamChildBlock.body (.nil : LogicUnity.Lanes.AstraA3.Roots))) σ) : σ = L := by
  have v : RawBLPWellFormed.Valid (ParamChildBlock.read (.nil : LogicUnity.Lanes.AstraA3.Roots)) :=
    compact_valid 1
  apply le_antisymm _ (long_le_pointer .nil v rank kicks)
  rw [pointer_rank_eq_iSup .nil v rank]
  exact Ordinal.iSup_le fun n => (copyRank_eq n).le.trans (u_lt_long n).le

/-- The literal pattern `compact 1` followed by the node row (0,1,2,5,8,9)/3 has rank
exactly `longMinimum 1`. -/
theorem part_rank : HasRankRaw (BOGainMultiplication.part 1 5) L := by
  obtain ⟨σ,_,rank⟩ := BOGainMultiplication.below_fifth 1 (compact_rank 1)
  have e : BOReactivatedBridge.p5 (ParamChildBlock.body (.nil : LogicUnity.Lanes.AstraA3.Roots)) =
      BOGainMultiplication.part 1 5 := by decide
  have h := pointer_exact (e.symm ▸ rank)
  rwa [h] at rank

/-! ### Strictness at the second gain -/

local notation "S" => smallVeblenOrdinal

theorem svo_lt_long : S<L := by
  obtain ⟨eps,fixed⟩ := longMinimum_one_depths.1
  have nfω := ((good_depth ω).cal (calibrates 0)).normal
  have ωL : ω<L := omega_lt_of_epsilon eps
  have h := nfω.strictMono ((zero_lt_one.trans one_lt_omega0).trans ωL)
  rwa [depth_omega_zero,fixed ω ωL] at h

private theorem long_pos : 0<L := Proofs.N61.epsilon_pos longMinimum_one_depths.1.1

/-- The multiplier steps of A-R975 started at `longMinimum 1`. -/
private noncomputable def G (y : O) : O := L*ParamChildBlock.factor^y

private theorem G_normal : IsNormal G :=
  (isNormal_mul_right long_pos).comp (isNormal_opow ParamChildBlock.factor_gt)

/-- S at zero, then `longMinimum 1` and the multiplier steps. -/
noncomputable def F (x : O) : O := if x = 0 then S else G (x-1)

private theorem one_add_sub {x : O} (hx : x ≠ 0) : 1+(x-1) = x :=
  Ordinal.add_sub_cancel_of_le (Order.one_le_iff_pos.mpr (pos_of_ne_zero hx))

private theorem succ_sub {x : O} (hx : x ≠ 0) : x+1-1 = x-1+1 := by
  apply Ordinal.sub_eq_of_add_eq
  rw [← add_assoc,one_add_sub hx]

private theorem one_add_le (y : O) : 1+y ≤ y+1 := by
  rcases lt_or_ge y ω with fin|inf
  · obtain ⟨n,rfl⟩ := lt_omega0.mp fin
    rw [← Nat.cast_one,← Nat.cast_add,← Nat.cast_add,Nat.add_comm]
  · rw [one_add_of_omega0_le inf]
    exact le_self_add

private theorem F_strict : StrictMono F := by
  intro x y xy
  have hy : y ≠ 0 := (zero_le.trans_lt xy).ne'
  unfold F
  rw [if_neg hy]
  by_cases hx : x = 0
  · rw [if_pos hx]
    have base : L ≤ G (y-1) := by
      have h := G_normal.monotone (zero_le : (0:O) ≤ y-1)
      simpa only [G,opow_zero,mul_one] using h
    exact svo_lt_long.trans_le base
  · rw [if_neg hx]
    apply G_normal.strictMono
    by_contra h
    have le : y-1 ≤ x-1 := not_lt.mp h
    have := add_le_add_right le 1
    rw [one_add_sub hy,one_add_sub hx] at this
    exact (this.not_gt xy).elim

private theorem F_normal : IsNormal F := by
  refine isNormal_iff.2 ⟨F_strict,?_⟩
  intro l hl y hy
  have l0 : l ≠ 0 := hl.ne_bot
  have sub : l-1 = l :=
    Ordinal.sub_eq_of_add_eq (one_add_of_omega0_le (omega0_le_of_isSuccLimit hl))
  change F l ≤ y
  unfold F
  rw [if_neg l0,sub]
  by_contra h
  obtain ⟨b,bl,yb⟩ := (G_normal.lt_iff_exists_lt hl).mp (not_le.mp h)
  have b1 : b+1<l := by
    rw [← Order.succ_eq_add_one]; exact hl.isSuccPrelimit.succ_lt bl
  have le : b ≤ b+1-1 := (Ordinal.le_sub_of_le (le_add_self : (1:O) ≤ b+1)).mpr (one_add_le b)
  have up : G b ≤ F (b+1) := by
    unfold F
    rw [if_neg (by simp)]
    exact G_normal.monotone le
  exact (yb.not_ge (up.trans (hy (b+1) b1))).elim

private theorem roots_zero (i : LogicUnity.Lanes.AstraA3.Roots) (h : i.eval.val = 0) :
    i = .nil := by
  cases i with
  | nil => rfl
  | node i k =>
    exfalso
    have pos : (0:O) < i.eval.val+ω^k.eval.val :=
      (opow_pos _ omega0_pos).trans_le le_add_self
    exact pos.ne' h

private theorem F_step : ParamChildBlock.LeafStep F := by
  intro i ρ σ v h bound k
  by_cases x0 : i.eval.val = 0
  · have e := roots_zero i x0
    subst e
    rw [x0,zero_add]
    have one : F 1 = L := by
      unfold F
      rw [if_neg one_ne_zero,Ordinal.sub_self]
      simp [G]
    rw [one]
    exact (pointer_exact k).ge
  · have step : F (i.eval.val+1) = F i.eval.val*ParamChildBlock.factor := by
      unfold F
      rw [if_neg (by simp),if_neg x0,succ_sub x0]
      simp only [G,opow_add_one,mul_assoc]
    rw [step]
    exact (mul_le_mul_left bound _).trans (ParamChildBlock.leaf_factor i v h k)

/-- `longMinimum 1` is strictly below the second literal gain. -/
theorem long_lt_gain_two : L<BOCutSeries.gain 2 := by
  have z : F 0 ≤ BOCutSeries.gain 1 := by
    unfold F
    rw [if_pos rfl,BOCutSeries.gain_one]
  have top := ParamChildBlock.gain_two_normal F_normal z F_step
  have S0 : S ≠ 0 := (zero_le.trans_lt svo_lt_long |>.ne' |> fun _ => by
    have h := DeepSecondValue.svo_pos
    exact h.ne')
  have sub : S-1 = S := by
    apply Ordinal.sub_eq_of_add_eq
    exact one_add_of_omega0_le (omega0_le_of_isSuccLimit DeepSecondValue.svo_limit)
  have val : F S = L*ParamChildBlock.factor^S := by
    unfold F
    rw [if_neg S0,sub]
    rfl
  have big : L<L*ParamChildBlock.factor^S := by
    have one : (1:O)<ParamChildBlock.factor^S :=
      one_lt_opow.mpr ⟨ParamChildBlock.factor_gt,S0⟩
    simpa only [mul_one] using (isNormal_mul_right long_pos).strictMono one
  exact (big.trans_eq val.symm).trans_le top

#print axioms v_lt_long
#print axioms pointer_exact
#print axioms part_rank
#print axioms long_lt_gain_two
end LogicUnity.CrossRepo.DeepPairsExact
