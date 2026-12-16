import LogicUnity.CrossRepo.O3Gain2KidsAction

/-! A nest supremum inside each inactive prefix, followed by the two K′ limits. -/
namespace LogicUnity.CrossRepo.O3Gain2Bound
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.RawNumericLeaves (value_rank value_eq)
open LogicUnity.CrossRepo.DeepRequests (Term Items Roots Top)
open LogicUnity.CrossRepo.Gain2StrictDesc (Step0 desc0_inv)
open LogicUnity.CrossRepo.Gain2KPrimePath (KPRoot KP_lim KP_ok desc_KP)
open LogicUnity.CrossRepo.Gain2KPrimeLower (child)
open LogicUnity.CrossRepo.Gain2KPrimeRetained
open LogicUnity.CrossRepo.Gain2KPrimeProduct
open LogicUnity.CrossRepo.O2Gain2Simulation (Sim Nx)
open LogicUnity.CrossRepo.O3Gain2KidsAction
open LogicUnity.CrossRepo.Gain2CalibNest
open LogicUnity.CrossRepo.Gain2ClosedTypes (nextType mem_range_nextType)
open LogicUnity.CrossRepo.LevelReachOps (Λ Λ_fine)
open LogicUnity.CrossRepo.TransfiniteClosedTypes (f0)
open LogicUnity.CrossRepo.Gain2PtOmegaValue (evq)
open OriginalProblems.Patterns Proofs.N61
private abbrev O := Ordinal.{0}
private abbrev Kids := Term .kids
noncomputable def N : O := ⨆ m, nestValue m

open LogicUnity.CrossRepo.DeepRequestsBound (kfop kfop_good)

theorem nest_lt_W {m K : ℕ} (hm : 2^m ≤ K) : nestValue m < W K := by
  have hk : 1 ≤ K := Nat.one_le_two_pow.trans hm
  have e := (W_props K hk).2
  have lt : H (2^m) Delta (fun _ => 0) kfop 0 < W K := by
    have h := Hier_strict (ZE K) 0 (zero_lt_one : (0:O) < 1)
    rw [Hier_zero] at h
    exact (H_mono (hm.trans (Nat.le_succ K)) _ _ _ _).trans_lt h
  have step : ∀ {x : O}, x < W K → ω ^ x < W K := fun h =>
    ((isNormal_opow one_lt_omega0).strictMono h).trans_eq e
  unfold nestValue
  rw [Gain2PtOmegaWitness.evq_wrap,Gain2PtOmegaValue.copy_act]
  exact step (step lt)

theorem W_le_N (K : ℕ) : W K ≤ N :=
  (W_le_Vh K).trans ((H_mono (Nat.lt_two_pow_self (n := K+2)).le _ _ _ _).trans
    ((H_le_nestValue (K+2)).trans (Ordinal.le_iSup nestValue (K+2))))

/-- Put a closure point above each finite reading but still below the supremum. -/
theorem sandwich (m : ℕ) : ∃ K, 1 ≤ K ∧ nestValue m < W K ∧ W K ≤ N :=
  ⟨2^m,Nat.one_le_two_pow,nest_lt_W le_rfl,W_le_N _⟩

theorem N_eps : ω ^ N = N := by
  refine le_antisymm ((DeepRequestsLimit.push (isNormal_opow one_lt_omega0)
    (le_refl (⨆ m, nestValue m))).trans (Ordinal.iSup_le fun m => ?_)) (right_le_opow _ one_lt_omega0)
  obtain ⟨K,hk,h,l⟩ := sandwich m
  exact (opow_le_opow_right omega0_pos h.le).trans (((W_props K hk).2).le.trans l)

theorem eps_big {x : O} (h : ω ^ x = x) : ω < x := by
  have hp : 0 < x := (opow_pos _ omega0_pos).trans_eq h
  have h1 : (ω:O) ≤ x := by
    simpa only [opow_one,h] using opow_le_opow_right (omega0_pos : (0:O) < ω)
      (Order.one_le_iff_pos.2 hp)
  simpa only [opow_one,h] using (isNormal_opow (one_lt_omega0 : (1:O) < ω)).strictMono
    (one_lt_omega0.trans_le h1)

theorem N_large : 1 < N := one_lt_omega0.trans (eps_big N_eps)

/-- The prefix stays fixed as the simulated last forest varies over all nests. -/
theorem nest_action (n : ℕ) {k : Kids} (g : Good (slot k (iterLx (n+1)))) :
    r (box k) * N ≤ r (slot k (iterLx (n+1))) := by
  refine mul_sup (le_refl (⨆ m, nestValue m)) fun m => ?_
  let i : Items := .unit (iterLx n) (Nx 0 m)
  have s : Sim 0 true (iterLx (n+1)) i := by
    rw [iterLx_succ]; exact .nest m (.refl _)
  have ho : i.Ok Top 0 := by
    have d : ReflTransGen Step0 (slot k (iterLx (n+1))) (slot k i) := by
      rw [iterLx_succ]
      exact O2Gain2Simulation.expose ((ZCtx.root.node .nil).node k) rfl n m
    exact (g.down d).1.ok.2.2
  have hv : nestValue m ≤ weight i := by
    rw [weight_eq]; exact nestValue_le_evq_retainedNest n m
  exact (mul_le_mul_right hv _).trans (kids_action weight_factor g s ho)

/-- The successive Lx leaves lift the factor by repeated ω-th powers. -/
theorem iter_action (n : ℕ) {k : Kids} (g : Good (slot k (iterLx (n+1)))) :
    r (box k) * N ^ (ω ^ n) ≤ r (slot k (iterLx (n+1))) := by
  induction n generalizing k with
  | zero => rw [pow_zero,opow_one]; exact nest_action 0 g
  | succ n ih =>
    have d : ReflTransGen Step0 (slot k (iterLx (n+1+1))) (slot k (.node (iterLx (n+1)) .nil)) := by
      rw [iterLx_succ (n+1)]
      exact red_unit_Lx (n+1) ((ZCtx.root.node .nil).node k) rfl
    obtain ⟨p,h⟩ := g.down d
    have hx : 1 < N ^ (ω ^ n) := N_large.trans_le (by
      simpa only [opow_one] using opow_le_opow_right (zero_lt_one.trans N_large)
        (Order.one_le_iff_pos.2 (pow_pos (omega0_pos : (0:O) < ω) n)))
    rw [pow_succ,opow_mul]
    exact (leaf_action hx p fun _ _ gb => ih gb).trans h

theorem empty_box (g : Good (box .nil)) : 1 ≤ r (box .nil) := by
  have h := O1Gain2PrefixAction.rank_supLawful.leaf .nil g trivial
  rw [rank_subLawful.nil,zero_add] at h
  exact h

theorem group_power (n m : ℕ) (g : Good (groupRoot (n+1) m)) :
    (N ^ (ω ^ n)) ^ m ≤ r (groupRoot (n+1) m) := by
  induction m with
  | zero => rw [pow_zero]; exact empty_box g
  | succ m ih =>
    have eq : groupRoot (n+1) (m+1) = slot (groupKids (n+1) m) (iterLx (n+1)) :=
      congrArg box (Term.rep_succ ..)
    rw [eq] at g ⊢
    have p := (g.down (peel g).to_reflTransGen).1
    rw [pow_succ]
    exact (mul_le_mul_left (ih p) _).trans (iter_action n g)

theorem child_power (n : ℕ) (g : Good (child (n+1))) : N ^ (ω ^ n) ≤ r (child (n+1)) := by
  simpa only [pow_one,group_one] using group_power n 1 g

theorem parent_good : Good KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2 := by
  obtain ⟨_,v,s,α,h,hr⟩ := desc0_inv desc_KP DeepRequests.Block.blockRoot_ok
    Gain2Strict.c0_valid Gain2Strict.c0_stable DeepRequests.Block.blockRoot_rank
  exact ⟨⟨KP_ok,v,s,α,hr⟩,(value_eq hr).le.trans h⟩

theorem parent_power : N ^ (ω ^ ω) ≤ r KPRoot := by
  refine (DeepRequestsLimit.push (isNormal_opow N_large) (dyadic one_lt_omega0)).trans
    (Ordinal.iSup_le fun m => ?_)
  have e : 2^(m+1) = (2^(m+1)-1)+1 := by have := Nat.lt_two_pow_self (n := m+1); omega
  have d : Step0 KPRoot (child (2^(m+1))) := .lim (m+1) KP_lim
  rw [e] at d
  obtain ⟨g,h⟩ := parent_good.1.down (.single d)
  have hl : 2^m ≤ 2^(m+1)-1 := by rw [pow_succ]; have := Nat.lt_two_pow_self (n := m); omega
  have le : (ω:O) ^ (2^m : ℕ) ≤ ω ^ (2^(m+1)-1 : ℕ) := by
    rw [← opow_natCast,← opow_natCast]; exact opow_le_opow_right omega0_pos (Nat.cast_le.mpr hl)
  exact (opow_le_opow_right (zero_lt_one.trans N_large) le).trans ((child_power _ g).trans h)

/-- A downward closed set of good indices containing the dyadic indices is total. -/
private theorem all_indices {P : ℕ → Prop} (pred : ∀ n, P (n+1) → P n)
    (pow : ∀ j, P (2^j)) (n : ℕ) : P n := by
  suffices ∀ d, P (n+d) → P n from this (2^n - n) (by
    rw [Nat.add_sub_of_le Nat.lt_two_pow_self.le]; exact pow n)
  intro d
  induction d with
  | zero => exact id
  | succ d ih => exact fun h => ih (pred _ h)

theorem child_good (n : ℕ) : Good (child n) := by
  refine all_indices (P := fun j => Good (child j)) (fun j h => ?_) (fun j => ?_) n
  · exact (h.down (child_to_succ_prev j)).1.prefix
  · exact (parent_good.1.down (.single (.lim j KP_lim))).1

theorem group_good (n m : ℕ) : Good (groupRoot n m) := by
  refine all_indices (P := fun j => Good (groupRoot n j)) (fun j h => ?_)
    (fun j => ((child_good (n+1)).down (child_group n j)).1) m
  have eq : groupRoot n (j+1) = slot (groupKids n j) (iterLx n) := congrArg box (Term.rep_succ ..)
  rw [eq] at h
  exact (h.down (peel h).to_reflTransGen).1

theorem groups (n m : ℕ) : (N ^ (ω ^ n)) ^ m ≤ r (groupRoot (n+1) m) :=
  group_power n m (group_good _ _)

theorem children (n : ℕ) : N ^ (ω ^ n) ≤ r (child (n+1)) := child_power n (child_good _)

theorem two_groups : N * ω ^ (ω ^ N) ≤ r (groupRoot 1 2) := by
  have h := groups 0 2
  rw [pow_zero,opow_one,pow_two] at h
  rw [N_eps,N_eps]; exact h

private theorem omega_sq_lt_N : (ω : O) ^ 2 < N := by
  have h : (2:O) < N := by
    have := (natCast_lt_omega0 (2 : ℕ)).trans (eps_big N_eps)
    norm_num at this; exact this
  have lt := ((isNormal_opow one_lt_omega0).strictMono h).trans_eq N_eps
  rw [show (2:O) = ((2:ℕ):O) by norm_num,opow_natCast] at lt
  exact lt

theorem product_lt_two : N * ω ^ (ω ^ 2) < N * ω ^ (ω ^ N) := by
  apply (mul_lt_mul_iff_of_pos_left (zero_lt_one.trans N_large)).2
  rw [N_eps]
  exact (isNormal_opow one_lt_omega0).strictMono omega_sq_lt_N

theorem two_lt_power : N * ω ^ (ω ^ N) < N ^ (ω ^ ω) := by
  rw [N_eps,N_eps,← pow_two,← opow_natCast]
  exact (isNormal_opow N_large).strictMono ((natCast_lt_omega0 2).trans_le
    (right_le_opow ω one_lt_omega0))

/-- The witnessed raw rank and both strict comparisons. -/
theorem tower : HasRankRaw KPRoot.rows (r KPRoot) ∧
    DepthHierarchy.D ω f0 0 ≤ N ∧ N < N * ω ^ (ω ^ 2) ∧
    N * ω ^ (ω ^ 2) < N * ω ^ (ω ^ N) ∧ N * ω ^ (ω ^ N) < N ^ (ω ^ ω) ∧
    N ^ (ω ^ ω) ≤ r KPRoot ∧ r KPRoot ≤ BOCutSeries.gain 2 :=
  ⟨value_rank parent_good.1.ranked,Domega_le_nest,le_self_add.trans_lt additive_lt_product,
    product_lt_two,two_lt_power,parent_power,parent_good.2⟩

/-- Powering by ω^ω cannot cross *any* epsilon cut from below. -/
theorem power_lt_eps {x e : O} (he : ω ^ e = e) (h : x < e) : x ^ (ω ^ ω) < e := by
  have step : ∀ {a : O}, a < e → ω ^ a < e := fun ha =>
    ((isNormal_opow one_lt_omega0).strictMono ha).trans_eq he
  have hlim := Gain2ExactClosed1.omega_opow_limit (omega0_pos.trans (eps_big he))
  rw [he] at hlim
  have a : x + ω < e := by
    have b : ω ≤ ω ^ max x ω := le_max_right _ _ |>.trans (right_le_opow _ one_lt_omega0)
    have c : x ≤ ω ^ max x ω := le_max_left _ _ |>.trans (right_le_opow _ one_lt_omega0)
    have d := step (hlim.add_one_lt (max_lt h (eps_big he)))
    rw [opow_add,opow_one] at d
    refine (add_le_add c b).trans_lt ?_
    have l : (1:O)+1 ≤ ω := (isSuccLimit_omega0.add_one_lt one_lt_omega0).le
    have q := (mul_le_mul_right l (ω ^ max x ω)).trans_lt d
    rw [mul_add_one,mul_one] at q
    exact q
  have b : x * ω ^ ω < e := by
    have t := step a
    rw [opow_add] at t
    exact (mul_le_mul_left (right_le_opow x one_lt_omega0) _).trans_lt t
  have t := step b
  rw [opow_mul] at t
  exact (opow_le_opow_left _ (right_le_opow x one_lt_omega0)).trans_lt t

/-- Sharp cut test including strictness in the opposite direction. -/
theorem cut {e : O} (he : ω ^ e = e) :
    (N ^ (ω ^ ω) < e ↔ N < e) ∧ (e < N ^ (ω ^ ω) ↔ e ≤ N) := by
  have h : N < N ^ (ω ^ ω) := tower.2.2.1.trans (product_lt_two.trans two_lt_power)
  exact ⟨⟨h.trans, power_lt_eps he⟩,⟨fun a => le_of_not_gt fun b =>
    (power_lt_eps he b).not_ge a.le, fun a => a.trans_lt h⟩⟩

local notation "T" => nextType (Λ 1) 0
local notation "L" => Λ 2 0

theorem next_eps : ω ^ T = T := ((mem_range_nextType (Λ_fine 1).cal T).1 ⟨0,rfl⟩).1

theorem position :
    DepthHierarchy.D ω f0 0 ^ (ω ^ ω) < T ∧ T ≤ L ∧
    DepthHierarchy.D ω f0 0 ^ (ω ^ ω) ≤ N ^ (ω ^ ω) ∧
    (N ^ (ω ^ ω) < T ↔ N < T) ∧ (T < N ^ (ω ^ ω) ↔ T ≤ N) ∧
    (N ^ (ω ^ ω) < L ↔ N < L) ∧ (L < N ^ (ω ^ ω) ↔ L ≤ N) :=
  ⟨power_lt_eps next_eps Gain2CalibPosition.Domega_lt_nextType, Gain2Level2Upper.nextType_le_Λ2,
    opow_le_opow_left _ Domega_le_nest, (cut next_eps).1, (cut next_eps).2, cut ((Λ_fine 2).2 0)⟩

/-- A common bound for the point-dependent nest operators. -/
def Invariant (b : O) : Prop := 0 < b ∧ ∀ K x, x < b → Z K kfop x < b

theorem N_invariant : Invariant N := by
  refine ⟨zero_lt_one.trans N_large,?_⟩
  intro K x hx
  obtain ⟨m,hm⟩ := Ordinal.lt_iSup_iff.1 (show x < ⨆ m, nestValue m from hx)
  let j := max (2^m) (K+1)
  have h : x < W j := hm.trans (nest_lt_W (le_max_left _ _))
  rw [W,Gain2ClosedTypes.hier_one_eq] at h
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.1 h
  have mono : Monotone (Z j kfop) := ((rsZ j).2.1 kfop kfop_good).2
  have v : Z K kfop x ≤ Z j kfop x :=
    H_mono ((le_max_right _ _).trans (Nat.le_succ j)) _ _ _ _
  have t := Hier_iter_lt (ZE j) 0 0 (n+1)
  rw [Hier_zero,zero_add,Function.iterate_succ_apply'] at t
  exact (v.trans (mono hn.le)).trans_lt (t.trans_le (W_le_N j))

theorem N_least : IsLeast {b | Invariant b} N := by
  refine ⟨N_invariant,?_⟩
  intro b hb
  refine Ordinal.iSup_le fun m => ?_
  obtain ⟨j,_,lt,_⟩ := sandwich m
  refine lt.le.trans ?_
  rw [W,Gain2ClosedTypes.hier_one_eq]
  apply Ordinal.iSup_le
  intro n
  apply le_of_lt
  induction n with
  | zero => exact hb.1
  | succ n ih => rw [Function.iterate_succ_apply']; exact hb.2 j _ ih

/-- No rank, syntax or simulation in the residual cut problem. -/
theorem invariant_cut {e : O} (he : ω ^ e = e) :
    N ^ (ω ^ ω) < e ↔ ∃ b < e, Invariant b := by
  rw [(cut he).1]
  exact ⟨fun h => ⟨N,h,N_invariant⟩,fun ⟨_,h,p⟩ => (N_least.2 p).trans_lt h⟩

theorem next_cut : N ^ (ω ^ ω) < T ↔ ∃ b < T, Invariant b := invariant_cut next_eps

#print axioms N_invariant
#print axioms N_least
#print axioms invariant_cut
#print axioms next_cut
#print axioms sandwich
#print axioms N_eps
#print axioms nest_action
#print axioms iter_action
#print axioms group_power
#print axioms child_power
#print axioms parent_power
#print axioms child_good
#print axioms group_good
#print axioms groups
#print axioms children
#print axioms two_groups
#print axioms product_lt_two
#print axioms two_lt_power
#print axioms tower
#print axioms power_lt_eps
#print axioms cut
#print axioms position
end LogicUnity.CrossRepo.O3Gain2Bound
