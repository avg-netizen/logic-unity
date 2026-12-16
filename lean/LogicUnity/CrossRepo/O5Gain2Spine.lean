import LogicUnity.CrossRepo.O5Gain2Level2

/-! The natural base at K enumerates the positive initial segments closed
under the K-th stem. Its minimum is exactly W K. -/
namespace LogicUnity.CrossRepo.O5Gain2Spine
open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.DeepRequestsBound (kfop kfop_good)
open LogicUnity.CrossRepo.Gain2ClosedTypes (ClosedOver nextType mem_range_nextType hier_one_eq)
open LogicUnity.CrossRepo.Gain2CalibNest (Z W ZE rsZ)
open LogicUnity.CrossRepo.LevelReachOps (Fine Λ)
open LogicUnity.CrossRepo.O3Gain2Bound (N N_least N_invariant)
open LogicUnity.CrossRepo.O5Gain2Level2
private abbrev O := Ordinal.{0}

def Stable (K : ℕ) (b : O) := 0 < b ∧ ∀ x, x < b → Z K kfop x < b

noncomputable def base (K : ℕ) := enumOrd {w | Stable K w}

theorem stable_hier (K : ℕ) (s : O) : Stable K (Hier (Z K kfop) 1 s) := by
  refine ⟨zero_le.trans_lt (TransfiniteClosedTypesGain.lt_hier (ZE K) s),?_⟩
  intro x hx
  rw [hier_one_eq] at hx
  obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.1 hx
  have t := Hier_iter_lt (ZE K) 0 s (n+1)
  rw [Hier_zero,zero_add,Function.iterate_succ_apply'] at t
  exact (((rsZ K).2.1 kfop kfop_good).2 hn.le).trans_lt t

theorem Stable.bound {K : ℕ} {b : O} (hb : Stable K b) {s : O} (hs : s < b) :
    Hier (Z K kfop) 1 s ≤ b := by
  rw [hier_one_eq]
  refine Ordinal.iSup_le fun n => le_of_lt ?_
  induction n with
  | zero => exact hs
  | succ n ih => rw [Function.iterate_succ_apply']; exact hb.2 _ ih

theorem base_unbounded (K : ℕ) : ¬ BddAbove {w | Stable K w} := by
  rintro ⟨b,h⟩
  exact (TransfiniteClosedTypesGain.lt_hier (ZE K) b).not_ge (h (stable_hier K b))

theorem base_mem (K : ℕ) (w : O) : w ∈ Set.range (base K) ↔ Stable K w := by
  rw [base,range_enumOrd (base_unbounded K)]; rfl

theorem base_normal (K : ℕ) : Order.IsNormal (base K) := by
  refine isNormal_enumOrd ?_ (base_unbounded K)
  intro t sub ne bd
  obtain ⟨z,hz⟩ := ne
  refine ⟨(sub hz).1.trans_le (le_csSup bd hz),?_⟩
  intro x hx
  obtain ⟨b,hb,xb⟩ := (lt_csSup_iff bd ⟨z,hz⟩).1 hx
  exact ((sub hb).2 _ xb).trans_le (le_csSup bd hb)

theorem base_zero (K : ℕ) : base K 0 = W K := by
  have st := (base_mem K _).1 ⟨0,rfl⟩
  refine le_antisymm ?_ (st.bound st.1)
  obtain ⟨i,hi⟩ := (base_mem K _).2 (stable_hier K 0)
  exact ((base_normal K).monotone zero_le).trans_eq hi

theorem base_fine {K : ℕ} (hk : 1 ≤ K) : Fine (base K) := by
  refine ⟨base_normal K,fun i => ?_⟩
  have st := (base_mem K _).1 ⟨i,rfl⟩
  refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
  by_contra! h
  have step (x : O) (hx : x < base K i) : (ω:O)^x < base K i :=
    (((isNormal_opow one_lt_omega0).strictMono (TransfiniteClosedTypesGain.lt_hier (ZE K) x)).trans_eq
      (W_common hk x).1).trans_le (st.bound hx)
  have lim : IsSuccLimit (base K i) := by
    refine ⟨fun m => st.1.not_ge (m zero_le),fun x hx => ?_⟩
    exact hx.2 (ZE K x) (st.2 x hx.1)
  obtain ⟨x,hx,l⟩ := ((isNormal_opow one_lt_omega0).lt_iff_exists_lt lim).1 h
  exact l.not_ge (step x hx).le

theorem W_restart {K : ℕ} (hk : 1 ≤ K) : ClosedOver (base K) (W (K+1)) :=
  Z_restart (base_fine hk) (fun t => (base_mem _ _).2 (stable_hier K t)) 0

theorem W_strict {K : ℕ} (hk : 1 ≤ K) : W K < nextType (base K) 0 ∧
    nextType (base K) 0 ≤ W (K+1) := by
  have a := base_fine hk
  refine ⟨(base_zero K).symm.trans_lt (lt_of_closed a ((mem_range_nextType a.cal _).1 ⟨0,rfl⟩)),?_⟩
  obtain ⟨i,e⟩ := (mem_range_nextType a.cal _).2 (W_restart hk)
  exact ((Gain2ClosedTypes.nextType_normal a.cal).monotone zero_le).trans_eq e

theorem N_least_common : IsLeast {w | ∀ K : ℕ, base K w = w} N := by
  constructor
  · intro K
    refine le_antisymm ?_ (base_normal K).strictMono.le_apply
    apply le_of_forall_lt
    intro x hx
    obtain ⟨b,hb,xb⟩ := ((base_normal K).lt_iff_exists_lt (show IsSuccLimit N from by
      have h := Gain2ExactClosed1.omega_opow_limit N_invariant.1
      rwa [O3Gain2Bound.N_eps] at h)).1 hx
    obtain ⟨m,hm⟩ := Ordinal.lt_iSup_iff.1 (show b < ⨆ m, Gain2CalibNest.nestValue m from hb)
    let j := max (2^m) (K+1)
    have bj : b < W j := hm.trans (O3Gain2Bound.nest_lt_W (le_max_left _ _))
    have hj : 1 ≤ j := (Nat.succ_pos K).trans_le (le_max_right _ _)
    have fix : base j (W (j+1)) = W (j+1) := fixed_of_closed (base_fine hj) (W_restart hj)
    have sub : Set.range (base j) ⊆ Set.range (base K) := by
      intro z hz
      have a := (base_mem _ _).1 hz
      refine (base_mem _ _).2 ⟨a.1,fun y hy => ?_⟩
      exact (Gain2CalibNest.H_mono ((le_max_right _ _).trans (Nat.le_succ j)) _ _ _ _).trans_lt
        (a.2 y hy)
    have le := LevelReachOps.le_of_range_sub (base_normal K).strictMono (base_normal j).strictMono sub b
    exact (xb.trans_le (le.trans ((base_normal j).monotone
      (bj.le.trans ((W_strict hj).1.le.trans (W_strict hj).2))))).trans_le
        (fix.le.trans (O3Gain2Bound.W_le_N _))
  · intro w hw
    have st (K : ℕ) : Stable K w := (base_mem _ _).1 ⟨w,hw K⟩
    exact N_least.2 ⟨(st 0).1,fun K => (st K).2⟩

theorem N_eq : N = derivFamily base 0 := by
  refine le_antisymm (N_least_common.2 ((mem_range_derivFamily base_normal).1 ⟨0,rfl⟩)) ?_
  obtain ⟨i,e⟩ := (mem_range_derivFamily base_normal).2 N_least_common.1
  exact ((isNormal_derivFamily base).monotone zero_le).trans_eq e

/-- A tower cut is exactly a cofinality problem for the least stability points. -/
theorem cofinal_iff (b : O) : b ≤ N ↔ ∀ x < b, ∃ K, x < base K 0 := by
  constructor
  · intro h x hx
    obtain ⟨m,hm⟩ := Ordinal.lt_iSup_iff.1 (show x < ⨆ m, Gain2CalibNest.nestValue m from hx.trans_le h)
    exact ⟨2^m,by rw [base_zero]; exact hm.trans (O3Gain2Bound.nest_lt_W le_rfl)⟩
  · intro h
    apply le_of_forall_lt
    intro x hx
    obtain ⟨K,hK⟩ := h x hx
    rw [base_zero] at hK
    exact hK.trans (O4Gain2PinN.W_lt_N K)

theorem tower_cut : towerMinimum 2 ≤ N ↔ ∀ x < towerMinimum 2, ∃ K, x < base K 0 :=
  cofinal_iff _

theorem howard_cut : howardThreshold ≤ N ↔ ∀ n, ∃ K, towerMinimum n < base K 0 := by
  constructor
  · intro h n
    exact (cofinal_iff _).1 h _ ((towerMinimum_strictMono (Nat.lt_succ_self n)).trans_le
      (Ordinal.le_iSup towerMinimum (n+1)))
  · intro h
    refine Ordinal.iSup_le fun n => ?_
    obtain ⟨K,hK⟩ := h n
    rw [base_zero] at hK
    exact hK.le.trans (O3Gain2Bound.W_le_N K)

#print axioms N_eq
#print axioms cofinal_iff
#print axioms tower_cut
#print axioms howard_cut
#print axioms stable_hier
#print axioms Stable.bound
#print axioms base_unbounded
#print axioms base_mem
#print axioms base_normal
#print axioms base_zero
#print axioms base_fine
#print axioms W_restart
#print axioms W_strict
#print axioms N_least_common
end LogicUnity.CrossRepo.O5Gain2Spine
