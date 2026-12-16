import LogicUnity.CrossRepo.O4Gain2PinN

/-! The closed-type step is uniform in the base. A copy head lifts the
*operator* acting on bases, not just an ordinal type index. -/
namespace LogicUnity.CrossRepo.O5Gain2Level2
open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.Lanes.AstraA3 (Transformer iter_zero iter_succ)
open LogicUnity.Lanes.OpusA4 (Lv Lv_zero Lv_succ Lv_limit)
open LogicUnity.CrossRepo.DeepStem
open LogicUnity.CrossRepo.DeepRequestsBound (kfop kfop_good)
open LogicUnity.CrossRepo.Gain2ClosedTypes (ClosedOver nxt nextType mem_range_nextType step_le)
open LogicUnity.CrossRepo.TransfiniteClosedTypesGain (lt_hier closedOver_tail)
open LogicUnity.CrossRepo.Gain2NestedLevels (Good good_X0 it_le_cp)
open LogicUnity.CrossRepo.Gain2ExactClosed1 (X δ omega_opow_limit)
open LogicUnity.CrossRepo.Gain2CalibPsi (Y1 Y0_eq)
open LogicUnity.CrossRepo.Gain2CalibNest
open LogicUnity.CrossRepo.LevelReachOps
open LogicUnity.CrossRepo.O3Gain2Bound (N)
open LogicUnity.CrossRepo.O4Gain2PinN (W_lt_N)
private abbrev O := Ordinal.{0}

def Tracks (h f : Op) : Prop := ∀ s, nxt f s ≤ Hier h 1 s

def Promotes (U : Transformer) (S : Op → Op) : Prop :=
  ∀ {h f : Op}, Exp h → Fine f → Tracks h f → Tracks (U h) (S f)

theorem Tracks.closed {h f v : Op} (t : Tracks h f) (hh : Exp h) (hf : Fine f)
    (hv : Exp v) {s b : O} (hb : b < Hier v 1 s)
    (dom : ∀ x, b < x → X 0 h x ≤ v x) : ClosedOver f (Hier v 1 s) :=
  closedOver_tail hf.cal hv (fun x hx =>
    (step_le hf.cal hh t (zero_le.trans_lt hx)).trans (dom x hx)) hb

theorem promotes_next {U : Transformer} (u : Good U) : Promotes U nextType := by
  intro h f hh hf t s
  have a := lt_hier (u.exp hh) s
  exact csInf_le' ⟨a,(mem_range_nextType hf.cal _).2
    (t.closed hh hf (u.exp hh) (zero_le.trans_lt a) (fun x _ => u.2 _ hh x))⟩

theorem fixed_of_closed {f : Op} (hf : Fine f) {w : O} (c : ClosedOver f w) : f w = w :=
  (nextType_good f hf).2 w ((mem_range_nextType hf.cal _).2 c)

section
variable {U : Transformer} {S : Op → Op} (u : Good U) (a : GoodOp S) (p : Promotes U S)
include u a p

/-- Transfinite lifting along arbitrary good level operators. At a limit the
extra application of U forces *fixedness* at each earlier stage. -/
theorem tracks_it {h f : Op} (hh : Exp h) (hf : Fine f) (t : Tracks h f) :
    ∀ β, Tracks (it U β h) (Lv S f β) := by
  intro β
  induction β using Ordinal.limitRecOn with
  | zero => rw [iter_zero,Lv_zero]; exact t
  | add_one β ih => rw [iter_succ,Lv_succ]; exact p (it_exp u.1 hh β) (lv_fine a hf β) ih
  | limit l hl ih =>
    intro s
    have e := it_exp u.1 hh l
    have lt := lt_hier e s
    refine csInf_le' ⟨lt,?_⟩
    rw [Lv_limit _ _ hl,mem_range_derivFamily (fun j : Set.Iio l => (lv_fine a hf j.1).1)]
    intro j
    have ej := it_exp u.1 hh j.1
    refine fixed_of_closed (lv_fine a hf j.1) ((ih j.1 j.2).closed ej (lv_fine a hf j.1) e
      (zero_le.trans_lt lt) (fun x _ => ?_))
    refine (u.2 _ ej x).trans ?_
    have d := (it_strict u.1 hh x).monotone (hl.add_one_lt j.2).le
    rw [iter_succ] at d
    exact d

/-- Read a diagonal as a member of the actual Up range. -/
theorem diagonal_mem {h f v : Op} (hh : Exp h) (hf : Fine f) (t : Tracks h f)
    (hv : Exp v) (dom : ∀ β x, β < x → it U (β+1) h x ≤ v x) (s : O) :
    Hier v 1 s ∈ Set.range (Up S f) := by
  let w := Hier v 1 s
  have c (β : O) (hb : β < w) : ClosedOver (Lv S f β) w := by
    have e := it_exp u.1 hh β
    refine (tracks_it u a p hh hf t β).closed e (lv_fine a hf β) hv hb (fun x hx => ?_)
    have d := dom β x hx
    rw [iter_succ] at d
    exact (u.2 _ e x).trans d
  have pos : 0 < w := zero_le.trans_lt (lt_hier hv s)
  have lim := omega_opow_limit pos
  rw [(c 0 pos).1] at lim
  refine (mem_range_Up a hf w).2 ?_
  rw [Lv_limit _ _ lim,mem_range_derivFamily (fun j : Set.Iio w => (lv_fine a hf j.1).1)]
  exact fun j => fixed_of_closed (lv_fine a hf j.1) (c j.1 j.2)

theorem promotes_up {V : Transformer} (v : Good V)
    (dom : ∀ h, Exp h → ∀ x, deepStem 0 U 0 h x ≤ V h x) : Promotes V (Up S) := by
  intro h f hh hf t s
  exact csInf_le' ⟨lt_hier (v.exp hh) s,diagonal_mem u a p hh hf t (v.exp hh)
    (fun _ x hx => (it_le_cp u.1 hh hx).trans (dom h hh x)) s⟩
end

noncomputable def C : ℕ → Transformer
  | 0 => X 0
  | n+1 => deepStem 0 (C n) 0

theorem C_good : ∀ n, Good (C n)
  | 0 => good_X0
  | n+1 => ⟨deepStem_raises 0 (C_good n).1 0,fun h hh x =>
      ((C_good n).2 h hh x).trans (self_lt 0 (C_good n).1 hh x).le⟩

theorem C_promotes (n i : ℕ) (hi : i ≤ n) : Promotes (C n) (Lift i) := by
  induction n generalizing i with
  | zero =>
    have : i = 0 := by omega
    subst i
    rw [Lift]
    intro h f
    exact promotes_next (C_good 0)
  | succ n ih =>
    cases i with
    | zero => rw [Lift]; exact promotes_next (C_good _)
    | succ i =>
      rw [Lift]
      exact promotes_up (C_good n) (lift_good i) (ih i (Nat.le_of_succ_le_succ hi))
        (C_good (n+1)) (fun _ _ _ => le_rfl)

/-- Reuse the same transformer for the lower levels needed to seed level n. -/
theorem C_tracks (n i : ℕ) (hi : i ≤ n) : Tracks (it (C n) i kfop) (Λ i) := by
  induction i with
  | zero => rw [Nat.cast_zero,iter_zero]; exact (Gain2ClosedTypes.inv 0).2
  | succ i ih =>
    rw [Nat.cast_succ,iter_succ]
    exact C_promotes n (i+1) hi (it_exp (C_good n).1 kfop_good.1 i) (Λ_fine i)
      (ih (by omega))

/-- The single depth-one block already contains every finite copy-chain. -/
theorem C_le_UK (K n : ℕ) (x : O) : C (n+1) kfop x ≤ UK K 0 kfop x := by
  have eq : C (n+1) = chain 0 (X 0) 0 n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [C, chain_succ,ih]
  have one : 1 ≤ δ x := Order.one_le_iff_pos.2 (by
    rw [δ_eq]; exact (opow_pos _ omega0_pos).trans_le le_self_add)
  rw [eq]
  calc chain 0 (X 0) 0 n kfop x ≤ deepStem 1 (X 0) 0 kfop x := by
          have e := deepStem_succ 0 (X 0) 0 kfop x
          rw [zero_add] at e
          rw [e]; exact Ordinal.le_iSup _ n
    _ ≤ deepStem (δ x) (X 0) 0 kfop x := stem_mono good_X0.1 _ kfop_good.1 _ _ one
    _ ≤ Y1 kfop x := by rw [Y1,Gain2PtOmegaDeep.pdeep_zero,Y0_eq]; exact le_max_left _ _
    _ ≤ UK K 0 kfop x := by
      rw [UK,Gain2PtOmegaDeep.pdeep_zero]
      have y := Gain2CalibPsi.Y1_good_lifts.1
      exact (y.1 _ (y.exp kfop_good.1) x).le.trans ((H_lifts K).2 _ y _ kfop_good.1 x)

theorem UK_all_closed (K n : ℕ) (s : O) : ClosedOver (Λ n) (Hier (UK K 0 kfop) 1 s) := by
  have e := (UK_lifts K 0).1.exp kfop_good.1
  have u := C_good n
  have b : (n : O) < Hier (UK K 0 kfop) 1 s := by
    have eps := (Λ_fine 1).eps_of_mem (z := Hier (UK K 0 kfop) 1 s) (by
      rw [Gain2Level2Upper.Λ1_eq,mem_range_deriv TransfiniteClosedTypes.f0_normal]
      exact O4Gain2PinN.UK_fixed K s)
    exact (natCast_lt_omega0 n).trans (O3Gain2Bound.eps_big eps)
  have ei := it_exp u.1 kfop_good.1 (n:O)
  refine (C_tracks n n le_rfl).closed ei (Λ_fine n) e b fun x hx => ?_
  have d := it_le_cp u.1 kfop_good.1 hx
  rw [LogicUnity.Lanes.AstraA3.iter_succ] at d
  exact (u.2 _ ei x).trans (d.trans (C_le_UK K n x))

/-- The enumerator of the common fixed points of *all* finite reach levels. -/
noncomputable def common : Op := derivFamily Λ

theorem common_mem (w : O) : w ∈ Set.range common ↔ ∀ n, Λ n w = w :=
  mem_range_derivFamily Λ_normal

theorem common_fine : Fine common := by
  refine ⟨isNormal_derivFamily _,fun i => ?_⟩
  exact (Λ_fine 0).eps_of_mem ⟨common i,(common_mem _).1 ⟨i,rfl⟩ 0⟩

theorem W_common {K : ℕ} (hk : 1 ≤ K) (s : O) : ClosedOver common (Hier (Z K kfop) 1 s) := by
  refine O4Gain2PinN.rebase common_fine.cal ((UK_lifts K 0).1.exp kfop_good.1) (ZE K) ?_
    (fun _ hx => UK_le_Z K hk hx) s
  exact fun t => (common_mem _).2 fun n => fixed_of_closed (Λ_fine n) (UK_all_closed K n t)

/-- Successive spine lengths permit a restart at the preceding stem itself. -/
theorem Z_step (K : ℕ) (x : O) : X 0 (Z K kfop) x ≤ Z (K+1) kfop x := by
  have a : X 0 (Z K kfop) x ≤ Z K (Z K kfop) x :=
    (le_max_left _ _).trans (dh_le_H (Nat.succ_pos K) Gain2PtOmegaWitness.rs_Delta
      monotone_const ((rsZ K).2.1 kfop kfop_good) x)
  have b : Z K (Z K kfop) x ≤ Gain2CalibNest.H (K+1) (Z K) (fun _ => 0) kfop x := by
    rw [Gain2CalibNest.H_succ]
    exact (DeepRequestsBound.twice_le _ (rsZ K).1 0 kfop_good.1 x).trans (le_max_left _ _)
  have d := Gain2CalibLift.pit_one_le 0 (Gain2CalibNest.H (K+1)) Delta (fun _ => 0) kfop x
  rw [zero_add,Gain2PtOmegaDeep.pdeep_zero] at d
  exact a.trans (b.trans (d.trans ((Gain2CalibLift.pdeep_le_of_le _ _ _ _ _ (ω^x)
      (Order.one_le_iff_pos.2 (opow_pos x omega0_pos))).trans (layer_le_H _ _ _ _ _))))

/-- Restart over any base tracked by the spine. -/
theorem Z_restart {f : Op} (hf : Fine f) {K : ℕ}
    (h : ∀ s, Hier (Z K kfop) 1 s ∈ Set.range f) (s : O) :
    ClosedOver f (Hier (Z (K+1) kfop) 1 s) :=
  O4Gain2PinN.rebase hf.cal (ZE K) (ZE _) h (fun x _ => Z_step K x) s

theorem iter_fine {f : Op} (hf : Fine f) (j : ℕ) : Fine (nextType^[j] f) := by
  induction j with
  | zero => exact hf
  | succ j ih => rw [Function.iterate_succ_apply']; exact (nextType_good _ ih).1

theorem W_iter {f : Op} (hf : Fine f) (base : ∀ s, ClosedOver f (Hier (Z 1 kfop) 1 s))
    (j : ℕ) (s : O) : ClosedOver (nextType^[j] f) (Hier (Z (j+1) kfop) 1 s) := by
  induction j generalizing s with
  | zero => exact base s
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact Z_restart (K := j+1) (nextType_good _ (iter_fine hf j)).1 (fun t =>
      (mem_range_nextType (iter_fine hf j).cal _).2 (ih t)) s

theorem W_Λ_iter (n j : ℕ) : ClosedOver (nextType^[j] (Λ n)) (W (j+1)) := by
  refine W_iter (Λ_fine n) (fun s => ?_) j 0
  exact O4Gain2PinN.rebase (Λ_fine n).cal ((UK_lifts 1 0).1.exp kfop_good.1) (ZE 1)
    (fun t => ⟨_,fixed_of_closed (Λ_fine n) (UK_all_closed 1 n t)⟩)
    (fun _ hx => UK_le_Z 1 le_rfl hx) s

theorem W_common_iter (j : ℕ) : ClosedOver (nextType^[j] common) (W (j+1)) :=
  W_iter common_fine (W_common le_rfl) j 0

theorem lt_of_closed {f : Op} (hf : Fine f) {w : O} (c : ClosedOver f w) : f 0 < w :=
  (hf.1.strictMono (Proofs.N61.epsilon_pos c.1)).trans_eq (fixed_of_closed hf c)

theorem iter_Λ_lt_N (n j : ℕ) : (nextType^[j] (Λ n)) 0 < N :=
  (lt_of_closed (iter_fine (Λ_fine n) j) (W_Λ_iter n j)).trans (W_lt_N _)

theorem iter_common_lt_N (j : ℕ) : (nextType^[j] common) 0 < N :=
  (lt_of_closed (iter_fine common_fine j) (W_common_iter j)).trans (W_lt_N _)

theorem Λ_lt_N (n : ℕ) : Λ n 0 < N := iter_Λ_lt_N n 0

theorem Λ_two_lt_N : Λ 2 0 < N := Λ_lt_N 2

theorem sup_Λ_lt_N : (⨆ n, Λ n 0) < N := by
  refine lt_of_le_of_lt (b := common 0) (Ordinal.iSup_le fun n => ?_) (iter_common_lt_N 0)
  exact ((Λ_normal n).monotone zero_le).trans_eq ((common_mem _).1 ⟨0,rfl⟩ n)

#print axioms Tracks.closed
#print axioms promotes_next
#print axioms fixed_of_closed
#print axioms C_good
#print axioms C_le_UK
#print axioms common_mem
#print axioms common_fine
#print axioms Z_restart
#print axioms iter_fine
#print axioms W_iter
#print axioms W_Λ_iter
#print axioms W_common_iter
#print axioms lt_of_closed
#print axioms iter_Λ_lt_N
#print axioms iter_common_lt_N
#print axioms Λ_lt_N
#print axioms Λ_two_lt_N
#print axioms sup_Λ_lt_N
#print axioms UK_all_closed
#print axioms W_common
#print axioms Z_step
#print axioms tracks_it
#print axioms diagonal_mem
#print axioms promotes_up
#print axioms C_promotes
#print axioms C_tracks
end LogicUnity.CrossRepo.O5Gain2Level2
