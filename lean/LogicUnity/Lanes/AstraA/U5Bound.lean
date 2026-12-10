import LogicUnity.Lanes.AstraA.Boundary

namespace LogicUnity.Lanes.AstraA
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw U5

/-- Compare actions at two inputs once the larger input is above a fixed floor. -/
private def Below (b : O) (g h : O → O) := ∀ ⦃x y⦄, x ≤ y → b ≤ y → g x ≤ h y

private theorem hier_below {b : O} {g h : O → O} (hb : Below b g h) (he : ∀ x, x < h x) :
    ∀ i, Below b (Hier g i) (Hier h i) := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => rwa [Hier_zero, Hier_zero]
  | add_one i ih =>
    intro x y hxy hby
    rw [Hier_add_one, Hier_add_one]
    apply Ordinal.iSup_le
    intro n
    have it : ∀ n : ℕ, (Hier g i)^[n] x ≤ (Hier h i)^[n] y ∧ b ≤ (Hier h i)^[n] y := by
      intro j
      induction j with
      | zero => exact ⟨hxy,hby⟩
      | succ j hj =>
        simp only [Function.iterate_succ_apply']
        exact ⟨ih hj.1 hj.2,hj.2.trans (lt_Hier he i _).le⟩
    exact (it n).1.trans (Ordinal.le_iSup (fun n : ℕ => (Hier h i)^[n] y) n)
  | limit l hl ih =>
    intro x y hxy hby
    rw [Hier_limit _ hl,Hier_limit _ hl]
    exact Ordinal.iSup_le fun j => (ih j.1 j.2 hxy hby).trans
      (Ordinal.le_iSup (fun j : Set.Iio l => Hier h j.1 y) j)

private theorem mh_below {b : O} {g h : O → O} (hb : Below b g h) (he : ∀ x, x < h x) :
    ∀ i, Below b (MH g i) (MH h i) := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => rwa [MH_zero, MH_zero]
  | add_one i ih =>
    intro x y hxy hby
    rw [MH_add_one,MH_add_one]
    exact (hier_below ih (lt_MH he i) (ω ^ x) hxy hby).trans
      (Hier_idx_mono (lt_MH he i) y (opow_le_opow_right omega0_pos hxy))
  | limit l hl ih =>
    intro x y hxy hby
    rw [MH_limit _ hl,MH_limit _ hl]
    exact Ordinal.iSup_le fun j => (ih j.1 j.2 hxy hby).trans
      (Ordinal.le_iSup (fun j : Set.Iio l => MH h j.1 y) j)

/-- Comparing the bases at ordered inputs compares the entire marker hierarchies. -/
theorem MH_compare {g h : O → O} (hg : ∀ ⦃x y⦄, x ≤ y → g x ≤ h y)
    (he : ∀ x, x < h x) {i j x y : O} (hi : i ≤ j) (hx : x ≤ y) :
    MH g i x ≤ MH h j y :=
  (mh_below (b := 0) (fun _ _ hxy _ => hg hxy) he i hx zero_le).trans (MH_idx_mono he y hi)

private theorem limit_eps : ω ^ siblingOrdinal = siblingOrdinal := sibling_least.1 0

private theorem pow_lt {x : O} (h : x < siblingOrdinal) : ω ^ x < siblingOrdinal :=
  ((opow_lt_opow_iff_right one_lt_omega0).2 h).trans_eq limit_eps

private theorem sum_lt {x y : O} (hx : x < siblingOrdinal) (hy : y < siblingOrdinal) :
    x+y < siblingOrdinal := by
  have h : IsPrincipal (· + ·) siblingOrdinal := by
    rw [← limit_eps]; exact isPrincipal_add_omega0_opow _
  exact h hx hy

private theorem action_lt {x : O} (hx : x < siblingOrdinal) (n : ℕ) : action n x < siblingOrdinal := by
  have ub := ((calibrates n).nextFixed x).2 ⟨hx,sibling_least.1 n⟩
  rw [Hier_one] at ub
  have le := Ordinal.le_iSup (fun j : ℕ => (action n)^[j] x) 2
  exact ((calibrates n).expansive (action n x)).trans_le (le.trans ub)

private def Bounded (h : O → O) := ∃ (n : ℕ) (b : O), b < siblingOrdinal ∧ Below b h (action n)

private theorem apply_lt {h : O → O} (hb : Bounded h) {x : O} (hx : x < siblingOrdinal) :
    h x < siblingOrdinal := by
  obtain ⟨n,b,bl,H⟩ := hb
  exact (H (le_max_left x b) (le_max_right x b)).trans_lt (action_lt (max_lt hx bl) n)

private theorem extend_bound {g : O → O} (hg : Bounded g) {k : O} (hk : k < siblingOrdinal) :
    Bounded (Hier g (ω^k)) ∧ Bounded (MH g (ω^k)) ∧
      Bounded (fun s => MH g (ω ^ (k + ω^s)) s) := by
  obtain ⟨n,b,hb,H⟩ := hg
  have one : (1 : O) < siblingOrdinal :=
    by simpa using (natCast_lt_gamma 1 (o := (1 : O))).trans gamma_one_lt_sibling
  let floor := max b (k+1)
  have bf : floor < siblingOrdinal := max_lt hb (sum_lt hk one)
  have ky {y : O} (hy : floor ≤ y) : k < y :=
    (lt_add_one k).trans_le ((le_max_right b (k+1)).trans hy)
  have cut {y : O} (hy : floor ≤ y) : b ≤ y := (le_max_left b _).trans hy
  refine ⟨⟨n+1,floor,bf,?_⟩, ⟨n+1,floor,bf,?_⟩, ⟨n+1,floor,bf,?_⟩⟩
  · intro x y hxy hby
    have hc := hier_below H (calibrates n).expansive (ω^k) hxy (cut hby)
    apply hc.trans
    have d := Hier_idx_mono (calibrates n).expansive y (opow_le_opow_right omega0_pos (ky hby).le)
    apply d.trans
    have u := MH_idx_mono (calibrates n).expansive y
      (Order.one_le_iff_pos.2 (opow_pos (ω^y) omega0_pos))
    rwa [MH_one] at u
  · intro x y hxy hby
    exact (mh_below H (calibrates n).expansive _ hxy (cut hby)).trans
      (MH_idx_mono (calibrates n).expansive y (opow_le_opow_right omega0_pos
        ((ky hby).le.trans (right_le_opow y one_lt_omega0))))
  · intro x y hxy hby
    have hpow : k < ω ^ y := (ky hby).trans_le (right_le_opow y one_lt_omega0)
    have hsum : k + ω ^ x ≤ ω ^ y := by
      have H' := (add_le_add_right (opow_le_opow_right omega0_pos hxy) k)
      exact H'.trans_eq
        (add_of_omega0_opow_le hpow le_rfl)
    exact (mh_below H (calibrates n).expansive _ hxy (cut hby)).trans
      (MH_idx_mono (calibrates n).expansive y (opow_le_opow_right omega0_pos hsum))

theorem u5_bound (x : U5) : t5 x < siblingOrdinal ∧ Bounded (op5 x) := by
  induction x with
  | nil =>
    have pos : (0 : O) < siblingOrdinal := (gamma_pos (o := 1)).trans gamma_one_lt_sibling
    exact ⟨pos,0,0,pos,fun _ _ h _ => add_le_add h (opow_le_opow_right omega0_pos h)⟩
  | child i k hi hk => exact ⟨sum_lt hi.1 (pow_lt hk.1),(extend_bound hi.2 hk.1).1⟩
  | unit i l hi hl => exact ⟨apply_lt hl.2 hi.1,hi.2⟩
  | tr i k hi hk => exact ⟨hi.1,(extend_bound hi.2 hk.1).2.1⟩
  | trc i k hi hk => exact ⟨hi.1,(extend_bound hi.2 hk.1).2.2⟩

theorem u5_raw_lt {x : U5} (ht : Top5 x) {α : O} (h : HasRankRaw (pat5 x) α) :
    α < siblingOrdinal := ((raw_rank5 ht α).1 h) ▸ (u5_bound x).1

theorem u5_cofinal {α : O} (ha : α < siblingOrdinal) :
    ∃ x : U5, Top5 x ∧ ∃ β, HasRankRaw (pat5 x) β ∧ α < β := by
  by_contra! nh
  apply (not_le_of_gt ha)
  rw [sibling_formula]
  exact Ordinal.iSup_le fun n => nh _ (top_placed (wf_markers (n+1))) _ (raw_rank_rung n)

end LogicUnity.Lanes.AstraA

#print axioms LogicUnity.Lanes.AstraA.u5_raw_lt
#print axioms LogicUnity.Lanes.AstraA.u5_cofinal
