import LogicUnity.CrossRepo.RoadCrossRootMainBenchNmvIff
import Mathlib.Data.Set.Finite.List

/-!
# What the named map says, closed sets, and a map without least copies

* `spike`, `spike_not_least`, `spike_not_agree`: **a strictly increasing map of the ordinals for which a pattern occurs that has no least copy**; so the worlds do not agree.
* `info_iff`: for `mv b h` there is a pattern whose copies are not determined by its part without the map iff the map is not the identity.
* `ClS`, `exists_hullS`: **every finite set has a finite least closed superset**, where closed means: closed under the stops of `mrp`, 0 is there, and with S x also x. This replaces closure under application.
* `mul_not_lies`: for ξ ↦ ω·ξ the condition `Lies` fails: a pattern cannot say that S x is not x.
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb pw_limit sm_lt)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc plc_succ plc_zero cast_strict sm_app right_nl exists_sum)
open LogicUnity.CrossRepo.MainBench (Level computablePred_of)

set_option autoImplicit false

universe u

/-- Every list of numbers without gaps is the list of the ranks of a pattern. -/
theorem exists_dat (e : List ℕ) (H : ∀ t < e.length, e.getD t 0 = 0 ∨ ∃ s < e.length, e.getD t 0 = e.getD s 0 + 1) : ∃ D : Dat, Good D ∧ D.1 = e.length + 1 ∧ Rank D e := by
  obtain ⟨D, h1, h2⟩ := weak_orders.{0}.1 e
  have h1 : D.1.1 = e.length + 1 := h1
  have l : D.1.1 - 1 = e.length := by omega
  exact ⟨D.1, D.2, h1, l.symm, by rw [l]; exact fun s hs t ht => (h2 s hs t ht).symm, by rw [l]; exact H⟩

/-! ### A map without least copies -/

open Classical in
/-- x ↦ ω^x + 1, but ω^x for the two points ω^2 + ω and ω^3 + 1. -/
noncomputable def spike (x : Ordinal.{u}) : Ordinal.{u} := ω ^ x + if x = ω ^ (2 : Ordinal.{u}) + ω ^ (1 : Ordinal.{u}) ∨ x = ω ^ (3 : Ordinal.{u}) + ω ^ (0 : Ordinal.{u}) then 0 else 1

theorem spike_strict : StrictMono spike.{u} := by
  intro x y l
  have y0 : y ≠ 0 := (lt_of_le_of_lt zero_le l).ne'
  have a : (ω : Ordinal.{u}) ^ x < ω ^ y := (opow_lt_opow_iff_right one_lt_omega0).mpr l
  have b : (ω : Ordinal.{u}) ^ x + 1 < ω ^ y := by rw [← Order.succ_eq_add_one]; exact (pw_limit y0).succ_lt a
  refine lt_of_lt_of_le (lt_of_le_of_lt ?_ b) le_self_add
  exact (add_le_add_iff_left _).mpr (by split_ifs <;> simp)

theorem spike_pw {x w : Ordinal.{u}} (hw : w ≠ 0) (e : spike x = ω ^ w) : x = ω ^ (2 : Ordinal.{u}) + ω ^ (1 : Ordinal.{u}) ∨ x = ω ^ (3 : Ordinal.{u}) + ω ^ (0 : Ordinal.{u}) := by
  by_contra q
  rw [spike, if_neg q, ← Order.succ_eq_add_one] at e
  have := pw_limit hw
  rw [← e] at this
  exact Order.not_isSuccLimit_succ _ this

/-- The four values. -/
theorem four {V : ℕ → Ordinal.{u}} (hV : StrictMono V) : plc V [0, 1, 0, 2] 1 = ω ^ V 0 ∧ plc V [0, 1, 0, 2] 2 = ω ^ V 1 ∧ plc V [0, 1, 0, 2] 3 = ω ^ V 1 + ω ^ V 0 ∧
    plc V [0, 1, 0, 2] 4 = ω ^ V 2 := by
  have p {i j : ℕ} (l : i < j) : (ω : Ordinal.{u}) ^ V i < ω ^ V j := (opow_lt_opow_iff_right one_lt_omega0).mpr (hV l)
  have a1 : plc V [0, 1, 0, 2] 1 = ω ^ V 0 := by simp [plc, sm]
  have a2 : plc V [0, 1, 0, 2] 2 = ω ^ V 1 := by
    rw [plc_succ V _ (by simp), a1]; exact pw_absorb (p (show 0 < 1 by omega)) le_rfl
  have a3 : plc V [0, 1, 0, 2] 3 = ω ^ V 1 + ω ^ V 0 := by rw [plc_succ V _ (by simp), a2]; rfl
  refine ⟨a1, a2, a3, ?_⟩
  rw [plc_succ V _ (by simp), a3]
  exact pw_absorb (isPrincipal_add_omega0_opow _ (p (show 1 < 2 by omega)) (p (show 0 < 2 by omega))) le_rfl

/-- **Least copies can fail**, also for one map on all ordinals. -/
theorem spike_not_least : ∃ (α : Ordinal.{u}), ¬ (fam spike.{u}).Least α := by
  obtain ⟨D, G, s, R⟩ := exists_dat [0, 1, 0, 2] (by
    intro t ht
    have ht : t < 4 := ht
    interval_cases t
    · exact Or.inl rfl
    · exact Or.inr ⟨0, by simp, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨1, by simp, rfl⟩)
  have s : D.1 = 5 := s
  have GP : GoodN (D, [(3, 4)]) := ⟨G, fun p hp => by obtain rfl := List.mem_singleton.mp hp; dsimp only; omega⟩
  let α : Ordinal.{u} := ω ^ (ω ^ (4 : Ordinal.{u}))
  refine ⟨α, fun H => ?_⟩
  -- the two copies
  have mk (a c : Ordinal.{u}) (l : a < c) (k : c < 4) (h : ω ^ c + ω ^ a = ω ^ (2 : Ordinal.{u}) + ω ^ (1 : Ordinal.{u}) ∨ ω ^ c + ω ^ a = ω ^ (3 : Ordinal.{u}) + ω ^ (0 : Ordinal.{u})) :
      ∃ x : Fin D.1 → Iio α, CopyN spike (D, [(3, 4)]) x ∧ (x ⟨1, by omega⟩ : Ordinal.{u}) = ω ^ a ∧ (x ⟨2, by omega⟩ : Ordinal.{u}) = ω ^ c := by
    have p4 : (ω : Ordinal.{u}) ^ c + ω ^ a < ω ^ (4 : Ordinal.{u}) :=
      isPrincipal_add_omega0_opow _ ((opow_lt_opow_iff_right one_lt_omega0).mpr k) ((opow_lt_opow_iff_right one_lt_omega0).mpr (l.trans k))
    have lc : c < ω ^ c + ω ^ a := (le_pw c).trans_lt (lt_add_of_pos_right _ (pw_pos a))
    obtain ⟨V, hV, E⟩ := exists_strict 3 (fun i => if i = 0 then a else if i = 1 then c else ω ^ c + ω ^ a) (by
      intro i hi j hj q
      interval_cases i <;> interval_cases j <;> try omega
      · simpa using l
      · simpa using l.trans lc
      · simpa using lc)
    have e0 : V 0 = a := by simpa using E 0 (by omega)
    have e1 : V 1 = c := by simpa using E 1 (by omega)
    have e2 : V 2 = ω ^ c + ω ^ a := by simpa using E 2 (by omega)
    obtain ⟨v1, v2, v3, v4⟩ := four hV
    have sm (i : ℕ) : plc V [0, 1, 0, 2] i < α := by
      refine sm_lt (right_nl hV) fun t ht => ?_
      have : t < 3 := by have := List.mem_of_mem_take ht; simp at this; omega
      refine lt_of_le_of_lt (hV.monotone (show t ≤ 2 by omega)) ?_
      rw [e2]; exact p4
    refine ⟨fun i => ⟨_, sm i.val⟩, (copyN_iff GP R _).mpr ⟨V, hV, fun p hp => ?_, fun _ => rfl⟩, by change plc V _ 1 = _; rw [v1, e0], by change plc V _ 2 = _; rw [v2, e1]⟩
    obtain rfl := List.mem_singleton.mp hp
    dsimp only
    rw [v3, v4, e0, e1, e2, spike, if_pos h, add_zero]
  obtain ⟨x, hx, x1, x2⟩ := mk 1 2 one_lt_two (by exact_mod_cast (show 2 < 4 by omega)) (Or.inl rfl)
  obtain ⟨y, hy, y1, y2⟩ := mk 0 3 (by exact_mod_cast (show 0 < 3 by omega)) (by exact_mod_cast (show 3 < 4 by omega)) (Or.inr rfl)
  obtain ⟨(c : Fin D.1 → Iio α), hc⟩ := H ⟨_, GP⟩ ⟨x, hx⟩
  obtain ⟨V, hV, eq, E⟩ := (copyN_iff GP R c).mp hc.1
  obtain ⟨v1, v2, v3, v4⟩ := four hV
  have l1 : V 0 ≤ 0 := by
    have : (c ⟨1, by omega⟩ : Ordinal.{u}) ≤ y ⟨1, by omega⟩ := hc.2 y hy _
    rw [E, y1, v1] at this; exact (opow_le_opow_iff_right one_lt_omega0).mp this
  have l2 : V 1 ≤ 2 := by
    have : (c ⟨2, by omega⟩ : Ordinal.{u}) ≤ x ⟨2, by omega⟩ := hc.2 x hx _
    rw [E, x2, v2] at this; exact (opow_le_opow_iff_right one_lt_omega0).mp this
  have e := eq (3, 4) (List.mem_singleton.mpr rfl)
  dsimp only at e
  rw [v3, v4] at e
  have z0 : V 0 = 0 := le_antisymm l1 zero_le
  have ne : V 2 ≠ 0 := (lt_of_le_of_lt zero_le (hV (show 0 < 2 by omega))).ne'
  have up : (ω : Ordinal.{u}) ^ V 1 + ω ^ V 0 < ω ^ (2 : Ordinal.{u}) + ω ^ (1 : Ordinal.{u}) := by
    rw [z0]
    refine lt_of_le_of_lt (add_le_add_left (opow_le_opow_right omega0_pos l2) _) ((add_lt_add_iff_left _).mpr ?_)
    exact (opow_lt_opow_iff_right one_lt_omega0).mpr one_pos
  have big : (ω : Ordinal.{u}) ^ (2 : Ordinal.{u}) + ω ^ (1 : Ordinal.{u}) < ω ^ (3 : Ordinal.{u}) + ω ^ (0 : Ordinal.{u}) := by
    refine lt_of_lt_of_le (isPrincipal_add_omega0_opow (3 : Ordinal.{u}) ?_ ?_) le_self_add <;> refine (opow_lt_opow_iff_right one_lt_omega0).mpr ?_
    · exact_mod_cast (show 2 < 3 by omega)
    · exact_mod_cast (show 1 < 3 by omega)
  rcases spike_pw ne e with q | q
  · exact absurd q up.ne
  · exact absurd q (up.trans big).ne

/-- **So the worlds of this map do not agree.** -/
theorem spike_not_agree : ¬ ∀ α β, (fam spike.{u}).Agree α β := fun H => by
  obtain ⟨α, h⟩ := spike_not_least.{u}
  exact h ((fam_agree_iff _).mp H α)

/-! ### What the map says -/

theorem mv_id {b : List ℕ} {h : ℕ → ℕ} (hb : sm (Nat.cast : ℕ → Ordinal.{u}) b = 0) (hi : ∀ n, h n = n) : mv.{u} b h = id := by
  obtain rfl : h = id := funext hi
  have : bar.{u} id = id := funext fun e => by
    rcases lt_or_ge e ω with h | h
    · obtain ⟨n, rfl⟩ := lt_omega0.mp h; rw [bar_nat]; rfl
    · exact bar_big id h
  funext x
  rw [mv, this, lift_id, hb, zero_add]; rfl

/-- **The named map carries information iff it is not the identity**: then some pattern has copies that are not determined by the structure without the map. -/
theorem info_iff {b : List ℕ} {h : ℕ → ℕ} (hh : StrictMono h) : (∃ (P : (nmv.{u} b h).Pat) (α : Ordinal.{u}) (c c' : Fin ((nmv b h).size P) → Iio α), (nmv b h).Copy P α c ∧
    (Copy P.1.1 c' ∧ ∀ i, i.val = 0 → (c' i : Ordinal.{u}) = 0) ∧ ¬ (nmv b h).Copy P α c') ↔ mv.{u} b h ≠ id := by
  constructor
  · rintro ⟨P, α, c, c', hc, h1, h2⟩ e
    refine h2 ⟨h1, fun i j r => ?_⟩
    have := hc.2 i j r
    rw [e] at this ⊢
    obtain rfl := hc.1.1.1.injective (Subtype.ext this)
    rfl
  · intro ne
    by_cases hb : sm (Nat.cast : ℕ → Ordinal.{u}) b = 0
    · -- h moves a number, so all large numbers
      have fx : ¬ ∀ n, h n = n := fun q => ne (mv_id hb q)
      push Not at fx
      obtain ⟨n₀, h0⟩ := fx
      have big (n : ℕ) (hn : n₀ ≤ n) : n < h n := by
        induction n, hn using Nat.le_induction with
        | base => exact lt_of_le_of_ne (hh.id_le n₀) (Ne.symm h0)
        | succ n _ ih => have : h n < h (n+1) := hh (Nat.lt_succ_self n); omega
      let n := max n₀ (top b)
      obtain ⟨D, G, s, R⟩ := exists_chain (n+2)
      have GP : GoodN (D, [(n+1, n+2)]) := ⟨G, fun p hp => by obtain rfl := List.mem_singleton.mp hp; dsimp only; omega⟩
      obtain ⟨⟨c, hc⟩, -⟩ := chain_least hh (α := ω ^ (ω : Ordinal.{u})) (P := ⟨_, GP⟩) le_rfl (le_max_right n₀ (top b)) (big n (le_max_left _ _)) R s rfl
      let W (i : ℕ) : ℕ := if i ≤ n then i else h n + (i - n)
      have hW : StrictMono fun i => (W i : Ordinal.{u}) := by
        intro i j l
        have a := big n (le_max_left _ _)
        refine Nat.cast_lt.mpr ?_
        simp only [W]
        split_ifs <;> omega
      let c' (i : Fin D.1) : Iio (ω ^ (ω : Ordinal.{u})) := ⟨plc (fun i => (W i : Ordinal.{u})) (List.range (n+2)) i.val, sm_lt (right_nl hW) fun a _ => natCast_lt_omega0 _⟩
      refine ⟨⟨_, GP⟩, _, c, c', hc, (copyz_iff G R c').mpr ⟨_, hW, fun _ => rfl⟩, fun q => ?_⟩
      have := q.2 ⟨n+1, by change _ < D.1; omega⟩ ⟨n+2, by change _ < D.1; omega⟩ (List.mem_singleton.mpr rfl)
      change mv b h (plc (fun i => (W i : Ordinal.{u})) (List.range (n+2)) (n+1)) = plc (fun i => (W i : Ordinal.{u})) (List.range (n+2)) (n+2) at this
      rw [chain_val hW (by omega), chain_val hW (by omega), show W n = n by simp [W], show W (n+1) = h n + 1 by simp [W], mv_pw hh (le_max_right _ _)] at this
      have := (opow_right_inj one_lt_omega0).mp this
      have : h n = h n + 1 := Nat.cast_injective this
      omega
    · -- 0 is moved
      set β := sm (Nat.cast : ℕ → Ordinal.{u}) b with eb
      have m0 : mv.{u} b h 0 = β := by rw [mv, lift_zero (bar_strict hh), add_zero]
      let α := Order.succ β
      obtain ⟨P, c, hc, sub, full⟩ := fam_full (mv.{u} b h) (α := α) (Set.toFinite {(⟨0, Set.mem_Iio.mpr (Order.lt_succ_of_le zero_le)⟩ : Iio α), ⟨β, Set.mem_Iio.mpr (Order.lt_succ β)⟩})
      obtain ⟨i, hi⟩ := sub (Or.inl rfl)
      obtain ⟨j, hj⟩ := sub (Or.inr rfl)
      have r := full i j (by rw [hi, hj]; exact m0)
      obtain ⟨V, hV, -, E⟩ := (copyN_iff P.2 (rankOf_spec P.2.1) c).mp hc
      let W (a : ℕ) : Ordinal.{u} := Order.succ β + V a
      have hW : StrictMono W := fun _ _ l => (add_lt_add_iff_left _).mpr (hV l)
      let γ := max α (Order.succ (plc W (rankOf P.1.1) P.1.1.1))
      have lt (i : Fin P.1.1.1) : plc W (rankOf P.1.1) i.val < γ := (Order.lt_succ_of_le (LogicUnity.CrossRepo.MainMeasBoth.plc_mono W _ i.2.le)).trans_le (le_max_right _ _)
      let c1 (i : Fin P.1.1.1) : Iio γ := ⟨c i, lt_of_lt_of_le (show ((c i : Iio α) : Ordinal.{u}) < α from iio_lt (α := α) (c i)) (le_max_left _ _)⟩
      refine ⟨P, γ, c1, fun i => ⟨_, lt i⟩, copyN_up _ (x := c) P.2.1 (fun _ => rfl) hc, (copyz_iff P.2.1 (rankOf_spec P.2.1) _).mpr ⟨W, hW, fun _ => rfl⟩, fun q => ?_⟩
      have q2 := q.2 i j r
      have i0 : i.val = 0 := by
        by_contra k
        have := hc.1.1.1 (show (⟨0, Nat.zero_lt_of_lt i.2⟩ : Fin P.1.1.1) < i from Nat.pos_of_ne_zero k)
        rw [hi] at this; exact not_lt_zero (show ((c ⟨0, Nat.zero_lt_of_lt i.2⟩ : Iio α) : Ordinal.{u}) < 0 from this)
      have q3 : plc W (rankOf P.1.1) i.val = 0 := by rw [i0]; exact plc_zero _ _
      dsimp only at q2
      rw [q3, m0] at q2
      have ej := E j
      rw [hj] at ej
      have ej : β = plc V (rankOf P.1.1) j.val := ej
      cases l : (rankOf P.1.1).take j.val with
      | nil => rw [plc, l] at ej; exact hb ej
      | cons a L =>
        rw [plc, l, sm] at q2
        have : β < ω ^ W a := (Order.lt_succ β).trans_le ((le_self_add : Order.succ β ≤ W a).trans (le_pw _))
        exact absurd q2 (this.trans_le le_self_add).ne

/-! ### Closed sets -/

section
variable {α : Ordinal.{u}}

/-- **Closed sets**: closed under stops, 0 is there, and with S x also x. -/
def ClS (S : Ordinal.{u} → Ordinal.{u}) (A : Set (Iio α)) : Prop := Cl A ∧ (∀ x : Iio α, (x : Ordinal.{u}) = 0 → x ∈ A) ∧ ∀ x y : Iio α, S x = y → y ∈ A → x ∈ A

theorem clS_inter (S : Ordinal.{u} → Ordinal.{u}) {F : Set (Set (Iio α))} (H : ∀ A ∈ F, ClS S A) : ClS S (⋂₀ F) :=
  ⟨cl_inter fun A hA => (H A hA).1, fun x hx A hA => (H A hA).2.1 x hx, fun x y e hy A hA => (H A hA).2.2 x y e (hy A hA)⟩

theorem dn_lt {c d : Ordinal.{u}} {M : List Ordinal.{u}} (h : Dn (c :: M)) (l : c < d) : sm id (c :: M) < ω ^ d :=
  sm_lt id_right.{u} fun a ha => by
    rcases List.mem_cons.mp ha with rfl | ha
    exacts [l, ((List.pairwise_cons.mp h).1 a ha).trans_lt l]

theorem sm_log {c : Ordinal.{u}} {M : List Ordinal.{u}} (h : Dn (c :: M)) : log ω (sm id (c :: M)) = c := by
  have le : ω ^ c ≤ sm id (c :: M) := le_self_add
  exact (log_eq_iff one_lt_omega0 ((pw_pos c).trans_le le).ne' c).mpr ⟨le, dn_lt h (Order.lt_succ c)⟩

/-- The stop between two sums is a partial sum of the larger one. -/
theorem stp_prefix : ∀ {L M : List Ordinal.{u}}, Dn L → Dn M → sm id L < sm id M → ∃ k, stp (sm id L) (sm id M) = sm id (M.take k)
  | _, [], _, _, l => absurd l (not_lt.mpr zero_le)
  | [], c :: M, _, hM, _ => ⟨1, by
      change 0 + ω ^ log ω (sm id (c :: M) - 0) = _
      rw [Ordinal.sub_zero, sm_log hM]; simp [sm]⟩
  | a :: L, c :: M, hL, hM, l => by
    rcases lt_trichotomy a c with q | rfl | q
    · have x := dn_lt hL q
      have e : sm id (a :: L) + sm id (c :: M) = sm id (c :: M) := pw_absorb x le_self_add
      refine ⟨1, ?_⟩
      rw [stp, Ordinal.sub_eq_of_add_eq e, sm_log hM, pw_absorb x le_rfl]; simp [sm]
    · have l' : sm id L < sm id M := (add_lt_add_iff_left _).mp l
      obtain ⟨k, hk⟩ := stp_prefix (List.pairwise_cons.mp hL).2 (List.pairwise_cons.mp hM).2 l'
      refine ⟨k+1, ?_⟩
      have d : sm id (a :: M) - sm id (a :: L) = sm id M - sm id L := by
        change (ω ^ a + sm id M) - (ω ^ a + sm id L) = _
        rw [← Ordinal.sub_sub, Ordinal.add_sub_cancel]
      rw [stp, d, List.take_succ_cons]
      change ω ^ a + sm id L + _ = ω ^ a + sm id (M.take k)
      rw [← hk, stp, add_assoc]
    · exact absurd l (not_lt.mpr ((dn_lt hM q).le.trans le_self_add))

/-- The exponents that can occur before e. -/
theorem back_finite {H : Ordinal.{u} → Ordinal.{u}} (hH : StrictMono H) (e : Ordinal.{u}) : ∃ E : Set Ordinal.{u}, E.Finite ∧ e ∈ E ∧ ∀ a, H a ∈ E → a ∈ E := by
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    by_cases q : ∃ a, a < e ∧ H a = e
    · obtain ⟨a, l, rfl⟩ := q
      obtain ⟨E, h1, h2, h3⟩ := ih a l
      refine ⟨insert (H a) E, h1.insert _, Set.mem_insert _ _, fun a' h => ?_⟩
      rcases h with h | h
      · rw [hH.injective h]; exact Or.inr h2
      · exact Or.inr (h3 a' h)
    · refine ⟨{e}, Set.finite_singleton e, rfl, fun a h => ?_⟩
      have h : H a = e := h
      rcases (hH.le_apply (x := a)).eq_or_lt with k | k
      · exact k.trans h
      · exact absurd ⟨a, k.trans_eq h, h⟩ q

theorem back_finite' {H : Ordinal.{u} → Ordinal.{u}} (hH : StrictMono H) {F : Set Ordinal.{u}} (hF : F.Finite) : ∃ E : Set Ordinal.{u}, E.Finite ∧ F ⊆ E ∧ ∀ a, H a ∈ E → a ∈ E := by
  choose E h1 h2 h3 using back_finite hH
  exact ⟨⋃ e ∈ F, E e, hF.biUnion fun e _ => h1 e, fun e he => Set.mem_biUnion he (h2 e), fun a ha => by
    obtain ⟨e, he, h⟩ := Set.mem_iUnion₂.mp ha
    exact Set.mem_biUnion he (h3 e a h)⟩

/-- **Every finite set has a finite least closed superset.** -/
theorem exists_hullS (b : List ℕ) {h : ℕ → ℕ} (hh : StrictMono h) {F : Set (Iio α)} (hF : F.Finite) :
    ∃ A : Set (Iio α), A.Finite ∧ ClS (mv b h) A ∧ F ⊆ A ∧ ∀ B, ClS (mv b h) B → F ⊆ B → A ⊆ B := by
  classical
  -- a finite closed set
  have norm (x : Ordinal.{u}) : ∃ L, Dn L ∧ sm id L = x := by
    obtain ⟨L, rfl⟩ := exists_sum x
    have := nm_spec (lt := ol) id_right.{u} (l := L) fun _ _ => trivial
    exact ⟨_, dn_iff.mp this.2, this.1⟩
  choose nf n1 n2 using norm
  obtain ⟨E, fE, sE, cE⟩ := back_finite' (bar_strict.{u} hh) (F := ⋃ x ∈ F, {a | a ∈ nf x}) (hF.biUnion fun x _ => List.finite_toSet _)
  obtain ⟨N, hN⟩ := (hF.image fun x : Iio α => (nf x).length).bddAbove
  let Z : Set (Iio α) := {x | ∃ L, Dn L ∧ L.length ≤ N ∧ (∀ a ∈ L, a ∈ E) ∧ sm id L = (x : Ordinal.{u})}
  have fZ : Z.Finite := by
    have := fE.to_subtype
    have f := (List.finite_length_lt E (N+1)).image fun L => sm id (L.map Subtype.val)
    refine Set.Finite.of_finite_image (f := Subtype.val) (f.subset ?_) Subtype.val_injective.injOn
    rintro _ ⟨x, ⟨L, -, l, m, e⟩, rfl⟩
    refine ⟨L.attach.map fun a => ⟨a.1, m a.1 a.2⟩, by simpa using Nat.lt_succ_of_le l, ?_⟩
    dsimp only
    rw [List.map_map, ← e]; congr 1
    exact List.attach_map_subtype_val L
  have cZ : ClS (mv b h) Z := by
    refine ⟨cl_iff.mpr ?_, fun x hx => ⟨[], List.Pairwise.nil, Nat.zero_le _, fun a h => absurd h List.not_mem_nil, hx.symm⟩, ?_⟩
    · rintro x ⟨L, dL, -, -, eL⟩ y ⟨M, dM, lM, mM, eM⟩ l
      have l' : (x : Ordinal.{u}) < y := l
      rw [← eL, ← eM] at l'
      obtain ⟨k, hk⟩ := stp_prefix dL dM l'
      exact ⟨M.take k, dM.sublist (List.take_sublist _ _), (List.length_take_le' _ _).trans lM, fun a h => mM a (List.mem_of_mem_take h), by rw [← hk, eL, eM]⟩
    · rintro x y e ⟨M, dM, lM, mM, eM⟩
      have hx := n2 x
      set L := nf x
      have e' : sm id (nm ol (b.map (Nat.cast : ℕ → Ordinal.{u}))) + sm id (L.map (bar h)) = sm id M := by
        rw [(nm_spec (lt := ol) id_right.{u} fun _ _ => trivial).1, sm_map, sm_map, eM, ← e, mv, ← hx, lift_sm (bar_strict hh)]; rfl
      have dB := dn_iff.mp (nm_spec (lt := ol) id_right.{u} (l := b.map (Nat.cast : ℕ → Ordinal.{u})) fun _ _ => trivial).2
      have dL : Dn (L.map (bar h)) := by rw [Dn, List.pairwise_map]; exact (n1 x).imp fun q => (bar_strict hh).monotone q
      obtain ⟨m, -, e3, -⟩ := (sums_eq dL dB dM).mp e'
      refine ⟨L, n1 x, ?_, fun a ha => cE a (mM _ ?_), hx⟩
      · rw [e3, List.length_append, List.length_map] at lM; omega
      · rw [e3]; exact List.mem_append_right _ (List.mem_map_of_mem ha)
  have FZ : F ⊆ Z := fun x hx => ⟨nf x, n1 x, hN ⟨x, hx, rfl⟩, fun a ha => sE (Set.mem_biUnion hx ha), n2 x⟩
  exact ⟨⋂₀ {A | ClS (mv b h) A ∧ F ⊆ A}, fZ.subset fun x hx => hx Z ⟨cZ, FZ⟩, clS_inter _ fun A hA => hA.1, fun x hx A hA => hA.2 hx, fun B hB FB x hx => hx B ⟨hB, FB⟩⟩

/-- **A closed finite set is a copy**, with all facts of the map recorded. -/
theorem clS_copy (S : Ordinal.{u} → Ordinal.{u}) {A : Set (Iio α)} (hA : A.Finite) (cA : ClS S A) : ∃ (P : (fam S).Pat) (c : Fin ((fam S).size P) → Iio α), (fam S).Copy P α c ∧
    Set.range c = A ∧ ∀ i j, S (c i) = c j → gr P.1.2 i j :=
  (fam_exact S).mp ⟨hA, cA.1, fun x _ => ⟨⟨0, lt_of_le_of_lt zero_le (show (x : Ordinal.{u}) < α from x.2)⟩, cA.2.1 _ rfl, rfl⟩⟩

end

/-! ### What the patterns cannot say -/

/-- **`Lies` fails for ξ ↦ ω·ξ**: in the world 2 the pattern of the points 0, 1 has another copy, where the second point is fixed. -/
theorem mul_not_lies : ¬ (nmv.{u} [] Nat.succ).Lies := by
  intro H
  have mul (x : Ordinal.{u}) : mv.{u} [] Nat.succ x = ω * x := congrFun mv_mul x
  let x : Fin 2 → Iio (2 : Ordinal.{u}) := fun i => ⟨(i.val : ℕ), Set.mem_Iio.mpr (by exact_mod_cast i.2)⟩
  obtain ⟨P, (c : Fin P.1.1.1 → Iio (2 : Ordinal.{u})), (s : Fin 2 → Fin P.1.1.1), hc, e, K⟩ := H (2 : Ordinal.{u}) 2 x fun i j l => Subtype.coe_lt_coe.mp (Nat.cast_lt.mpr l)
  have hc : CopyN (mv [] Nat.succ) P.1 c := hc
  have two (z : Ordinal.{u}) (h : z < 2) : z = 0 ∨ z = 1 := by
    have t : (2 : Ordinal.{u}) < ω := by exact_mod_cast natCast_lt_omega0 2
    obtain ⟨n, rfl⟩ := lt_omega0.mp (h.trans t)
    have : n < 2 := by exact_mod_cast h
    interval_cases n <;> simp
  have s1 : (c (s 1) : Ordinal.{u}) = 1 := by
    have := congrArg (Subtype.val (p := fun z => z ∈ Iio (2 : Ordinal.{u}))) (congrFun e 1)
    refine (Eq.symm this).trans ?_
    simp [x]
  -- the map 0, 1 ↦ 0, ω^ω
  let w : Ordinal.{u} := ω ^ (ω : Ordinal.{u})
  have w0 : w ≠ 0 := (pw_pos _).ne'
  have fix : ω * w = w := by
    have : (ω : Ordinal.{u}) ^ (1 : Ordinal.{u}) * ω ^ (ω : Ordinal.{u}) = ω ^ (ω : Ordinal.{u}) := by rw [← opow_add, one_add_of_omega0_le le_rfl]
    rwa [opow_one] at this
  let γ := Order.succ w
  let g (z : Iio (2 : Ordinal.{u})) : Iio γ := if (z : Ordinal.{u}) = 0 then ⟨0, Set.mem_Iio.mpr (Order.lt_succ_of_le zero_le)⟩ else ⟨w, Set.mem_Iio.mpr (Order.lt_succ w)⟩
  have g0 (z : Iio (2 : Ordinal.{u})) (h : (z : Ordinal.{u}) = 0) : (g z : Ordinal.{u}) = 0 := by simp only [g, if_pos h]
  have g1 (z : Iio (2 : Ordinal.{u})) (h : (z : Ordinal.{u}) ≠ 0) : (g z : Ordinal.{u}) = w := by simp only [g, if_neg h]
  have sg : Scales g := by
    have pt {ε : Ordinal.{u}} (h : ω ^ ε < 2) : ε = 0 := by
      by_contra q
      have := opow_le_opow_right omega0_pos (Order.one_le_iff_ne_zero.mpr q)
      rw [opow_one] at this
      exact absurd (this.trans_lt h) (not_lt.mpr (by exact_mod_cast (natCast_lt_omega0 2).le))
    refine ⟨fun _ => ω, fun a ha b hb l => absurd l (by rw [pt ha, pt hb]; exact lt_irrefl _), fun z ε h => ?_⟩
    have e0 := pt (step_small h)
    subst e0
    have z0 : (z : Ordinal.{u}) = 0 := by
      rcases two z z.2 with q | q
      · exact q
      · rw [q, opow_zero, one_add_one_eq_two] at h; exact absurd h (lt_irrefl _)
    rw [g0 z z0, zero_add]
    exact g1 _ (by dsimp only; rw [z0, zero_add]; exact (pw_pos _).ne')
  have hc' : CopyN (mv [] Nat.succ) P.1 (g ∘ c) := by
    refine ⟨⟨scales_copy sg P.2.1 hc.1.1, fun i hi => g0 _ (hc.1.2 i hi)⟩, fun i j r => ?_⟩
    have := hc.2 i j r
    rw [mul] at this ⊢
    rcases two (c i) (c i).2 with q | q
    · rw [q, mul_zero] at this
      change ω * (g (c i) : Ordinal.{u}) = g (c j)
      rw [g0 _ q, g0 _ this.symm, mul_zero]
    · rw [q, mul_one] at this
      have l : (c j : Ordinal.{u}) < 2 := (c j).2
      rw [← this] at l
      exact absurd l (not_lt.mpr (by exact_mod_cast (natCast_lt_omega0 2).le))
  obtain ⟨Q, (d : Fin Q.1.1.1 → Iio γ), hd, rd, full⟩ := (fam_exact (mv.{u} [] Nat.succ) (A := Set.range (g ∘ c))).mp ⟨Set.finite_range _, copy_cl P.2.1 hc'.1.1, by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨⟨0, Nat.zero_lt_of_lt i.2⟩, rfl⟩, hc'.1.2 _ rfl⟩⟩
  choose u hu using fun i : Fin Q.1.1.1 => (rd.subset ⟨i, rfl⟩ : d i ∈ Set.range (g ∘ c))
  obtain rfl : (g ∘ c) ∘ u = d := funext hu
  have back : CopyN (mv [] Nat.succ) Q.1 (c ∘ u) := (K γ (g ∘ c) hc' Q u).mpr hd
  obtain ⟨k, hk⟩ := rd.symm.subset (⟨s 1, rfl⟩ : (g ∘ c) (s 1) ∈ Set.range (g ∘ c))
  have ek : (g (c (u k)) : Ordinal.{u}) = w := (congrArg Subtype.val hk).trans (g1 _ (by rw [s1]; exact one_ne_zero))
  have r := full k k (by
    change mv [] Nat.succ (g (c (u k)) : Ordinal.{u}) = g (c (u k))
    rw [ek, mul, fix])
  have := back.2 k k r
  rw [mul] at this
  change ω * (c (u k) : Ordinal.{u}) = c (u k) at this
  rcases two (c (u k)) (c (u k)).2 with q | q
  · rw [g0 _ q] at ek; exact w0 ek.symm
  · rw [q, mul_one] at this; exact absurd this (one_lt_omega0).ne'

end LogicUnity.CrossRepo.MainBenchMrp
