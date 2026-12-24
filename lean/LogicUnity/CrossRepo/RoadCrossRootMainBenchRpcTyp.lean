import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpExt

/-!
# What the embeddings can do with a tuple, and its type

Two tuples have one type (`TypeEq`) if they agree on order, on "is the point 0", on `Easier` and on `Tight`. They meet (`Meet`) if two embeddings into one world take them to one tuple. A tuple is determined
(`Determined`) if it meets every tuple of its type, in all worlds. Here the embeddings are the maps that take steps to steps and fix 0 (`Emb0`).

* `join_exp`: two finite lists of exponents in the same order are taken to one list by strictly increasing maps, which can be the identity below a given κ on which the lists agree.
* `det_of_steps`: a tuple from 0 with tight steps is determined.
* `cut_iff`: **a finite increasing tuple is closed iff each of its pieces, seen from its first point, is determined.** So the closed tuples from 0 are the largest class of determined tuples from 0 that is kept by such cuts (`cut_largest`).
-/

namespace LogicUnity.CrossRepo.MainBenchMrp
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos pw_absorb Right sm_lt)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc plc_succ cast_strict lnorm exists_sum right_nl sm_app)

set_option autoImplicit false
universe u

/-! ### Joining two lists of exponents -/

section Join
variable (θ κ : Ordinal.{u}) (m : ℕ) (ε : ℕ → Ordinal.{u})

open Classical in
/-- The number of i with κ ≤ ε i ≤ e. -/
noncomputable def cnt (e : Ordinal.{u}) : Finset ℕ := (Finset.range m).filter fun i => κ ≤ ε i ∧ ε i ≤ e

open Classical in
/-- The map of the exponents. -/
noncomputable def jn (e : Ordinal.{u}) : Ordinal.{u} := θ * ((cnt κ m ε e).card : Ordinal.{u}) + if ∃ i < m, κ ≤ ε i ∧ ε i = e then 0 else e

variable {θ κ m ε}

theorem jn_low {e : Ordinal.{u}} (h : e < κ) : jn θ κ m ε e = e := by
  have h1 : cnt κ m ε e = ∅ := by
    rw [cnt, Finset.filter_eq_empty_iff]
    rintro i - ⟨a, b⟩; exact absurd (a.trans b) (not_le.mpr h)
  have h2 : ¬ ∃ i < m, κ ≤ ε i ∧ ε i = e := by
    rintro ⟨i, -, a, rfl⟩; exact absurd a (not_le.mpr h)
  rw [jn, h1, if_neg h2]; simp

theorem jn_at {i : ℕ} (hi : i < m) (h : κ ≤ ε i) : jn θ κ m ε (ε i) = θ * ((cnt κ m ε (ε i)).card : Ordinal.{u}) := by
  rw [jn, if_pos ⟨i, hi, h, rfl⟩, add_zero]

theorem jn_strict (hθ : ∀ i < m, ε i < θ) : StrictMono (jn θ κ m ε) := by
  classical
  intro e e' l
  have sub : cnt κ m ε e ⊆ cnt κ m ε e' := fun i hi => by
    simp only [cnt, Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hi.2.1, hi.2.2.trans l.le⟩
  have low : (if ∃ i < m, κ ≤ ε i ∧ ε i = e then 0 else e) ≤ e := by split_ifs <;> simp
  rcases eq_or_ne (cnt κ m ε e) (cnt κ m ε e') with q | q
  · have h2 : ¬ ∃ i < m, κ ≤ ε i ∧ ε i = e' := by
      rintro ⟨i, hi, a, rfl⟩
      have : i ∈ cnt κ m ε (ε i) := by simp only [cnt, Finset.mem_filter, Finset.mem_range]; exact ⟨hi, a, le_rfl⟩
      rw [← q] at this
      simp only [cnt, Finset.mem_filter] at this
      exact absurd this.2.2 (not_le.mpr l)
    rw [jn, jn, ← q, if_neg h2]
    exact (add_lt_add_iff_left _).mpr (low.trans_lt l)
  · obtain ⟨i, h1, h2⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨sub, q⟩)
    simp only [cnt, Finset.mem_filter, Finset.mem_range, not_and, not_le] at h1 h2
    have lt : e < θ := (h2 h1.1 h1.2.1).trans (hθ i h1.1)
    have c := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub, q⟩)
    calc jn θ κ m ε e < θ * ((cnt κ m ε e).card : Ordinal.{u}) + θ := (add_lt_add_iff_left _).mpr (low.trans_lt lt)
      _ = θ * (((cnt κ m ε e).card + 1 : ℕ) : Ordinal.{u}) := by rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one]
      _ ≤ θ * ((cnt κ m ε e').card : Ordinal.{u}) := mul_le_mul_right (Nat.cast_le.mpr c) _
      _ ≤ _ := le_self_add

/-- **Joining two lists of exponents.** -/
theorem join_exp (κ : Ordinal.{u}) (m : ℕ) {ε η : ℕ → Ordinal.{u}} (le : ∀ i < m, ∀ j < m, (ε i ≤ ε j ↔ η i ≤ η j)) (hi : ∀ i < m, (κ ≤ ε i ↔ κ ≤ η i)) (lo : ∀ i < m, ε i < κ → η i = ε i) :
    ∃ h h' : Ordinal.{u} → Ordinal.{u}, StrictMono h ∧ StrictMono h' ∧ (∀ i < m, h (ε i) = h' (η i)) ∧ (∀ e < κ, h e = e) ∧ ∀ e < κ, h' e = e := by
  obtain ⟨B, hB⟩ := Ordinal.bddAbove_of_small (s := (Set.range fun i : Fin m => ε i) ∪ Set.range fun i : Fin m => η i)
  have l1 (i) (h : i < m) : ε i < Order.succ B := Order.lt_succ_of_le (hB (Or.inl ⟨⟨i, h⟩, rfl⟩))
  have l2 (i) (h : i < m) : η i < Order.succ B := Order.lt_succ_of_le (hB (Or.inr ⟨⟨i, h⟩, rfl⟩))
  refine ⟨jn (Order.succ B) κ m ε, jn (Order.succ B) κ m η, jn_strict l1, jn_strict l2, fun i h => ?_, fun e => jn_low, fun e => jn_low⟩
  rcases lt_or_ge (ε i) κ with k | k
  · rw [lo i h k, jn_low k, jn_low k]
  · rw [jn_at h k, jn_at h ((hi i h).mp k)]
    congr 3
    refine Finset.filter_congr fun j hj => ?_
    have hj := Finset.mem_range.mp hj
    exact and_congr (hi j hj) (le j hj i h)

end Join

/-! ### Types, meeting, embeddings -/

section
variable {α β γ : Ordinal.{u}} {n : ℕ}

/-- **Two tuples have one type.** -/
structure TypeEq (c : Fin n → Iio α) (d : Fin n → Iio β) : Prop where
  lt : ∀ i j, c i < c j ↔ d i < d j
  zero : ∀ i, (c i : Ordinal.{u}) = 0 ↔ (d i : Ordinal.{u}) = 0
  easier : ∀ i j k l, i ≤ j → k ≤ l → (Easier (c i) (c j) (c k) (c l) ↔ Easier (d i) (d j) (d k) (d l))
  tight : ∀ i j, Tight (c i) (c j) ↔ Tight (d i) (d j)

/-- **Two tuples meet**: embeddings into one world take them to one tuple. E says which maps are embeddings. -/
def Meet (E : ∀ α γ : Ordinal.{u}, (Iio α → Iio γ) → Prop) (c : Fin n → Iio α) (d : Fin n → Iio β) : Prop :=
  ∃ (γ : Ordinal.{u}) (g : Iio α → Iio γ) (g' : Iio β → Iio γ), E α γ g ∧ E β γ g' ∧ ∀ i, g (c i) = g' (d i)

/-- The embeddings without a named map: steps go to steps, 0 to 0. -/
def Emb0 (α γ : Ordinal.{u}) (g : Iio α → Iio γ) : Prop := Scales g ∧ ∀ x : Iio α, (x : Ordinal.{u}) = 0 → (g x : Ordinal.{u}) = 0

/-- **The tuple is determined**: it meets every tuple of its type. -/
def Determined (c : Fin n → Iio α) : Prop := ∀ (β : Ordinal.{u}) (d : Fin n → Iio β), TypeEq c d → Meet Emb0 c d

theorem lift_add {K : Ordinal.{u} → Ordinal.{u}} (hK : StrictMono K) (x y : Ordinal.{u}) : lift K (x + y) = lift K x + lift K y := by
  obtain ⟨L, -, rfl⟩ := exists_nf x
  obtain ⟨M, -, rfl⟩ := exists_nf y
  rw [← smA_app, lift_sm hK, lift_sm hK, lift_sm hK, smA_app]

theorem lift_emb0 {K : Ordinal.{u} → Ordinal.{u}} (hK : StrictMono K) (hg : ∀ x : Iio α, lift K x < β) : Emb0 α β fun x : Iio α => (⟨lift K x, hg x⟩ : Iio β) := by
  refine ⟨⟨K, fun _ _ _ _ l => hK l, fun x ε h => ?_⟩, fun x hx => ?_⟩
  · change lift K (x + ω ^ ε) = lift K x + _
    rw [lift_add hK, lift_pw hK]
  · change lift K x = 0
    rw [hx, lift_zero hK]

/-- A world for two maps. -/
theorem two_worlds (α β : Ordinal.{u}) (F G : Ordinal.{u} → Ordinal.{u}) : ∃ γ, (∀ x : Iio α, F x < γ) ∧ ∀ x : Iio β, G x < γ := by
  obtain ⟨B, hB⟩ := Ordinal.bddAbove_of_small (s := (Set.range fun x : Iio α => F x) ∪ Set.range fun x : Iio β => G x)
  exact ⟨Order.succ B, fun x => Order.lt_succ_of_le (hB (Or.inl ⟨x, rfl⟩)), fun x => Order.lt_succ_of_le (hB (Or.inr ⟨x, rfl⟩))⟩

/-- Tuples from 0 with tight steps, whose exponents go to the same exponents. -/
theorem lift_same {c : Fin n → Iio α} {d : Fin n → Iio β} {ε η : ℕ → Ordinal.{u}} (c0 : ∀ i : Fin n, i.val = 0 → (c i : Ordinal.{u}) = 0) (d0 : ∀ i : Fin n, i.val = 0 → (d i : Ordinal.{u}) = 0)
    (sc : Steps c ε) (sd : Steps d η) {h h' : Ordinal.{u} → Ordinal.{u}} (hh : StrictMono h) (hh' : StrictMono h') (e : ∀ i < n - 1, h (ε i) = h' (η i)) (i : Fin n) : lift h (c i) = lift h' (d i) := by
  obtain ⟨i, hi⟩ := i
  induction i with
  | zero => rw [c0 _ rfl, d0 _ rfl, lift_zero hh, lift_zero hh']
  | succ i ih => rw [sc i hi, sd i hi, lift_add hh, lift_add hh', ih (by omega), lift_pw hh, lift_pw hh', e i (by omega)]

/-- The steps of a tuple of the same type. -/
theorem type_steps {c : Fin n → Iio α} {d : Fin n → Iio β} {ε : ℕ → Ordinal.{u}} (sc : Steps c ε) (T : TypeEq c d) :
    ∃ η : ℕ → Ordinal.{u}, Steps d η ∧ ∀ i < n - 1, ∀ j < n - 1, (ε i ≤ ε j ↔ η i ≤ η j) := by
  have t : ∀ i, ∃ η : Ordinal.{u}, ∀ h : i + 1 < n, (d ⟨i+1, h⟩ : Ordinal.{u}) = d ⟨i, by omega⟩ + ω ^ η := fun i => by
    by_cases h : i + 1 < n
    · obtain ⟨η, e⟩ := tight_iff.mp ((T.tight ⟨i, by omega⟩ ⟨i+1, h⟩).mp (tight_iff.mpr ⟨_, sc i h⟩))
      exact ⟨η, fun _ => e⟩
    · exact ⟨0, fun k => absurd k h⟩
  choose η hη using t
  have sd : Steps d η := fun i h => hη i h
  refine ⟨η, sd, fun i hi j hj => ?_⟩
  have mc := sc.mono
  have md := sd.mono
  have le (i : ℕ) (h : i + 1 < n) : (⟨i, by omega⟩ : Fin n) ≤ ⟨i+1, h⟩ := Fin.mk_le_mk.mpr (Nat.le_succ i)
  have := T.easier ⟨i, by omega⟩ ⟨i+1, by omega⟩ ⟨j, by omega⟩ ⟨j+1, by omega⟩ (le i _) (le j _)
  rw [easier_iff (mc.monotone (le i _)) (mc.monotone (le j _)), easier_iff (md.monotone (le i _)) (md.monotone (le j _)), sc i, sc j, sd i, sd j] at this
  simpa only [Ordinal.add_sub_cancel, opow_le_opow_iff_right one_lt_omega0] using this

theorem cl_steps {c : Fin n → Iio α} (hc : StrictMono c) : Cl (Set.range c) ↔ ∃ ε, Steps c ε := by
  rw [cl_tuple hc]
  constructor
  · intro H
    have t : ∀ i, ∃ η : Ordinal.{u}, ∀ h : i + 1 < n, (c ⟨i+1, h⟩ : Ordinal.{u}) = c ⟨i, by omega⟩ + ω ^ η := fun i => by
      by_cases h : i + 1 < n
      · obtain ⟨η, e⟩ := tight_iff.mp (H i h); exact ⟨η, fun _ => e⟩
      · exact ⟨0, fun k => absurd k h⟩
    choose η hη using t
    exact ⟨η, fun i h => hη i h⟩
  · rintro ⟨ε, sc⟩ i h
    exact tight_iff.mpr ⟨ε i, sc i h⟩

/-- **A tuple from 0 with tight steps is determined.** -/
theorem det_of_steps {c : Fin n → Iio α} {ε : ℕ → Ordinal.{u}} (c0 : ∀ i : Fin n, i.val = 0 → (c i : Ordinal.{u}) = 0) (sc : Steps c ε) : Determined c := by
  intro β d T
  obtain ⟨η, sd, le⟩ := type_steps sc T
  obtain ⟨h, h', hh, hh', e, -⟩ := join_exp 0 (n-1) le (fun _ _ => by simp) (fun _ _ k => absurd k (not_lt.mpr zero_le))
  obtain ⟨γ, w, w'⟩ := two_worlds α β (lift h) (lift h')
  exact ⟨γ, _, _, lift_emb0 hh w, lift_emb0 hh' w', fun i => Subtype.ext (lift_same c0 (fun i hi => (T.zero i).mp (c0 i hi)) sc sd hh hh' e i)⟩

/-! ### Embeddings keep the number of terms -/

theorem emb_len {g : Iio α → Iio β} (hg : Emb0 α β g) (L : List Ordinal.{u}) (dL : Dn L) (l : sm id L < α) : ∃ M : List Ordinal.{u}, Dn M ∧ M.length = L.length ∧ (g ⟨sm id L, l⟩ : Ordinal.{u}) = sm id M := by
  obtain ⟨⟨h, h1, h2⟩, h0⟩ := hg
  have val : ∀ (L : List Ordinal.{u}) (l : sm id L < α), (g ⟨sm id L, l⟩ : Ordinal.{u}) = sm id (L.map h) := by
    intro L
    induction L using List.reverseRecOn with
    | nil => intro l; exact h0 _ rfl
    | append_singleton L a ih =>
      intro l
      have e : sm id (L ++ [a]) = sm id L + ω ^ a := by rw [smA_app]; simp [sm]
      have l' : sm id L + ω ^ a < α := e ▸ l
      have : (⟨sm id (L ++ [a]), l⟩ : Iio α) = ⟨sm id L + ω ^ a, l'⟩ := Subtype.ext e
      rw [this, List.map_append, smA_app, ← ih ((le_self_add).trans_lt l')]
      exact (h2 ⟨sm id L, (le_self_add).trans_lt l'⟩ a l').trans (by simp [sm])
  refine ⟨L.map h, ?_, List.length_map _, val L l⟩
  rw [Dn, List.pairwise_map]
  have small : ∀ a ∈ L, ω ^ a < α := fun a ha => by
    refine lt_of_le_of_lt ?_ l
    obtain ⟨u, t, e⟩ := List.append_of_mem ha
    rw [e, smA_app]
    exact le_trans (le_self_add (a := ω ^ a)) le_add_self
  refine dL.imp_of_mem fun {a b} ha hb q => ?_
  exact h1.monotoneOn (small b hb) (small a ha) q

/-! ### Pieces, seen from their first point -/

/-- **The piece from c_i to c_(i+m), seen from c_i.** -/
noncomputable def cut (c : Fin n → Iio α) (i m : ℕ) (h : i + m < n) (k : Fin (m+1)) : Iio α := ⟨(c ⟨i + k, by omega⟩ : Ordinal.{u}) - c ⟨i, by omega⟩, (Ordinal.sub_le_self _ _).trans_lt (c _).2⟩

theorem cut_zero (c : Fin n → Iio α) (i m : ℕ) (h : i + m < n) (k : Fin (m+1)) (hk : k.val = 0) : (cut c i m h k : Ordinal.{u}) = 0 := by
  have : (⟨i + k, by omega⟩ : Fin n) = ⟨i, by omega⟩ := Fin.ext (by simp [hk])
  change (c ⟨i + k, _⟩ : Ordinal.{u}) - _ = 0
  rw [this, Ordinal.sub_self]

theorem cut_steps {c : Fin n → Iio α} {ε : ℕ → Ordinal.{u}} (sc : Steps c ε) (i m : ℕ) (h : i + m < n) : Steps (cut c i m h) fun k => ε (i + k) := by
  intro k hk
  have le : (c ⟨i, by omega⟩ : Ordinal.{u}) ≤ c ⟨i + k, by omega⟩ := sc.mono.monotone (Fin.mk_le_mk.mpr (Nat.le_add_right i k))
  change (c ⟨i + (k+1), _⟩ : Ordinal.{u}) - _ = (c ⟨i + k, _⟩ : Ordinal.{u}) - _ + _
  have := sc (i + k) (by omega)
  rw [show (c ⟨i + (k+1), by omega⟩ : Ordinal.{u}) = c ⟨i + k, by omega⟩ + ω ^ ε (i + k) from this]
  conv_lhs => rw [← Ordinal.add_sub_cancel_of_le le, add_assoc, Ordinal.add_sub_cancel]

/-- Two pairs from 0 have one type iff both or none is tight. -/
theorem pair_type {c : Fin 2 → Iio α} {d : Fin 2 → Iio β} (c0 : (c 0 : Ordinal.{u}) = 0) (d0 : (d 0 : Ordinal.{u}) = 0) (c1 : 0 < (c 1 : Ordinal.{u})) (d1 : 0 < (d 1 : Ordinal.{u}))
    (tt : Tight (c 0) (c 1) ↔ Tight (d 0) (d 1)) : TypeEq c d := by
  have lc : c 0 < c 1 := Subtype.coe_lt_coe.mp (by rw [c0]; exact c1)
  have ld : d 0 < d 1 := Subtype.coe_lt_coe.mp (by rw [d0]; exact d1)
  have mc : Monotone c := (Fin.strictMono_iff_lt_succ.mpr fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact lc).monotone
  have md : Monotone d := (Fin.strictMono_iff_lt_succ.mpr fun i => by obtain rfl : i = 0 := Subsingleton.elim _ _; exact ld).monotone
  have ht {γ : Ordinal.{u}} {x y : Iio γ} (h : Tight x y) : x < y := h.1
  refine ⟨fun i j => ?_, fun i => ?_, fun i j k l h k' => ?_, fun i j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [lc, ld, lc.not_gt, ld.not_gt]
  · fin_cases i
    · simp [c0, d0]
    · simp [c1.ne', d1.ne']
  · rw [easier_iff (mc h) (mc k'), easier_iff (md h) (md k')]
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [c0, d0, c1.ne', d1.ne'] at h k' ⊢
  · fin_cases i <;> fin_cases j
    · exact iff_of_false (fun h => lt_irrefl _ (ht h)) fun h => lt_irrefl _ (ht h)
    · exact tt
    · exact iff_of_false (fun h => lt_asymm lc (ht h)) fun h => lt_asymm ld (ht h)
    · exact iff_of_false (fun h => lt_irrefl _ (ht h)) fun h => lt_irrefl _ (ht h)

/-- A determined pair from 0 is tight. Otherwise it has the type of (0, 2) and of (0, 3), and cannot meet both, since embeddings keep the number of terms. -/
theorem pair_det {c : Fin 2 → Iio α} (c0 : (c 0 : Ordinal.{u}) = 0) (c1 : 0 < (c 1 : Ordinal.{u})) (D : Determined c) : Tight (c 0) (c 1) := by
  by_contra tc
  obtain ⟨L, dL, eL⟩ := exists_nf (c 1 : Ordinal.{u})
  have key : ∀ k : ℕ, 2 ≤ k → L.length = k := by
    intro k hk
    have val (k : ℕ) : sm id (List.replicate k (0 : Ordinal.{u})) = k := by
      induction k with
      | zero => simp [sm]
      | succ k ih => rw [List.replicate_succ, sm, ih]; simp only [id, opow_zero]; exact_mod_cast Nat.add_comm 1 k
    have lt : ((k : ℕ) : Ordinal.{u}) < ω := natCast_lt_omega0 k
    let d : Fin 2 → Iio (ω : Ordinal.{u}) := ![⟨0, Set.mem_Iio.mpr omega0_pos⟩, ⟨k, Set.mem_Iio.mpr lt⟩]
    have T : TypeEq c d := pair_type c0 rfl c1 (show (0 : Ordinal.{u}) < k by exact_mod_cast (by omega : 0 < k)) (iff_of_false tc fun h => by
      obtain ⟨ε, e⟩ := tight_iff.mp h
      have e : ((k : ℕ) : Ordinal.{u}) = 0 + ω ^ ε := e
      rw [zero_add] at e
      rcases eq_or_ne ε 0 with rfl | q
      · rw [opow_zero] at e
        have : k = 1 := by exact_mod_cast e
        omega
      · have : (ω : Ordinal.{u}) ≤ ω ^ ε := by
          conv_lhs => rw [← opow_one ω]
          exact opow_le_opow_right omega0_pos (Order.one_le_iff_ne_zero.mpr q)
        rw [← e] at this; exact absurd lt (not_lt.mpr this))
    obtain ⟨γ, g, g', hg, hg', e⟩ := D _ d T
    obtain ⟨M, dM, h1, h2⟩ := emb_len hg L dL (by rw [eL]; exact (c 1).2)
    obtain ⟨N, dN, h3, h4⟩ := emb_len hg' (List.replicate k 0) (by rw [Dn]; exact List.pairwise_replicate.mpr (Or.inr le_rfl)) (by rw [val]; exact lt)
    have a : (⟨sm id L, by rw [eL]; exact (c 1).2⟩ : Iio α) = c 1 := Subtype.ext eL
    have b : (⟨sm id (List.replicate k (0 : Ordinal.{u})), by rw [val]; exact lt⟩ : Iio (ω : Ordinal.{u})) = d 1 := Subtype.ext (val k)
    rw [a] at h2; rw [b] at h4
    have := sm_dn_inj dM dN (h2.symm.trans ((congrArg Subtype.val (e 1)).trans h4))
    rw [← h1, this, h3, List.length_replicate]
  exact absurd ((key 2 le_rfl).symm.trans (key 3 (by omega))) (by omega)

/-- **A finite increasing tuple is closed iff each of its pieces, seen from its first point, is determined.** -/
theorem cut_iff {c : Fin n → Iio α} (hc : StrictMono c) : Cl (Set.range c) ↔ ∀ i m h, Determined (cut c i m h) := by
  constructor
  · intro H i m h
    obtain ⟨ε, sc⟩ := (cl_steps hc).mp H
    exact det_of_steps (cut_zero c i m h) (cut_steps sc i m h)
  · intro H
    refine (cl_tuple hc).mpr fun i h => ?_
    have l : (c ⟨i, by omega⟩ : Ordinal.{u}) < c ⟨i+1, h⟩ := hc (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
    have p : (cut c i 1 h 1 : Ordinal.{u}) = c ⟨i+1, h⟩ - c ⟨i, by omega⟩ := rfl
    have t := pair_det (cut_zero c i 1 h 0 rfl) (by rw [p]; exact pos_iff_ne_zero.mpr (sub_pos' l)) (H i 1 h)
    obtain ⟨ε, e⟩ := tight_iff.mp t
    rw [p, cut_zero c i 1 h 0 rfl, zero_add] at e
    exact tight_iff.mpr ⟨ε, by rw [← e, Ordinal.add_sub_cancel_of_le l.le]⟩

/-- **The largest class**: if K is a class of strictly increasing tuples, all determined, and K contains with a tuple its pieces, then all tuples in K are closed. By `cut_iff` the closed tuples from 0 are such a class. -/
theorem cut_largest (K : ∀ {n : ℕ} {α : Ordinal.{u}}, (Fin n → Iio α) → Prop) (h1 : ∀ {n α} (c : Fin n → Iio α), K c → Determined c)
    (h2 : ∀ {n α} (c : Fin n → Iio α), K c → ∀ i m h, K (cut c i m h)) {c : Fin n → Iio α} (hc : StrictMono c) (k : K c) : Cl (Set.range c) :=
  (cut_iff hc).mpr fun i m h => h1 _ (h2 c k i m h)

end

end LogicUnity.CrossRepo.MainBenchMrp
