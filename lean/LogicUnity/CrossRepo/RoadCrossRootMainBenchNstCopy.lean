import LogicUnity.CrossRepo.RoadCrossRootMainBenchNrpExt
import LogicUnity.CrossRepo.RoadCrossRootMainBenchNstMap

/-!
# What the copies for ξ ↦ β + ξ and ξ ↦ ω·ξ show

* `add_type`: for ξ ↦ β + ξ **a copy depends only on the order of its exponents among each other and with the exponents of β**. β may change too; so the pattern of a closed set is found without knowing β.
* `succ_shown`: for each n there is one pattern whose copies along β = ω^(b (n-1)) + … + ω^(b 0) show one exponent above each b t; **the least copy shows the least one**.
* `chain_shown`, `term_shown`: one pattern shows the k-th exponent, another the exponent b t of β. So comparing their least copies tells whether at least k exponents lie below b t.
* `mul_types`, `mul_finite`: for ξ ↦ ω·ξ every set of m-tuples of points below ω^ω is a property of types. So **the restriction theorem gives a finite set of members below all members, for every such set**.
-/

namespace LogicUnity.CrossRepo.MainBenchNst
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainBenchMrp
open LogicUnity.CrossRepo.MainMeasSum (sm pw_pos Down Right)
open LogicUnity.CrossRepo.MainMeasMov
open LogicUnity.CrossRepo.MainMeasBoth (plc lnorm)
open LogicUnity.CrossRepo.MainBench (Level)

set_option autoImplicit false

universe u

/-! ### ξ ↦ β + ξ: only the order counts -/

section
variable {I : Type} {b b' : I → Ordinal.{u}} {V V' : ℕ → Ordinal.{u}}

/-- One direction. -/
theorem add_type_mp (B : List I) (hV' : StrictMono V') (hbb : ∀ i j, b i < b j ↔ b' i < b' j) (hbV : ∀ i a, b i < V a ↔ b' i < V' a) (hVb : ∀ i a, V a < b i ↔ V' a < b' i)
    {P : Nam} (h : Val (fun x => sm b B + x) P V) : Val (fun x => sm b' B + x) P V' := by
  classical
  let φ : I ⊕ ℕ → Ordinal.{u} := Sum.elim b V
  let φ' : I ⊕ ℕ → Ordinal.{u} := Sum.elim b' V'
  let lt : I ⊕ ℕ → I ⊕ ℕ → Bool := fun x y => decide (φ x < φ y)
  have R : Right lt φ fun _ => True := fun x y _ _ => by simp [lt]
  have R' : Right lt φ' fun _ => True := by
    rintro (i | a) (j | c) - -
    · simpa [lt, φ, φ'] using hbb i j
    · simpa [lt, φ, φ'] using hbV i c
    · simpa [lt, φ, φ'] using hVb j a
    · simpa [lt, φ, φ'] using h.1.lt_iff_lt.trans hV'.lt_iff_lt.symm
  have le (l l' : List (I ⊕ ℕ)) : sm φ l ≤ sm φ l' ↔ sm φ' l ≤ sm φ' l' := (le2_iff R (fun _ _ => trivial) fun _ _ => trivial).symm.trans (le2_iff R' (fun _ _ => trivial) fun _ _ => trivial)
  have eB : sm φ (B.map Sum.inl) = sm b B ∧ sm φ' (B.map Sum.inl) = sm b' B := ⟨by rw [sm_map]; rfl, by rw [sm_map]; rfl⟩
  have eV (l : List ℕ) : sm φ (l.map Sum.inr) = sm V l ∧ sm φ' (l.map Sum.inr) = sm V' l := ⟨by rw [sm_map]; rfl, by rw [sm_map]; rfl⟩
  have pr (l l' : List ℕ) : sm b B + sm V l = sm V l' ↔ sm b' B + sm V' l = sm V' l' := by
    rw [← eB.1, ← eB.2, ← (eV l).1, ← (eV l).2, ← (eV l').1, ← (eV l').2, ← smA_app, ← smA_app, le_antisymm_iff, le_antisymm_iff, le, le]
  refine ⟨hV', fun p hp => (pr _ _).mp (h.2.1 p hp), fun j hj ⟨z, e⟩ => h.2.2 j hj ?_⟩
  have : sm b' B ≤ sm V' ((rankOf P.1).take j) := le_self_add.trans_eq e
  rw [← eB.2, ← (eV _).2, ← le, eB.1, (eV _).1] at this
  exact ⟨_, Ordinal.add_sub_cancel_of_le this⟩

/-- **The copies depend only on the order of the exponents.** -/
theorem add_type (B : List I) (hV : StrictMono V) (hV' : StrictMono V') (hbb : ∀ i j, b i < b j ↔ b' i < b' j) (hbV : ∀ i a, b i < V a ↔ b' i < V' a) (hVb : ∀ i a, V a < b i ↔ V' a < b' i)
    (P : Nam) : Val (fun x => sm b B + x) P V ↔ Val (fun x => sm b' B + x) P V' :=
  ⟨add_type_mp B hV' hbb hbV hVb, add_type_mp B hV (fun i j => (hbb i j).symm) (fun i a => (hbV i a).symm) fun i a => (hVb i a).symm⟩

end

/-! ### Exponents that a copy shows -/

section
variable {β : Ordinal.{u}} {P : Nam}

/-- A point ω^e of a copy is a place with one term. -/
theorem one_term {V : ℕ → Ordinal.{u}} (hV : StrictMono V) {l : List ℕ} {e : Ordinal.{u}} (h : sm V l = ω ^ e) : ∃ a, lnorm l = [a] ∧ V a = e := by
  obtain ⟨h1, d1⟩ := sm_lnorm hV l
  have : (lnorm l).map V = [e] := sm_dn_inj d1 (List.pairwise_singleton _ _) (by rw [h1, h]; simp [sm])
  obtain ⟨a, ha, q⟩ := List.map_eq_singleton_iff.mp this
  exact ⟨a, ha, q⟩

/-- **The exponents of β are the same in all copies**, if a copy has 0 and β. -/
theorem beta_fixed {V W : ℕ → Ordinal.{u}} (hV : Val (fun x => β + x) P V) (hW : Val (fun x => β + x) P W) {i j : ℕ} (hij : (i, j) ∈ P.2) (hi : plc V (rankOf P.1) i = 0) {a : ℕ}
    (ha : a ∈ nrm (rankOf P.1) j) : W a = V a := by
  obtain ⟨h1, d1⟩ := sm_lnorm hV.1 ((rankOf P.1).take i)
  have ei : lnorm ((rankOf P.1).take i) = [] := by
    have : (lnorm ((rankOf P.1).take i)).map V = [] := sm_dn_inj d1 List.Pairwise.nil (by rw [h1]; exact hi)
    exact List.map_eq_nil_iff.mp this
  have hi' : plc W (rankOf P.1) i = 0 := by
    have := (sm_lnorm hW.1 ((rankOf P.1).take i)).1
    rw [ei] at this
    exact this.symm
  have e1 : plc V (rankOf P.1) j = β := by have := hV.2.1 _ hij; dsimp only at this; rw [hi, add_zero] at this; exact this.symm
  have e2 : plc W (rankOf P.1) j = β := by have := hW.2.1 _ hij; dsimp only at this; rw [hi', add_zero] at this; exact this.symm
  obtain ⟨k1, f1⟩ := sm_lnorm hV.1 ((rankOf P.1).take j)
  obtain ⟨k2, f2⟩ := sm_lnorm hW.1 ((rankOf P.1).take j)
  have := sm_dn_inj f2 f1 (by rw [k1, k2]; exact e2.trans e1.symm)
  exact List.map_inj_left.mp this a ha

end

section
variable {n : ℕ} (b : Fin n → Ordinal.{u}) (hb : StrictMono b)

/-- The ordinal with the exponents b, the largest first. -/
noncomputable def bsum : Ordinal.{u} := sm b (List.finRange n).reverse

include hb

theorem bsum_dn : Dn ((List.finRange n).reverse.map b) := by
  rw [Dn, List.pairwise_map, List.pairwise_reverse]
  exact (List.pairwise_lt_finRange n).imp fun l => (hb l).le

/-- **One pattern shows an exponent above each exponent of β.** Some copy has ω^(b t + 1) at the place r t; every copy has ω^e with b t < e there; the least copy has ω^(b t + 1). -/
theorem succ_shown : ∃ (P : (rep fun x => bsum b + x).Pat) (r : Fin n → Fin ((rep fun x => bsum b + x).size P)),
    (∃ (α : Ordinal.{u}) (c : Fin ((rep fun x => bsum b + x).size P) → Iio α), (rep fun x => bsum b + x).Copy P α c ∧ ∀ t, (c (r t) : Ordinal.{u}) = ω ^ (b t + 1)) ∧
    (∀ (α : Ordinal.{u}) (c : Fin ((rep fun x => bsum b + x).size P) → Iio α), (rep fun x => bsum b + x).Copy P α c → ∀ t, ∃ e, b t < e ∧ (c (r t) : Ordinal.{u}) = ω ^ e) ∧
    ∀ (α : Ordinal.{u}) (c : Fin ((rep fun x => bsum b + x).size P) → Iio α), (rep fun x => bsum b + x).LeastCopy P α c → ∀ t, (c (r t) : Ordinal.{u}) = ω ^ (b t + 1) := by
  set β := bsum b with hβ
  have eβ : sm id ((List.finRange n).reverse.map b) = β := by rw [sm_map]; rfl
  obtain ⟨α, hα⟩ : ∃ α : Ordinal.{u}, ∀ x ∈ (insert 0 (insert β (Set.range (fun t => ω ^ b t) ∪ Set.range fun t => ω ^ (b t + 1))) : Set Ordinal.{u}), x < α := by
    obtain ⟨M, hM⟩ := (((Set.finite_range fun t => (ω ^ b t : Ordinal.{u})).union (Set.finite_range fun t => (ω ^ (b t + 1) : Ordinal.{u}))).insert β |>.insert 0).bddAbove
    exact ⟨Order.succ M, fun x hx => Order.lt_succ_of_le (hM hx)⟩
  have h0 := hα 0 (by simp)
  have h1 := hα β (by simp)
  have h2 (t) := hα (ω ^ b t) (by simp)
  have h3 (t) := hα (ω ^ (b t + 1)) (by simp)
  obtain ⟨A, fA, cA, sub, -, -⟩ := exists_hullE (addS β) (α := α) (F := {⟨0, h0⟩, ⟨β, h1⟩} ∪ (Set.range (fun t => (⟨_, h2 t⟩ : Iio α)) ∪ Set.range fun t => (⟨_, h3 t⟩ : Iio α)))
    (((Set.finite_singleton _).insert _).union ((Set.finite_range _).union (Set.finite_range _)))
  obtain ⟨P, (c : Fin P.1.1.1 → Iio α), hc, rfl⟩ := (rep_closed (addS β) A).mp ⟨fA, .inr cA⟩
  have hc : CopyE (fun x => β + x) P.1 c := hc
  obtain ⟨i0, e0⟩ := sub (show (⟨0, h0⟩ : Iio α) ∈ _ from .inl (.inl rfl))
  obtain ⟨j0, ej⟩ := sub (show (⟨β, h1⟩ : Iio α) ∈ _ from .inl (.inr rfl))
  choose s hs using fun t => sub (show (⟨_, h2 t⟩ : Iio α) ∈ _ from .inr (.inl ⟨t, rfl⟩))
  choose r hr using fun t => sub (show (⟨_, h3 t⟩ : Iio α) ∈ _ from .inr (.inr ⟨t, rfl⟩))
  have e0 : (c i0 : Ordinal.{u}) = 0 := congrArg Subtype.val e0
  have ej : (c j0 : Ordinal.{u}) = β := congrArg Subtype.val ej
  have hs (t) : (c (s t) : Ordinal.{u}) = ω ^ b t := congrArg Subtype.val (hs t)
  have hr (t) : (c (r t) : Ordinal.{u}) = ω ^ (b t + 1) := congrArg Subtype.val (hr t)
  obtain ⟨V, hV, EV⟩ := (copyE_val P.2 c).mp hc
  have pij : (i0.val, j0.val) ∈ P.1.2 := (copyE_iff (addS β) hc i0 j0).mp (show β + (c i0 : Ordinal.{u}) = c j0 by rw [e0, ej, add_zero])
  choose x hx ex using fun t => one_term hV.1 ((EV (s t)).symm.trans (hs t))
  choose y hy ey using fun t => one_term hV.1 ((EV (r t)).symm.trans (hr t))
  have all (α' : Ordinal.{u}) (d : Fin P.1.1.1 → Iio α') (hd : CopyE (fun x => β + x) P.1 d) (t) : ∃ e, b t < e ∧ (d (r t) : Ordinal.{u}) = ω ^ e := by
    obtain ⟨W, hW, EW⟩ := (copyE_val P.2 d).mp hd
    have xy : x t < y t := hV.1.lt_iff_lt.mp (by rw [ex, ey]; exact (Order.lt_succ _).trans_eq (Order.succ_eq_add_one _))
    have mem : x t ∈ nrm (rankOf P.1.1) j0 := by
      have := (sm_lnorm hV.1 ((rankOf P.1.1).take j0))
      have e : (lnorm ((rankOf P.1.1).take j0)).map V = (List.finRange n).reverse.map b := sm_dn_inj this.2 (bsum_dn b hb) (by rw [this.1, eβ, ← ej, EV]; rfl)
      have : b t ∈ (lnorm ((rankOf P.1.1).take j0)).map V := by rw [e]; exact List.mem_map_of_mem (by simp)
      obtain ⟨a, ha, e⟩ := List.mem_map.mp this
      rw [← ex] at e
      rw [← hV.1.injective e]; exact ha
    refine ⟨W (y t), ?_, ?_⟩
    · have := beta_fixed hV hW pij ((EV i0).symm.trans e0) mem
      rw [← ex, ← this]; exact hW.1 xy
    · rw [EW]
      change sm W _ = _
      rw [← (sm_lnorm hW.1 _).1, hy]; simp [sm]
  refine ⟨P, r, ⟨α, c, hc, hr⟩, all, fun α' d hd t => ?_⟩
  obtain ⟨e, l, he⟩ := all α' d hd.1 t
  refine le_antisymm ?_ ?_
  · -- the copy c, read in a common longer world
    have up {α α' : Ordinal.{u}} (l : α ≤ α') {c : Fin P.1.1.1 → Iio α} (hc : CopyE (fun x => β + x) P.1 c) :
        (rep fun x => β + x).Copy P α' fun i => (⟨c i, lt_of_lt_of_le (c i).2 l⟩ : Iio α') := copyE_up (x := c) P.2.1 (fun _ => rfl) hc
    obtain ⟨(m : Fin P.1.1.1 → Iio (max α α')), hm⟩ := add_agrees β (max α α') P ⟨_, up (le_max_left α α') hc⟩
    have k1 := leastE_up (α := α') (β := max α α') hd hm (r t)
    have k2 : (m (r t) : Ordinal.{u}) ≤ c (r t) := hm.2 _ (up (le_max_left α α') hc) (r t)
    rw [k1, ← hr]; exact k2
  · rw [he]
    refine opow_le_opow_right omega0_pos ?_
    rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt l

end

/-- **One pattern shows the k-th exponent.** -/
theorem chain_shown (β : Ordinal.{u}) (k : ℕ) : ∃ (P : (rep fun x => β + x).Pat) (r : Fin ((rep fun x => β + x).size P)), ∀ (α : Ordinal.{u}) (c : Fin ((rep fun x => β + x).size P) → Iio α),
    (rep fun x => β + x).LeastCopy P α c → (c r : Ordinal.{u}) = ω ^ (k : Ordinal.{u}) := by
  let α : Ordinal.{u} := ω ^ (ω : Ordinal.{u})
  have h (i : ℕ) : (ω ^ (i : Ordinal.{u}) : Ordinal.{u}) < α := (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 _)
  obtain ⟨A, fA, cA, sub, -, -⟩ := exists_hullE (addS β) (α := α) (Set.finite_range fun i : Fin (k+1) => (⟨_, h i.val⟩ : Iio α))
  obtain ⟨P, (c : Fin P.1.1.1 → Iio α), hc, rfl⟩ := (rep_closed (addS β) A).mp ⟨fA, .inr cA⟩
  have hc : CopyE (fun x => β + x) P.1 c := hc
  choose r hr using fun i => sub ⟨i, rfl⟩
  have hr (i : Fin (k+1)) : (c (r i) : Ordinal.{u}) = ω ^ (i.val : Ordinal.{u}) := congrArg Subtype.val (hr i)
  obtain ⟨V, hV, EV⟩ := (copyE_val P.2 c).mp hc
  choose y hy ey using fun i => one_term hV.1 ((EV (r i)).symm.trans (hr i))
  refine ⟨P, r (Fin.last k), fun α' d hd => le_antisymm ?_ ?_⟩
  · have up {α α' : Ordinal.{u}} (l : α ≤ α') {c : Fin P.1.1.1 → Iio α} (hc : CopyE (fun x => β + x) P.1 c) :
        (rep fun x => β + x).Copy P α' fun i => (⟨c i, lt_of_lt_of_le (c i).2 l⟩ : Iio α') := copyE_up (x := c) P.2.1 (fun _ => rfl) hc
    obtain ⟨(m : Fin P.1.1.1 → Iio (max α α')), hm⟩ := add_agrees β (max α α') P ⟨_, up (le_max_left α α') hc⟩
    have k1 := leastE_up (α := α') (β := max α α') hd hm (r (Fin.last k))
    have k2 : (m (r (Fin.last k)) : Ordinal.{u}) ≤ c (r (Fin.last k)) := hm.2 _ (up (le_max_left α α') hc) _
    rw [k1]; exact k2.trans_eq (hr _)
  · obtain ⟨W, hW, EW⟩ := (copyE_val P.2 d).mp hd.1
    have low : ∀ i (hi : i < k+1), (i : Ordinal.{u}) ≤ W (y ⟨i, hi⟩) := by
      intro i
      induction i with
      | zero => intro _; rw [Nat.cast_zero]; exact zero_le
      | succ i ih =>
        intro hi
        have l : y ⟨i, by omega⟩ < y ⟨i+1, hi⟩ := hV.1.lt_iff_lt.mp (by rw [ey, ey]; exact_mod_cast Nat.lt_succ_self i)
        rw [Nat.cast_succ, ← Order.succ_eq_add_one]
        exact Order.succ_le_of_lt ((ih (by omega)).trans_lt (hW.1 l))
    rw [EW]
    change _ ≤ sm W _
    rw [← (sm_lnorm hW.1 _).1, hy]
    rw [List.map_singleton, show sm id [W (y (Fin.last k))] = ω ^ W (y (Fin.last k)) by simp [sm]]
    exact opow_le_opow_right omega0_pos (low k (Nat.lt_succ_self k))

/-- **One pattern shows the exponent b t of β.** -/
theorem term_shown {n : ℕ} (b : Fin n → Ordinal.{u}) (hb : StrictMono b) (t : Fin n) : ∃ (P : (rep fun x => bsum b + x).Pat) (r : Fin ((rep fun x => bsum b + x).size P)),
    (∃ α : Ordinal.{u}, (rep fun x => bsum b + x).Occurs P α) ∧
    ∀ (α : Ordinal.{u}) (c : Fin ((rep fun x => bsum b + x).size P) → Iio α), (rep fun x => bsum b + x).Copy P α c → (c r : Ordinal.{u}) = ω ^ b t := by
  set β := bsum b with hβ
  have eβ : sm id ((List.finRange n).reverse.map b) = β := by rw [sm_map]; rfl
  let α : Ordinal.{u} := Order.succ (max β (ω ^ b t))
  have h0 : 0 < α := lt_of_le_of_lt zero_le (Order.lt_succ (max β (ω ^ b t)))
  have h1 : β < α := Order.lt_succ_of_le (le_max_left _ _)
  have h2 : ω ^ b t < α := Order.lt_succ_of_le (le_max_right _ _)
  obtain ⟨A, fA, cA, sub, -, -⟩ := exists_hullE (addS β) (α := α) (F := {⟨0, h0⟩, ⟨β, h1⟩, ⟨_, h2⟩}) (((Set.finite_singleton _).insert _).insert _)
  obtain ⟨P, (c : Fin P.1.1.1 → Iio α), hc, rfl⟩ := (rep_closed (addS β) A).mp ⟨fA, .inr cA⟩
  have hc : CopyE (fun x => β + x) P.1 c := hc
  obtain ⟨i0, e0⟩ := sub (show (⟨0, h0⟩ : Iio α) ∈ _ from .inl rfl)
  obtain ⟨j0, ej⟩ := sub (show (⟨β, h1⟩ : Iio α) ∈ _ from .inr (.inl rfl))
  obtain ⟨s, hs⟩ := sub (show (⟨_, h2⟩ : Iio α) ∈ _ from .inr (.inr rfl))
  have e0 : (c i0 : Ordinal.{u}) = 0 := congrArg Subtype.val e0
  have ej : (c j0 : Ordinal.{u}) = β := congrArg Subtype.val ej
  have hs : (c s : Ordinal.{u}) = ω ^ b t := congrArg Subtype.val hs
  obtain ⟨V, hV, EV⟩ := (copyE_val P.2 c).mp hc
  have pij : (i0.val, j0.val) ∈ P.1.2 := (copyE_iff (addS β) hc i0 j0).mp (show β + (c i0 : Ordinal.{u}) = c j0 by rw [e0, ej, add_zero])
  obtain ⟨x, hx, ex⟩ := one_term hV.1 ((EV s).symm.trans hs)
  refine ⟨P, s, ⟨α, c, hc⟩, fun α' d hd => ?_⟩
  obtain ⟨W, hW, EW⟩ := (copyE_val P.2 d).mp hd
  have mem : x ∈ nrm (rankOf P.1.1) j0 := by
    have := (sm_lnorm hV.1 ((rankOf P.1.1).take j0))
    have e : (lnorm ((rankOf P.1.1).take j0)).map V = (List.finRange n).reverse.map b := sm_dn_inj this.2 (bsum_dn b hb) (by rw [this.1, eβ, ← ej, EV]; rfl)
    have : b t ∈ (lnorm ((rankOf P.1.1).take j0)).map V := by rw [e]; exact List.mem_map_of_mem (by simp)
    obtain ⟨a, ha, e⟩ := List.mem_map.mp this
    rw [← ex] at e
    rw [← hV.1.injective e]; exact ha
  have := beta_fixed hV hW pij ((EV i0).symm.trans e0) mem
  rw [EW]
  change sm W _ = _
  rw [← (sm_lnorm hW.1 _).1, hx, List.map_singleton, this, ex]; simp [sm]

/-! ### ξ ↦ ω·ξ: every set of tuples below ω^ω -/

/-- "The values are finite powers and belong to A." -/
def InA {m : ℕ} (A : Set (Fin m → Ordinal.{u})) (α : Ordinal.{u}) (ρ : Fin m → Iio α) : Prop := (∀ i, (ρ i : Ordinal.{u}) < ω ^ (ω : Ordinal.{u})) ∧ (fun i => (ρ i : Ordinal.{u})) ∈ A

/-- Points below ω^ω are the same in all copies. -/
theorem mul_point {P : (rep fun x : Ordinal.{u} => ω * x).Pat} {α β : Ordinal.{u}} {c : Fin ((rep fun x : Ordinal.{u} => ω * x).size P) → Iio α} {d : Fin ((rep fun x : Ordinal.{u} => ω * x).size P) → Iio β}
    (hc : (rep fun x : Ordinal.{u} => ω * x).Copy P α c) (hd : (rep fun x : Ordinal.{u} => ω * x).Copy P β d) (i) (h : (c i : Ordinal.{u}) < ω ^ (ω : Ordinal.{u})) : (d i : Ordinal.{u}) = c i := by
  have hc : CopyE (fun x : Ordinal.{u} => ω * x) P.1 c := hc
  have hd : CopyE (fun x : Ordinal.{u} => ω * x) P.1 d := hd
  rw [← mvo_mul] at hc hd
  obtain ⟨V, hV, eV⟩ := (copyE_val P.2 _).mp hc
  obtain ⟨W, hW, eW⟩ := (copyE_val P.2 _).mp hd
  refine (eW i).trans (Eq.trans ?_ (eV i).symm)
  refine sm_congr fun a ha => mul_same P.2 hV hW (lt_top (List.mem_of_mem_take ha)) ?_
  refine (opow_lt_opow_iff_right one_lt_omega0).mp (lt_of_le_of_lt ?_ h)
  rw [eV]
  change _ ≤ sm V ((rankOf P.1.1).take _)
  obtain ⟨u, t, e⟩ := List.append_of_mem ha
  rw [e, smA_app]
  exact le_trans (le_self_add (a := ω ^ (V a))) (le_add_self)

/-- **Every set of tuples below ω^ω is a property of types.** -/
theorem mul_types {m : ℕ} (A : Set (Fin m → Ordinal.{u})) (P : (rep fun x : Ordinal.{u} => ω * x).Pat) (α β : Ordinal.{u}) (c : Fin ((rep fun x : Ordinal.{u} => ω * x).size P) → Iio α)
    (d : Fin ((rep fun x : Ordinal.{u} => ω * x).size P) → Iio β) (s : Fin m → Fin ((rep fun x : Ordinal.{u} => ω * x).size P)) (hc : (rep fun x : Ordinal.{u} => ω * x).Copy P α c)
    (hd : (rep fun x : Ordinal.{u} => ω * x).Copy P β d) (h : InA A α (c ∘ s)) : InA A β (d ∘ s) := by
  have e (i) : (d (s i) : Ordinal.{u}) = c (s i) := mul_point hc hd (s i) (h.1 i)
  exact ⟨fun i => (e i).trans_lt (h.1 i), by rw [show (fun i => (((d ∘ s) i : Iio β) : Ordinal.{u})) = fun i => ((c (s i) : Iio α) : Ordinal.{u}) from funext e]; exact h.2⟩

/-- **The restriction theorem gives finitely many members below all members**, for every set of m-tuples of points below ω^ω. For m = 1 this is the least element of a set. -/
theorem mul_finite {m : ℕ} (hm : 0 < m) (A : Set (Fin m → Ordinal.{u})) (hA : ∀ a ∈ A, ∀ i, a i < ω ^ (ω : Ordinal.{u})) : ∃ F ⊆ A, F.Finite ∧ ∀ a ∈ A, ∃ f ∈ F, f ≤ a := by
  obtain ⟨T, fT, h1, -, h3⟩ := closed_parts (S := fun x : Ordinal.{u} => ω * x) (.inr rfl) hm (InA A) (mul_types A)
  let α : Ordinal.{u} := ω ^ (ω : Ordinal.{u})
  let F : Set (Fin m → Ordinal.{u}) := {f | ∃ q ∈ T, ∃ c : Fin ((rep fun x : Ordinal.{u} => ω * x).size q.1) → Iio α, (rep fun x : Ordinal.{u} => ω * x).LeastCopy q.1 α c ∧ f = fun i => (c (q.2 i) : Ordinal.{u})}
  refine ⟨F, ?_, ?_, fun a ha => ?_⟩
  · rintro _ ⟨q, hq, c, hc, rfl⟩
    exact (h1 q hq α c hc.1).2
  · classical
    refine (fT.biUnion (t := fun q => {f | ∃ c : Fin ((rep fun x : Ordinal.{u} => ω * x).size q.1) → Iio α, (rep fun x : Ordinal.{u} => ω * x).LeastCopy q.1 α c ∧ f = fun i => (c (q.2 i) : Ordinal.{u})}) fun q _ => ?_).subset ?_
    · refine Set.Subsingleton.finite ?_
      rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩
      rw [Level.least_unique hc hd]
    · rintro f ⟨q, hq, c, hc, rfl⟩
      exact Set.mem_biUnion hq ⟨c, hc, rfl⟩
  · obtain ⟨q, hq, c, hc, l⟩ := h3 α (fun i => ⟨a i, hA a ha i⟩) ⟨fun i => hA a ha i, ha⟩
    exact ⟨_, ⟨q, hq, c, hc, rfl⟩, fun i => l i⟩

end LogicUnity.CrossRepo.MainBenchNst
