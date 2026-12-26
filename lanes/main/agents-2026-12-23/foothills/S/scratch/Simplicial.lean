import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Finite pieces of a discretely ordered commutative monoid

`approx`: let `D` be a linearly ordered cancellative commutative monoid with least element `0`, with
differences, and with a least positive element `u`. Every finite set of elements of `D` can be sent
to natural numbers so that order and sums are kept and `u` goes to `1`.
-/

namespace LogicUnity.CrossRepo.RoadFoothillsSimplicial

open Finset

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section
variable {D : Type*} [AddCancelCommMonoid D] [LinearOrder D] [IsOrderedAddMonoid D]
  (h0 : ∀ x : D, 0 ≤ x) (hsub : ∀ x y : D, x ≤ y → ∃ z, y = x + z)
  {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The inclusion in the group of differences. -/
noncomputable def of : D →+ Algebra.GrothendieckAddGroup D :=
  Algebra.GrothendieckAddGroup.of

theorem of_inj : Function.Injective (of : D → Algebra.GrothendieckAddGroup D) :=
  Algebra.GrothendieckAddGroup.of_injective

/-- The value of an integer combination of the family `T`. -/
noncomputable def ev (T : ι → D) (c : ι → ℤ) : Algebra.GrothendieckAddGroup D :=
  ∑ i, c i • of (T i)

/-- A change of the family that keeps values and sends combinations with coefficients `≥ 0` to
such combinations. -/
def Refines (T T' : ι → D) (M : (ι → ℤ) →+ (ι → ℤ)) : Prop :=
  (∀ c, ev T' (M c) = ev T c) ∧ ∀ c, 0 ≤ c → 0 ≤ M c

theorem Refines.trans {T T' T'' : ι → D} {M M' : (ι → ℤ) →+ (ι → ℤ)} (h : Refines T T' M)
    (h' : Refines T' T'' M') : Refines T T'' (M'.comp M) :=
  ⟨fun c => (h'.1 _).trans (h.1 c), fun c hc => h'.2 _ (h.2 c hc)⟩

/-- `c i` is replaced by `c i + c j`. -/
def shear (i j : ι) : (ι → ℤ) →+ (ι → ℤ) where
  toFun c := Function.update c i (c i + c j)
  map_zero' := by ext k; by_cases h : k = i <;> simp [Function.update_apply, h]
  map_add' a b := by
    ext k; by_cases h : k = i
    · subst h; simp; ring
    · simp [Function.update_apply, h]

/-- `c i` is replaced by `0`. -/
def kill (i : ι) : (ι → ℤ) →+ (ι → ℤ) where
  toFun c := Function.update c i 0
  map_zero' := by ext k; by_cases h : k = i <;> simp [Function.update_apply, h]
  map_add' a b := by ext k; by_cases h : k = i <;> simp [Function.update_apply, h]

theorem shear_refines (T : ι → D) {i j : ι} (hij : i ≠ j) {y : D} (h : T j = T i + y) :
    Refines T (Function.update T j y) (shear i j) := by
  constructor
  · intro c
    unfold ev
    rw [← Finset.add_sum_erase _ _ (mem_univ i), ← Finset.add_sum_erase _ _ (mem_univ i)]
    have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij.symm, mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hj, ← Finset.add_sum_erase _ _ hj]
    have hr : ∑ k ∈ (univ.erase i).erase j, (shear i j c) k • of (Function.update T j y k) =
        ∑ k ∈ (univ.erase i).erase j, c k • of (T k) := by
      refine Finset.sum_congr rfl fun k hk => ?_
      have h1 := (mem_erase.1 hk).1
      have h2 := (mem_erase.1 (mem_erase.1 hk).2).1
      simp [shear, Function.update_apply, h1, h2]
    rw [hr]
    simp only [shear, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.update_self,
      Function.update_of_ne hij, Function.update_of_ne hij.symm, h, map_add, add_smul, smul_add]
    abel
  · intro c hc k
    by_cases hk : k = i
    · subst hk; simpa [shear] using add_nonneg (hc k) (hc j)
    · simpa [shear, Function.update_apply, hk] using hc k

theorem kill_refines (T : ι → D) {i : ι} (h : T i = 0) : Refines T T (kill i) := by
  constructor
  · intro c
    unfold ev
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k = i
    · subst hk; simp [h]
    · simp [kill, Function.update_apply, hk]
  · intro c hc k
    by_cases hk : k = i
    · subst hk; simp [kill]
    · simpa [kill, Function.update_apply, hk] using hc k

theorem ev_nat (T : ι → D) {c : ι → ℤ} (hc : 0 ≤ c) :
    ev T c = of (∑ i, (c i).toNat • T i) := by
  unfold ev
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_nsmul, ← natCast_zsmul, Int.toNat_of_nonneg (hc i)]

include h0 hsub

theorem one_relation : ∀ (m k : ℕ) (T : ι → D) (z : ι → ℤ), ev T z = 0 → (∀ i, |z i| ≤ m) →
    (univ.filter fun i => |z i| = m).card ≤ k →
      ∃ T' M, Refines T T' M ∧ M z = 0 := by
  intro m
  induction m with
  | zero =>
    intro k T z _ hz _
    have : z = 0 := by ext i; simpa using hz i
    subst this
    exact ⟨T, AddMonoidHom.id _, ⟨fun _ => rfl, fun _ h => h⟩, rfl⟩
  | succ m ihm =>
    intro k
    induction k with
    | zero =>
      intro T z hz hb hk
      refine ihm (Fintype.card ι) T z hz (fun i => ?_) (card_le_univ _)
      have h1 : i ∉ univ.filter fun i => |z i| = ((m + 1 : ℕ) : ℤ) := by
        rw [card_eq_zero.1 (Nat.le_zero.1 hk)]; exact notMem_empty i
      have h2 : |z i| ≠ ((m + 1 : ℕ) : ℤ) := fun h => h1 (mem_filter.2 ⟨mem_univ i, h⟩)
      have h3 := hb i
      push_cast at h2 h3 ⊢
      omega
    | succ k ihk =>
      -- an entry with the greatest value, positive; induction on the number of negative entries
      have pos : ∀ (d : ℕ) (T : ι → D) (z : ι → ℤ) (a : ι), ev T z = 0 →
          (∀ i, |z i| ≤ ((m + 1 : ℕ) : ℤ)) →
          (univ.filter fun i => |z i| = ((m + 1 : ℕ) : ℤ)).card ≤ k + 1 → z a = ((m + 1 : ℕ) : ℤ) →
          (univ.filter fun i => z i < 0).card ≤ d → ∃ T' M, Refines T T' M ∧ M z = 0 := by
        have drop : ∀ (z z' : ι → ℤ) (a : ι),
            (univ.filter fun i => |z i| = ((m + 1 : ℕ) : ℤ)).card ≤ k + 1 →
            |z a| = ((m + 1 : ℕ) : ℤ) → |z' a| ≠ ((m + 1 : ℕ) : ℤ) → (∀ i, i ≠ a → z' i = z i) →
            (univ.filter fun i => |z' i| = ((m + 1 : ℕ) : ℤ)).card ≤ k := by
          intro z z' a hc ha ha' he
          refine Nat.lt_succ_iff.1 (lt_of_lt_of_le (card_lt_card ?_) hc)
          refine (ssubset_iff_of_subset ?_).2 ⟨a, mem_filter.2 ⟨mem_univ a, ha⟩, fun h =>
            ha' (mem_filter.1 h).2⟩
          intro i hi
          have h1 := (mem_filter.1 hi).2
          have h2 : i ≠ a := by rintro rfl; exact ha' h1
          rw [he i h2] at h1
          exact mem_filter.2 ⟨mem_univ i, h1⟩
        intro d
        induction d with
        | zero =>
          intro T z a hz hb hc ha hd
          have hnn : 0 ≤ z := by
            intro i
            by_contra hi
            have : i ∈ univ.filter fun i => z i < 0 := mem_filter.2 ⟨mem_univ i, not_le.1 hi⟩
            rw [card_eq_zero.1 (Nat.le_zero.1 hd)] at this
            exact notMem_empty i this
          have h1 : ∑ i, (z i).toNat • T i = 0 := by
            apply of_inj
            rw [← ev_nat T hnn, hz, map_zero]
          have h2 : (z a).toNat • T a = 0 :=
            (Finset.sum_eq_zero_iff_of_nonneg fun i _ => h0 _).1 h1 a (mem_univ a)
          have h3 : T a = 0 := by
            have h4 : (z a).toNat = m + 1 := by rw [ha]; simp
            rw [h4, succ_nsmul] at h2
            exact le_antisymm (h2 ▸ le_add_of_nonneg_left (h0 _)) (h0 _)
          have hr := kill_refines T h3
          obtain ⟨T', M, g1, g2⟩ := ihk T (kill a z) (by rw [hr.1, hz]) (fun i => by
              by_cases hi : i = a
              · subst hi; simp [kill]; positivity
              · simpa [kill, Function.update_apply, hi] using hb i)
            (drop z _ a hc (by rw [ha]; exact abs_of_nonneg (by positivity)) (by
              simp [kill]; positivity) fun i hi => by simp [kill, Function.update_apply, hi])
          exact ⟨T', M.comp (kill a), hr.trans g1, g2⟩
        | succ d ihd =>
          intro T z a hz hb hc ha hd
          by_cases hex : ∃ j, z j < 0
          · obtain ⟨j, hj⟩ := hex
            have haj : a ≠ j := by
              rintro rfl; rw [ha] at hj; exact absurd hj (not_lt.2 (by positivity))
            have hbj := abs_le.1 (hb j)
            rcases le_total (T a) (T j) with hle | hle
            · obtain ⟨y, hy⟩ := hsub _ _ hle
              have hr := shear_refines T haj hy
              have hva : shear a j z a = z a + z j := by simp [shear]
              have hvi : ∀ i, i ≠ a → shear a j z i = z i := fun i hi => by
                simp [shear, Function.update_apply, hi]
              have hlt : |shear a j z a| < ((m + 1 : ℕ) : ℤ) := by
                rw [hva, ha, abs_lt]; constructor <;> linarith [hbj.1]
              obtain ⟨T', M, g1, g2⟩ := ihk _ (shear a j z) (by rw [hr.1, hz]) (fun i => by
                  by_cases hi : i = a
                  · subst hi; exact hlt.le
                  · rw [hvi i hi]; exact hb i)
                (drop z _ a hc (by rw [ha]; exact abs_of_nonneg (by positivity)) hlt.ne hvi)
              exact ⟨T', M.comp (shear a j), hr.trans g1, g2⟩
            · obtain ⟨y, hy⟩ := hsub _ _ hle
              have hr := shear_refines T haj.symm hy
              have hvj : shear j a z j = z j + z a := by simp [shear]
              have hvi : ∀ i, i ≠ j → shear j a z i = z i := fun i hi => by
                simp [shear, Function.update_apply, hi]
              have hnn : 0 ≤ shear j a z j := by rw [hvj, ha]; linarith [hbj.1]
              have hlt : |shear j a z j| < ((m + 1 : ℕ) : ℤ) := by
                rw [abs_of_nonneg hnn, hvj, ha]; linarith
              obtain ⟨T', M, g1, g2⟩ := ihd _ (shear j a z) a (by rw [hr.1, hz]) (fun i => by
                  by_cases hi : i = j
                  · subst hi; exact hlt.le
                  · rw [hvi i hi]; exact hb i)
                (le_trans (card_le_card fun i hi => by
                  have h1 := (mem_filter.1 hi).2
                  have h2 : i ≠ j := by rintro rfl; exact hlt.ne h1
                  rw [hvi i h2] at h1
                  exact mem_filter.2 ⟨mem_univ i, h1⟩) hc)
                (by rw [hvi a haj, ha])
                (Nat.lt_succ_iff.1 (lt_of_lt_of_le (card_lt_card
                  ((ssubset_iff_of_subset fun i hi => by
                    have h1 := (mem_filter.1 hi).2
                    have h2 : i ≠ j := by rintro rfl; exact absurd h1 (not_lt.2 hnn)
                    rw [hvi i h2] at h1
                    exact mem_filter.2 ⟨mem_univ i, h1⟩).2
                    ⟨j, mem_filter.2 ⟨mem_univ j, hj⟩, fun h =>
                      absurd (mem_filter.1 h).2 (not_lt.2 hnn)⟩)) hd))
              exact ⟨T', M.comp (shear j a), hr.trans g1, g2⟩
          · refine ihd T z a hz hb hc ha ?_
            have : (univ.filter fun i => z i < 0) = ∅ :=
              filter_eq_empty_iff.2 fun i _ h => hex ⟨i, h⟩
            rw [this]; exact Nat.zero_le _
      intro T z hz hb hk
      by_cases hex : ∃ a, |z a| = ((m + 1 : ℕ) : ℤ)
      · obtain ⟨a, ha⟩ := hex
        rcases (abs_eq (by positivity)).1 ha with h | h
        · exact pos _ T z a hz hb hk h le_rfl
        · obtain ⟨T', M, g1, g2⟩ := pos _ T (-z) a (by simp [ev] at hz ⊢; exact hz)
            (fun i => by simpa using hb i) (by simpa using hk) (by simp [h]) le_rfl
          exact ⟨T', M, g1, by rwa [map_neg, neg_eq_zero] at g2⟩
      · refine ihk T z hz hb ?_
        have : (univ.filter fun i => |z i| = ((m + 1 : ℕ) : ℤ)) = ∅ :=
          filter_eq_empty_iff.2 fun i _ h => hex ⟨i, h⟩
        rw [this]; exact Nat.zero_le _

theorem all_relations (R : List (ι → ℤ)) : ∀ T : ι → D, (∀ z ∈ R, ev T z = 0) →
    ∃ T' M, Refines T T' M ∧ ∀ z ∈ R, M z = 0 := by
  induction hn : R.length generalizing R with
  | zero =>
    intro T _
    have : R = [] := List.length_eq_zero_iff.1 hn
    subst this
    exact ⟨T, AddMonoidHom.id _, ⟨fun _ => rfl, fun _ h => h⟩, by simp⟩
  | succ n ih =>
    intro T hR
    obtain ⟨z, R, rfl⟩ : ∃ z R', R = z :: R' := by
      cases R with
      | nil => simp at hn
      | cons z R => exact ⟨z, R, rfl⟩
    have hz := hR z (by simp)
    obtain ⟨T1, M1, g1, g2⟩ := one_relation h0 hsub (univ.sup fun i => (z i).natAbs)
      (Fintype.card ι) T z hz (fun i => by
        rw [Int.abs_eq_natAbs]
        exact_mod_cast Finset.le_sup (f := fun i => (z i).natAbs) (mem_univ i)) (card_le_univ _)
    obtain ⟨T2, M2, g3, g4⟩ := ih (R.map M1) (by simpa using hn) T1 (by
      intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
      rw [g1.1]; exact hR v (by simp [hv]))
    refine ⟨T2, M2.comp M1, g1.trans g3, fun w hw => ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · change M2 (M1 w) = 0; rw [g2, map_zero]
    · exact g4 _ (List.mem_map.2 ⟨w, hw, rfl⟩)

/-- **Finite pieces are pieces of the natural numbers.** -/
theorem approx {u : D} (hu : 0 < u) (hmin : ∀ x : D, 0 < x → u ≤ x) (S : Finset D) :
    ∃ n : D → ℕ, n 0 = 0 ∧ n u = 1 ∧ (∀ a ∈ S, ∀ b ∈ S, a < b → n a < n b) ∧
      ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + b = c → n a + n b = n c := by
  classical
  choose! df hdf using hsub
  set S1 : Finset D := insert 0 (insert u S) with hS1
  set S2 : Finset D := S1 ∪ (S1 ×ˢ S1).image (fun p => df p.1 p.2) with hS2
  have s12 : S1 ⊆ S2 := subset_union_left
  let T : S2 → D := Subtype.val
  let E : S2 → (S2 → ℤ) := fun s => Pi.single s 1
  have evE : ∀ s : S2, ev T (E s) = of s.1 := by
    intro s
    unfold ev
    rw [Finset.sum_eq_single s]
    · simp [E, T]
    · intro b _ hb; simp [E, Pi.single_apply, hb]
    · intro h; exact absurd (mem_univ s) h
  have evadd : ∀ (T : S2 → D) (a b : S2 → ℤ), ev T (a + b) = ev T a + ev T b := by
    intro T a b; simp [ev, add_smul, Finset.sum_add_distrib]
  have evsub : ∀ (T : S2 → D) (a b : S2 → ℤ), ev T (a - b) = ev T a - ev T b := by
    intro T a b; simp [ev, sub_smul, Finset.sum_sub_distrib]
  let R : List (S2 → ℤ) := ((univ : Finset (S2 × S2 × S2)).filter
    fun p => p.1.1 + p.2.1.1 = p.2.2.1).toList.map fun p => E p.1 + E p.2.1 - E p.2.2
  obtain ⟨T', M, ⟨g1, g1'⟩, g2⟩ := all_relations h0 (fun x y h => ⟨df x y, hdf x y h⟩) R T (by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
    have hp' := (mem_filter.1 (Finset.mem_toList.1 hp)).2
    rw [evsub, evadd, evE, evE, evE, ← map_add, hp', sub_self])
  have Epos : ∀ s, 0 ≤ E s := fun s => Pi.single_nonneg.2 zero_le_one
  let w : S2 → ℕ := fun i => if T' i = 0 then 0 else 1
  let n' : S2 → ℕ := fun s => ∑ i, (M (E s) i).toNat * w i
  have val : ∀ s : S2, ∑ i, (M (E s) i).toNat • T' i = s.1 := by
    intro s
    apply of_inj
    rw [← ev_nat T' (g1' _ (Epos s)), g1, evE]
  have le : ∀ s : S2, n' s • u ≤ s.1 := by
    intro s
    rw [← val s, Finset.sum_smul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [mul_smul]
    refine nsmul_le_nsmul_right ?_ _
    by_cases h : T' i = 0
    · simp [w, h]
    · simpa [w, h] using hmin _ (lt_of_le_of_ne (h0 _) (Ne.symm h))
  have pos : ∀ s : S2, s.1 ≠ 0 → 1 ≤ n' s := by
    intro s hs
    by_contra h
    have h1 : n' s = 0 := by omega
    apply hs
    rw [← val s]
    refine Finset.sum_eq_zero fun i _ => ?_
    have h2 := (Finset.sum_eq_zero_iff.1 h1) i (mem_univ i)
    by_cases h3 : T' i = 0
    · rw [h3, smul_zero]
    · have : (M (E s) i).toNat = 0 := by simpa [w, h3] using h2
      rw [this, zero_smul]
  have add : ∀ a b c : S2, a.1 + b.1 = c.1 → n' a + n' b = n' c := by
    intro a b c h
    have h1 := g2 (E a + E b - E c) (List.mem_map.2 ⟨(a, b, c),
      Finset.mem_toList.2 (mem_filter.2 ⟨mem_univ _, h⟩), rfl⟩)
    have h2 : M (E a) + M (E b) = M (E c) := by
      rw [map_sub, map_add, sub_eq_zero] at h1; exact h1
    simp only [n']
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← h2, Pi.add_apply, Int.toNat_add (g1' _ (Epos a) i) (g1' _ (Epos b) i), add_mul]
  have m0 : (0 : D) ∈ S1 := mem_insert_self _ _
  have mu : u ∈ S1 := mem_insert_of_mem (mem_insert_self _ _)
  have mS : ∀ x ∈ S, x ∈ S1 := fun x hx => mem_insert_of_mem (mem_insert_of_mem hx)
  refine ⟨fun x => if h : x ∈ S2 then n' ⟨x, h⟩ else 0, ?_, ?_, ?_, ?_⟩
  · beta_reduce
    rw [dif_pos (s12 m0)]
    have := add ⟨0, s12 m0⟩ ⟨0, s12 m0⟩ ⟨0, s12 m0⟩ (add_zero 0)
    omega
  · beta_reduce
    rw [dif_pos (s12 mu)]
    refine le_antisymm ?_ (pos _ hu.ne')
    by_contra h
    have h1 := le ⟨u, s12 mu⟩
    have h2 : (2 : ℕ) • u ≤ n' ⟨u, s12 mu⟩ • u := nsmul_le_nsmul_left hu.le (by omega)
    rw [two_nsmul] at h2
    exact absurd (h2.trans h1) (not_le.2 (lt_add_of_pos_right u hu))
  · intro a ha b hb hab
    have hd : df a b ∈ S2 := mem_union_right _
      (mem_image.2 ⟨(a, b), mem_product.2 ⟨mS a ha, mS b hb⟩, rfl⟩)
    have h1 := hdf a b hab.le
    beta_reduce
    rw [dif_pos (s12 (mS a ha)), dif_pos (s12 (mS b hb)),
      ← add ⟨a, s12 (mS a ha)⟩ ⟨df a b, hd⟩ ⟨b, s12 (mS b hb)⟩ h1.symm]
    have := pos ⟨df a b, hd⟩ (by
      intro h2
      change df a b = 0 at h2
      rw [h2, add_zero] at h1
      exact hab.ne' h1)
    omega
  · intro a ha b hb c hc h
    beta_reduce
    rw [dif_pos (s12 (mS a ha)), dif_pos (s12 (mS b hb)), dif_pos (s12 (mS c hc))]
    exact add _ _ _ h

end

end LogicUnity.CrossRepo.RoadFoothillsSimplicial

#print axioms LogicUnity.CrossRepo.RoadFoothillsSimplicial.approx
