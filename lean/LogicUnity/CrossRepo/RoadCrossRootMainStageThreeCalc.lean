import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovProg
import LogicUnity.CrossRepo.RoadCrossRootMainMeasSumFin

/-!
# One list of minimal copies for all infinite orders, and no superfluous map

For `lanes/main/stage-3/EXPOSITION.md`. The proofs are those of the checks of audits 22 and 23.

* `minimal_same`: if a pattern with moving maps has a copy along ω, its minimal copies along every ordinal α ≥ ω are those along ω.
  `list_same`: so `minCopies` lists them for all these α. `list_empty`: the list is empty iff there is no copy along ω.
* `each_needed`: in `recover_plus` no single one of the maps x ↦ x·ω^(ω^k) can be left out. This is more than `finite_not_enough`.
-/

namespace LogicUnity.CrossRepo.MainMeasMov.Page
open Ordinal Set LogicUnity.CrossRepo.MainMeasCalc
set_option autoImplicit false
universe u w
variable {ι : Type w} {m : ℕ}

/-- A tuple of numbers as a tuple of indices below α. -/
noncomputable def up {α : Ordinal.{u}} (h : ω ≤ α) (s : Fin m → ℕ) (i : Fin m) : Iio α := ⟨s i, (natCast_lt_omega0 _).trans_le h⟩

theorem up_le {α : Ordinal.{u}} (h : ω ≤ α) {s t : Fin m → ℕ} : up h s ≤ up h t ↔ s ≤ t :=
  forall_congr' fun _ => by rw [← Subtype.coe_le_coe]; exact Nat.cast_le

/-- A copy along ω is a copy along α, and conversely for tuples of numbers. -/
theorem up_copy {α : Ordinal.{u}} (h : ω ≤ α) {G : ι → Fin m → Fin m → Prop} {s : Fin m → ℕ} :
    (StrictMono (up h s) ∧ Ext G (up h s)) ↔ StrictMono s ∧ Ext G s := by
  have st : StrictMono (up h s) ↔ StrictMono s :=
    forall₂_congr fun i j => imp_congr_right fun _ => by rw [← Subtype.coe_lt_coe]; exact Nat.cast_lt
  rw [st]
  refine and_congr_right fun hs => ?_
  rw [ext_iff (st.mpr hs), ext_nat]
  constructor
  · intro H a i j g i' j' g'
    refine ⟨hs.monotone (H a i j g).1, fun l => ?_⟩
    have := (H a i j g).2.2 i' j' g' (hs.le_iff_le.mp l)
    simp only [up] at this
    rw [← Ordinal.natCast_sub, ← Nat.cast_add] at this
    exact Nat.cast_le.mp this
  · intro H a i j g
    refine ⟨hs.le_iff_le.mp (H a i j g i j g).1, ?_, fun i' j' g' l => ?_⟩
    · exact (add_le_add_right (Ordinal.sub_le_self _ _) _).trans (nat_add_omega h _).le
    · simp only [up]
      rw [← Ordinal.natCast_sub, ← Nat.cast_add]
      exact Nat.cast_le.mpr ((H a i j g i' j' g').2 (hs.monotone l))

/-- **Below every copy along α lies a copy by numbers**, if there is a copy along ω at all. -/
theorem below {α : Ordinal.{u}} (h : ω ≤ α) {G : ι → Fin m → Fin m → Prop} (occ : ∃ s : Fin m → ℕ, StrictMono s ∧ Ext G s)
    {ρ : Fin m → Iio α} (hρ : StrictMono ρ) (E : Ext G ρ) : ∃ s : Fin m → ℕ, (StrictMono s ∧ Ext G s) ∧ up h s ≤ ρ := by
  classical
  obtain ⟨g, fix⟩ := nat_occurs_iff.mp occ
  have ex (i : Fin m) : ∃ k : ℕ, (ρ i : Ordinal.{u}) < ω → (ρ i : Ordinal.{u}) = k := by
    by_cases l : (ρ i : Ordinal.{u}) < ω
    · obtain ⟨k, hk⟩ := lt_omega0.mp l; exact ⟨k, fun _ => hk⟩
    · exact ⟨0, fun k => absurd k l⟩
  choose k hk using ex
  let B : ℕ := (∑ i, k i) + 1
  have kB (i) : k i < B := Nat.lt_succ_of_le (Finset.single_le_sum (f := k) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
  let s (i : Fin m) : ℕ := if (ρ i : Ordinal.{u}) < ω then k i else B * 2 ^ (i : ℕ)
  have sf {i} (l : (ρ i : Ordinal.{u}) < ω) : s i = k i := if_pos l
  have si {i} (l : ¬ (ρ i : Ordinal.{u}) < ω) : s i = B * 2 ^ (i : ℕ) := if_neg l
  have p2 (n : ℕ) : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have sB (i) : s i ≤ B * 2 ^ (i : ℕ) := by
    by_cases l : (ρ i : Ordinal.{u}) < ω
    · rw [sf l]; exact (kB i).le.trans (Nat.le_mul_of_pos_right _ (p2 _))
    · exact (si l).le
  have half {i j : Fin m} (l : i < j) : 2 * (B * 2 ^ (i : ℕ)) ≤ B * 2 ^ (j : ℕ) := by
    have : 2 ^ ((i : ℕ) + 1) ≤ 2 ^ (j : ℕ) := Nat.pow_le_pow_right (by norm_num) l
    calc 2 * (B * 2 ^ (i : ℕ)) = B * 2 ^ ((i : ℕ) + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ this
  have pos : 0 < B := Nat.succ_pos _
  have hs : StrictMono s := by
    intro i j l
    have r : (ρ i : Ordinal.{u}) < ρ j := hρ l
    by_cases b : (ρ j : Ordinal.{u}) < ω
    · have a := r.trans b
      rw [sf a, sf b]
      rw [hk i a, hk j b] at r
      exact Nat.cast_lt.mp r
    · rw [si b]
      have := half l; have := sB i
      have : 0 < B * 2 ^ (i : ℕ) := Nat.mul_pos pos (p2 _)
      omega
  refine ⟨s, ⟨hs, ext_nat.mpr fun a i j e i' j' e' => ⟨hs.monotone (g a i j e).1, fun l => ?_⟩⟩, fun i => ?_⟩
  · have l0 := hs.le_iff_le.mp l
    clear l
    rcases l0.lt_or_eq with l | rfl
    · have lj := ((g a i j e).2 i' j' e').mp l
      by_cases b : (ρ j' : Ordinal.{u}) < ω
      · have H := ((ext_iff hρ).mp E a i j e).2.2 i' j' e' l.le
        have fi' : (ρ i' : Ordinal.{u}) < ω := lt_of_le_of_lt (hρ.monotone (g a i' j' e').1) b
        have fi : (ρ i : Ordinal.{u}) < ω := lt_of_le_of_lt (hρ.monotone l.le) fi'
        have fj : (ρ j : Ordinal.{u}) < ω := lt_of_le_of_lt (hρ.monotone lj.le) b
        rw [hk _ b, hk _ fi', hk _ fi, hk _ fj, ← Ordinal.natCast_sub, ← Nat.cast_add] at H
        simp only [sf b, sf fi', sf fi, sf fj]
        exact Nat.cast_le.mp H
      · rcases (g a i' j' e').1.lt_or_eq with l' | rfl
        · simp only []
          rw [si b]
          let t := max i' j
          have lt : t < j' := max_lt l' lj
          have h1 : s i' ≤ B * 2 ^ (t : ℕ) := (hs.monotone (le_max_left i' j)).trans (sB t)
          have h2 : s j ≤ B * 2 ^ (t : ℕ) := (hs.monotone (le_max_right i' j)).trans (sB t)
          have := half lt
          omega
        · obtain rfl := fix a i j i' e e' l
          have := hs l
          simp only []
          omega
    · have : j = j' := le_antisymm (not_lt.mp fun c => lt_irrefl _ (((g a i j' e').2 i j e).mpr c))
        (not_lt.mp fun c => lt_irrefl _ (((g a i j e).2 i j' e').mpr c))
      subst this
      simp
  · rw [← Subtype.coe_le_coe]
    change ((s i : ℕ) : Ordinal.{u}) ≤ ρ i
    by_cases l : (ρ i : Ordinal.{u}) < ω
    · rw [sf l, ← hk i l]
    · exact (natCast_lt_omega0 _).le.trans (not_lt.mp l)

/-- **The minimal copies do not depend on the index order**: for a pattern with a copy along ω, the minimal copies along every α ≥ ω are those along ω. -/
theorem minimal_same {α : Ordinal.{u}} (h : ω ≤ α) {G : ι → Fin m → Fin m → Prop} (occ : ∃ s : Fin m → ℕ, StrictMono s ∧ Ext G s)
    (ρ : Fin m → Iio α) : Minimal (fun ρ => StrictMono ρ ∧ Ext G ρ) ρ ↔
      ∃ s : Fin m → ℕ, ρ = up h s ∧ Minimal (fun s : Fin m → ℕ => StrictMono s ∧ Ext G s) s := by
  constructor
  · intro M
    obtain ⟨s, c, le⟩ := below h occ M.prop.1 M.prop.2
    have e : ρ = up h s := le_antisymm (M.le_of_le ((up_copy h).mpr c) le) le
    refine ⟨s, e, c, fun t ct l => ?_⟩
    have := M.le_of_le ((up_copy h).mpr ct) (e ▸ (up_le h).mpr l)
    rw [e] at this
    exact (up_le h).mp this
  · rintro ⟨s, rfl, M⟩
    refine ⟨(up_copy h).mpr M.prop, fun ρ' c l => ?_⟩
    obtain ⟨t, ct, lt⟩ := below h occ c.1 c.2
    exact ((up_le h).mpr (M.le_of_le ct ((up_le h).mp (lt.trans l)))).trans lt

/-- So `minCopies` lists all minimal copies along every α ≥ ω, for patterns that occur along ω. -/
theorem list_same {α : Ordinal.{u}} (h : ω ≤ α) (D : Data) (occ : Occurs D) (ρ : Fin D.1 → Iio α) :
    Minimal (fun ρ => StrictMono ρ ∧ Ext (rel D) ρ) ρ ↔ ∃ s : Fin D.1 → ℕ, ρ = up h s ∧ List.ofFn s ∈ minCopies D := by
  rw [minimal_same h ((occurs_iff_copy D).mp occ)]
  refine exists_congr fun s => and_congr_right fun _ => ⟨fun M => (minCopies_iff D _).mpr ⟨s, rfl, M⟩, fun H => ?_⟩
  obtain ⟨t, e, M⟩ := (minCopies_iff D _).mp H
  rwa [List.ofFn_injective e]

/-- The list is empty exactly if there is no copy along ω. -/
theorem list_empty (D : Data) : minCopies D = [] ↔ ¬ Occurs D := by
  rw [occurs_iff_copy]
  constructor
  · rintro e ⟨ρ, hρ, E⟩
    obtain ⟨ρ', -, H⟩ := minCopies_below D ρ hρ E
    rw [e] at H; exact List.not_mem_nil H
  · intro no
    refine List.eq_nil_iff_forall_not_mem.mpr fun v hv => ?_
    obtain ⟨ρ, -, M⟩ := (minCopies_iff D v).mp hv
    exact no ⟨ρ, M.prop⟩

end LogicUnity.CrossRepo.MainMeasMov.Page

namespace LogicUnity.CrossRepo.MainMeasSum.Page
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val norm norm_dec norm_cons ltL ltL_cons ltL_nil_right ltL_nil_cons Nm nf nlt ren)
set_option autoImplicit false
universe u v
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I]

/-- k is written twice. -/
def dup (k : ℕ) : List ℕ → List ℕ
  | [] => []
  | j :: l => if j = k then k :: k :: dup k l else j :: dup k l

theorem dup_append (k : ℕ) : ∀ l l' : List ℕ, dup k (l ++ l') = dup k l ++ dup k l'
  | [], _ => rfl
  | j :: l, l' => by rw [List.cons_append, dup, dup, dup_append k l l']; split <;> rfl

theorem norm_dup (k : ℕ) : ∀ l : List ℕ, norm (dup k l) = dup k (norm l)
  | [] => rfl
  | j :: l => by
    have hd (L : List ℕ) : (dup k L).head? = L.head? := by
      cases L with
      | nil => rfl
      | cons b L => rw [dup]; split <;> simp_all
    have pt (a : ℕ) (L : List ℕ) : MainMeasCalc.put a L = if a < L.head?.getD 0 then L else a :: L := rfl
    rw [norm_cons, dup]
    split
    · next e =>
      subst e
      rw [norm_cons, norm_cons, norm_dup j l, pt, pt, pt, hd]
      by_cases c : j < (norm l).head?.getD 0
      · simp [c, hd]
      · simp [c, dup]
    · next e =>
      rw [norm_cons, norm_dup k l, pt, pt, hd]
      by_cases c : j < (norm l).head?.getD 0
      · simp [c]
      · simp [c, dup, e]

theorem ltL_dup (k : ℕ) : ∀ l l' : List ℕ, ltL (dup k l) (dup k l') = ltL l l'
  | l, [] => by rw [dup, ltL_nil_right, ltL_nil_right]
  | [], b :: l' => by rw [dup, dup, ltL_nil_cons]; split <;> rw [ltL_nil_cons]
  | a :: l, b :: l' => by
    rw [Bool.eq_iff_iff, dup, dup]
    split <;> split <;> simp only [ltL_cons, ltL_dup k l l'] <;> (try subst_vars) <;> (try simp_all) <;> (try omega)

/-- The map of the terms. -/
def dbl (k : ℕ) (t : Nm I) : Nm I := (t.1, dup k t.2)

theorem dbl_nlt (k : ℕ) (a b : Nm I) : nlt (dbl k a) (dbl k b) = nlt a b := by
  obtain ⟨_ | i, l⟩ := a <;> obtain ⟨_ | j, l'⟩ := b <;> simp [dbl, nlt, norm_dup, ltL_dup]

/-- **No single map `imul k` can be left out**, even with the order and all seeds fixed. -/
theorem each_needed (I : Type v) [LinearOrder I] (k : ℕ) : ∃ g : (plus r h).Iter I → (plus r h).Iter I,
    StrictMono g ∧ (∀ p q, g (iadd r h p q) = iadd r h (g p) (g q)) ∧
    (∀ j, j ≠ k → ∀ p, g (imul r h j p) = imul r h j (g p)) ∧ g (pt r h [(none, [])]) = pt r h [(none, [])] ∧
    (∀ i, g ((plus r h).seed i) = (plus r h).seed i) ∧ (∀ p, Closed r h p → Closed r h (g p)) ∧
    ∀ (σ : I → I) (hσ : StrictMono σ), g ≠ (plus r h).ext hσ := by
  have T := tmap_pt r h (dbl_nlt (I := I) k)
  refine ⟨tmap r h (dbl k), tmap_strict r h (dbl_nlt k), tmap_add r h (dbl_nlt k), fun j hj => ?_, T _,
    fun i => ?_, fun p c => ?_, ?_⟩
  · refine tmap_mul_at r h (dbl_nlt k) j fun o l => ?_
    simp [dbl, dup_append, dup, hj]
  · rw [← pt_seed, T]; rfl
  · rcases closed_cases r h c with rfl | ⟨o, rfl⟩
    · rw [T]; exact c
    · rw [T]; exact c
  · intro σ hσ e
    have e := congrFun e (pt r h [(none, [k])])
    rw [T, ext_name] at e
    have e := (pt_eq_iff r h _ _).mp e
    have e : [((none, norm (dup k [k])) : Nm I)] = [(none, norm [k])] := e
    rw [norm_dup] at e
    simp [MainMeasCalc.norm, MainMeasCalc.put, dup] at e

end LogicUnity.CrossRepo.MainMeasSum.Page
