import LogicUnity.CrossRepo.RoadmapTriples
import LogicUnity.CrossRepo.SubtleOmegaMeasurable

/-!
# Iterated Normal-Measure Seeds Form a `T`-Clique & Named Subset Tests (`TRIPLES`)

For any well-order `(Ω, <)` carrying a `SubtleOmega.NormalMeasure Ω`:
1. We construct the finite-support iterated ultrapower `IterUlt M` (the direct limit of
   the finite iterated ultrapowers `Ult_n(Ω, U)` via iterated product measures `prodMem M n`),
   and prove `LinearOrder (IterUlt M)` and `WellFoundedLT (IterUlt M)` (from countable
   completeness of `M`).
2. We prove `Ω`-completeness (`bounded_const`, `prodMem_bounded_const`) and Fodor's lemma
   (`fodor`) from `M.diag`, yielding normality: every element `α < seed i` has a
   representative depending only on coordinates `< i` (`exists_arity_le_of_lt_seed`).
3. We prove Łoś's theorem for `RecursiveTriples.T` (`T_ult_iff_T`) using
   `RecursiveTriples.unique` and countable completeness.
4. We prove the consecutive window theorem `seed_window : T (seed i) (seed (i+1)) (seed (i+2))`
   and deduce via `RoadmapTriples.windows` that the seeds form a full `T`-clique
   (`seed_clique : ∀ i j k, i < j → j < k → T (seed i) (seed j) (seed k)`).
5. We construct the functorial slot-shift factor maps `shift M φ hφ : IterUlt M → IterUlt M`
   (preserving `<`, `T`, and `MemLift A`, fixing `< seed i` when `φ` fixes `< i`, and
   satisfying `shift_id` and `shift_comp`).
6. We show that the pure `T`-table on the seeds is measure-blind (`seed_table_measure_blind`),
   while the lifted unary subset predicate `MemLift M A` detects `A ∈ M.U` at every seed
   (`memLift_seed`), separates any two distinct normal measures (`exists_separating_subset_test`),
   and is preserved by the finite `T`-responders (`seed_window_preserves_memLift`).
-/

namespace LogicUnity.CrossRepo.TriplesMeasureSeeds

open LogicUnity.CrossRepo.ReflectionCertificates.RecursiveTriples
open LogicUnity.CrossRepo.SubtleOmega

universe u

section NormalMeasureProps

variable {Ω : Type u} [LinearOrder Ω]

theorem nonempty_of_normalMeasure (M : NormalMeasure Ω) : Nonempty Ω :=
  let ⟨x, _⟩ := M.U.nonempty_of_mem Filter.univ_mem
  ⟨x⟩

/-- Fodor's lemma (pressing-down lemma) for a `NormalMeasure`: every regressive function
    is constant on a measure-one set. -/
theorem fodor (M : NormalMeasure Ω) {f : Ω → Ω} (h : {x | f x < x} ∈ M.U) :
    ∃ c : Ω, {x | f x = c} ∈ M.U := by
  by_contra hno
  push Not at hno
  have hcompl : ∀ c : Ω, {x | f x ≠ c} ∈ M.U := fun c =>
    Ultrafilter.compl_mem_iff_notMem.mpr (hno c)
  have hdiag := M.diag (fun c => {x | f x ≠ c}) hcompl
  obtain ⟨x, hfx, hx⟩ := M.U.nonempty_of_mem (M.U.inter_mem h hdiag)
  exact hx (f x) hfx rfl

/-- Every `NormalMeasure` is `Ω`-complete: any function bounded below `a` a.e. is constant
    below `a` a.e. -/
theorem bounded_const (M : NormalMeasure Ω) {f : Ω → Ω} {a : Ω}
    (h : {x | f x < a} ∈ M.U) : ∃ c < a, {x | f x = c} ∈ M.U := by
  have hreg : {x | f x < x} ∈ M.U :=
    Filter.mem_of_superset (M.U.inter_mem h (M.tail a)) (fun _ hx => hx.1.trans hx.2)
  obtain ⟨c, hc⟩ := fodor M hreg
  obtain ⟨x, hxc, hxa⟩ := M.U.nonempty_of_mem (M.U.inter_mem hc h)
  exact ⟨c, hxc ▸ hxa, hc⟩

/-- Countable completeness implies every `ℕ`-valued function is constant a.e. -/
theorem nat_const (M : NormalMeasure Ω) (g : Ω → ℕ) :
    ∃ k : ℕ, {x | g x = k} ∈ M.U := by
  by_contra hno
  push Not at hno
  have hcompl : ∀ k : ℕ, {x | g x ≠ k} ∈ M.U := fun k =>
    Ultrafilter.compl_mem_iff_notMem.mpr (hno k)
  obtain ⟨x, hx⟩ := M.U.nonempty_of_mem (M.countable _ hcompl)
  exact Set.mem_iInter.mp hx (g x) rfl

end NormalMeasureProps

section ProdMeasure

variable {Ω : Type u} [LinearOrder Ω]

/-- Iterated product measure `U^n` on `Fin n → Ω`, integrating from coordinate `0` outward
    so that `xs 0 < xs 1 < ... < xs (n - 1)` holds `prodMem M n`-a.e. -/
def prodMem (M : NormalMeasure Ω) : ∀ (n : ℕ), Set (Fin n → Ω) → Prop
  | 0, S => Fin.elim0 ∈ S
  | n + 1, S => {x : Ω | prodMem M n {xs : Fin n → Ω | Fin.cons x xs ∈ S}} ∈ M.U

theorem prodMem_univ (M : NormalMeasure Ω) : ∀ n : ℕ, prodMem M n Set.univ
  | 0 => trivial
  | n + 1 => by
      change {x : Ω | prodMem M n Set.univ} ∈ M.U
      have h : {x : Ω | prodMem M n Set.univ} = Set.univ := by
        ext _; simp [prodMem_univ M n]
      rw [h]
      exact Filter.univ_mem

theorem prodMem_empty (M : NormalMeasure Ω) : ∀ n : ℕ, ¬ prodMem M n ∅
  | 0 => Set.notMem_empty _
  | n + 1 => by
      change {x : Ω | prodMem M n ∅} ∉ M.U
      have h : {x : Ω | prodMem M n ∅} = ∅ := by
        ext _; simp [prodMem_empty M n]
      rw [h]
      exact M.U.empty_notMem

theorem prodMem_mono (M : NormalMeasure Ω) : ∀ {n : ℕ} {S T : Set (Fin n → Ω)},
    S ⊆ T → prodMem M n S → prodMem M n T
  | 0, _, _, hST, hS => hST hS
  | _ + 1, _, _, hST, hS =>
      Filter.mem_of_superset hS (fun _ hx => prodMem_mono M (fun _ hxs => hST hxs) hx)

theorem prodMem_inter (M : NormalMeasure Ω) : ∀ {n : ℕ} {S T : Set (Fin n → Ω)},
    prodMem M n S → prodMem M n T → prodMem M n (S ∩ T)
  | 0, _, _, hS, hT => ⟨hS, hT⟩
  | _ + 1, _, _, hS, hT =>
      Filter.mem_of_superset (M.U.inter_mem hS hT)
        (fun _ hx => prodMem_inter M hx.1 hx.2)

theorem prodMem_compl_iff (M : NormalMeasure Ω) : ∀ {n : ℕ} {S : Set (Fin n → Ω)},
    prodMem M n Sᶜ ↔ ¬ prodMem M n S
  | 0, _ => Iff.rfl
  | n + 1, S => by
      change {x : Ω | prodMem M n {xs | Fin.cons x xs ∈ Sᶜ}} ∈ M.U ↔
        {x : Ω | prodMem M n {xs | Fin.cons x xs ∈ S}} ∉ M.U
      have heq : {x : Ω | prodMem M n {xs | Fin.cons x xs ∈ Sᶜ}} =
          ({x : Ω | prodMem M n {xs | Fin.cons x xs ∈ S}})ᶜ := by
        ext x
        exact prodMem_compl_iff M
      rw [heq]
      exact Ultrafilter.compl_mem_iff_notMem

theorem prodMem_nonempty (M : NormalMeasure Ω) : ∀ {n : ℕ} {S : Set (Fin n → Ω)},
    prodMem M n S → S.Nonempty
  | 0, _, hS => ⟨Fin.elim0, hS⟩
  | _ + 1, _, hS =>
      let ⟨x, hx⟩ := M.U.nonempty_of_mem hS
      let ⟨xs, hxs⟩ := prodMem_nonempty M hx
      ⟨Fin.cons x xs, hxs⟩

theorem prodMem_iInter_nat (M : NormalMeasure Ω) : ∀ {n : ℕ} {S : ℕ → Set (Fin n → Ω)},
    (∀ k, prodMem M n (S k)) → prodMem M n (⋂ k, S k)
  | 0, _, hS => Set.mem_iInter.mpr hS
  | n + 1, S, hS => by
      have hcap : (⋂ k, {x : Ω | prodMem M n {xs | Fin.cons x xs ∈ S k}}) ∈ M.U :=
        M.countable _ hS
      refine Filter.mem_of_superset hcap (fun x hx => ?_)
      have hxk : ∀ k, prodMem M n {xs | Fin.cons x xs ∈ S k} := Set.mem_iInter.mp hx
      have hi := prodMem_iInter_nat M hxk
      exact prodMem_mono M (fun _ hxs => Set.mem_iInter.mpr (fun k => Set.mem_iInter.mp hxs k)) hi

theorem prodMem_biInter_finset (M : NormalMeasure Ω) {ι : Type*} {n : ℕ}
    (I : Finset ι) {S : ι → Set (Fin n → Ω)} (hS : ∀ i ∈ I, prodMem M n (S i)) :
    prodMem M n {xs | ∀ i ∈ I, xs ∈ S i} := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    exact prodMem_mono M (by intro _ _; simp) (prodMem_univ M n)
  | @insert a I _ ih =>
    have h1 := hS a (Finset.mem_insert_self a I)
    have h2 := ih (fun i hi => hS i (Finset.mem_insert_of_mem hi))
    refine prodMem_mono M (fun _ hxs i hi => ?_) (prodMem_inter M h1 h2)
    rcases Finset.mem_insert.mp hi with rfl | hi
    · exact hxs.1
    · exact hxs.2 i hi

theorem prodMem_nat_const (M : NormalMeasure Ω) {n : ℕ} (g : (Fin n → Ω) → ℕ) :
    ∃ k : ℕ, prodMem M n {xs | g xs = k} := by
  by_contra hno
  push Not at hno
  have hcompl : ∀ k : ℕ, prodMem M n {xs | g xs ≠ k} := fun k =>
    (prodMem_compl_iff M).mpr (hno k)
  obtain ⟨xs, hxs⟩ := prodMem_nonempty M (prodMem_iInter_nat M hcompl)
  exact Set.mem_iInter.mp hxs (g xs) rfl

theorem prodMem_const_iff (M : NormalMeasure Ω) {n : ℕ} (P : Prop) :
    prodMem M n (fun _ => P) ↔ P := by
  by_cases hP : P
  · constructor
    · intro _; exact hP
    · intro _; exact prodMem_mono M (fun _ _ => hP) (prodMem_univ M n)
  · constructor
    · intro h
      have : prodMem M n ∅ := prodMem_mono M (fun _ hx => (hP hx).elim) h
      exact (prodMem_empty M n this).elim
    · intro h; exact (hP h).elim

/-- Pullback of `prodMem` along any strictly increasing coordinate selection `φ : Fin m → Fin n`. -/
theorem prodMem_preimage_strictMono (M : NormalMeasure Ω) :
    ∀ {n m : ℕ} {φ : Fin m → Fin n} (_hφ : StrictMono φ) {S : Set (Fin m → Ω)},
      prodMem M n {xs | xs ∘ φ ∈ S} ↔ prodMem M m S
  | 0, 0, φ, _, S => by
      have heq : (Fin.elim0 : Fin 0 → Ω) ∘ φ = Fin.elim0 := funext fun i => i.elim0
      simp [prodMem, heq]
  | 0, _ + 1, φ, _, _ => (φ 0).elim0
  | n + 1, 0, φ, _, S => by
      have heq : ∀ xs : Fin (n + 1) → Ω, xs ∘ φ = Fin.elim0 := fun _ => funext fun i => i.elim0
      change prodMem M (n + 1) {xs | xs ∘ φ ∈ S} ↔ Fin.elim0 ∈ S
      have hset : {xs : Fin (n + 1) → Ω | xs ∘ φ ∈ S} = (fun _ => (Fin.elim0 ∈ S)) := by
        ext xs
        change xs ∘ φ ∈ S ↔ Fin.elim0 ∈ S
        rw [heq xs]
      rw [hset]
      exact prodMem_const_iff M (Fin.elim0 ∈ S)
  | n + 1, m + 1, φ, hφ, S => by
      by_cases h0 : φ 0 = 0
      · have hpos : ∀ i : Fin m, φ i.succ ≠ 0 := fun i hi =>
          ne_of_gt (h0 ▸ hφ (Fin.succ_pos i)) hi
        let ψ : Fin m → Fin n := fun i => (φ i.succ).pred (hpos i)
        have hψ : StrictMono ψ := fun i j hij => by
          have := hφ (Fin.succ_lt_succ_iff.mpr hij)
          rwa [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
        have hcomp : ∀ (x : Ω) (xs : Fin n → Ω),
            Fin.cons x xs ∘ φ = Fin.cons x (xs ∘ ψ) := by
          intro x xs
          funext j
          refine Fin.cases ?_ ?_ j
          · simp [Function.comp, h0]
          · intro i
            simp only [Function.comp, Fin.cons_succ]
            have hsucc : φ i.succ = (ψ i).succ := (Fin.succ_pred (φ i.succ) (hpos i)).symm
            rw [hsucc, Fin.cons_succ]
        change {x : Ω | prodMem M n {xs | Fin.cons x xs ∘ φ ∈ S}} ∈ M.U ↔
          {x : Ω | prodMem M m {zs | Fin.cons x zs ∈ S}} ∈ M.U
        have hset : {x : Ω | prodMem M n {xs | Fin.cons x xs ∘ φ ∈ S}} =
            {x : Ω | prodMem M m {zs | Fin.cons x zs ∈ S}} := by
          ext x
          simp only [Set.mem_setOf_eq, hcomp]
          exact prodMem_preimage_strictMono M hψ (S := {zs | Fin.cons x zs ∈ S})
        rw [hset]
      · have hpos : ∀ i : Fin (m + 1), φ i ≠ 0 := fun i hi => by
          rcases eq_or_lt_of_le (Fin.zero_le i) with rfl | hlt
          · exact h0 hi
          · exact ne_of_gt (lt_of_le_of_lt (Fin.zero_le (φ 0)) (hφ hlt)) hi
        let ψ : Fin (m + 1) → Fin n := fun i => (φ i).pred (hpos i)
        have hψ : StrictMono ψ := fun i j hij => by
          have := hφ hij
          rwa [← Fin.succ_lt_succ_iff, Fin.succ_pred, Fin.succ_pred]
        have hcomp : ∀ (x : Ω) (xs : Fin n → Ω),
            Fin.cons x xs ∘ φ = xs ∘ ψ := by
          intro x xs
          funext i
          simp only [Function.comp]
          have hsucc : φ i = (ψ i).succ := (Fin.succ_pred (φ i) (hpos i)).symm
          rw [hsucc, Fin.cons_succ]
        change {x : Ω | prodMem M n {xs | Fin.cons x xs ∘ φ ∈ S}} ∈ M.U ↔ prodMem M (m + 1) S
        have hset : {x : Ω | prodMem M n {xs | Fin.cons x xs ∘ φ ∈ S}} =
            (fun _ : Ω => prodMem M (m + 1) S) := by
          ext x
          simp only [Set.mem_setOf_eq, hcomp]
          exact prodMem_preimage_strictMono M hψ (S := S)
        rw [hset]
        by_cases hS : prodMem M (m + 1) S
        · have hu : (fun _ : Ω => prodMem M (m + 1) S) = Set.univ := by
            ext _; exact ⟨fun _ => trivial, fun _ => hS⟩
          rw [hu]; exact ⟨fun _ => hS, fun _ => Filter.univ_mem⟩
        · have he : (fun _ : Ω => prodMem M (m + 1) S) = (∅ : Set Ω) := by
            ext _; exact ⟨fun h => (hS h).elim, fun h => h.elim⟩
          rw [he]; exact ⟨fun h => (M.U.empty_notMem h).elim, fun h => (hS h).elim⟩

/-- `Ω`-completeness for `prodMem M m`: any function bounded below `a` a.e. is constant below `a` a.e. -/
theorem prodMem_bounded_const (M : NormalMeasure Ω) :
    ∀ {m : ℕ} {f : (Fin m → Ω) → Ω} {a : Ω},
      prodMem M m {xs | f xs < a} → ∃ c < a, prodMem M m {xs | f xs = c}
  | 0, f, _, h => ⟨f Fin.elim0, h, rfl⟩
  | m + 1, f, a, h => by
      classical
      let P (x : Ω) : Prop := prodMem M m {xs | f (Fin.cons x xs) < a}
      let c : Ω → Ω := fun x =>
        if hx : P x then (prodMem_bounded_const M hx).choose else a
      have hc_lt : {x : Ω | c x < a} ∈ M.U := by
        refine Filter.mem_of_superset h (fun x hx => ?_)
        have hPx : P x := hx
        change c x < a
        dsimp only [c]
        rw [dif_pos hPx]
        exact (prodMem_bounded_const M hPx).choose_spec.1
      obtain ⟨c₀, hc₀_lt, hc₀_mem⟩ := bounded_const M hc_lt
      refine ⟨c₀, hc₀_lt, ?_⟩
      refine Filter.mem_of_superset (M.U.inter_mem h hc₀_mem) (fun x hx => ?_)
      have hPx : P x := hx.1
      have hspec := (prodMem_bounded_const M hPx).choose_spec.2
      have hceq : (prodMem_bounded_const M hPx).choose = c₀ := by
        have hxc : c x = c₀ := hx.2
        dsimp only [c] at hxc
        rwa [dif_pos hPx] at hxc
      rwa [hceq] at hspec

/-- Strictly increasing tuples have measure 1 in `prodMem M n`. -/
theorem prodMem_strictMono (M : NormalMeasure Ω) :
    ∀ n : ℕ, prodMem M n {xs : Fin n → Ω | StrictMono xs}
  | 0 => fun i => i.elim0
  | n + 1 => by
      have hall : ∀ x : Ω, prodMem M n {xs : Fin n → Ω | ∀ i : Fin n, x < xs i} := by
        intro x
        have h1 : ∀ i : Fin n, prodMem M n {xs : Fin n → Ω | x < xs i} := by
          intro i
          let φ : Fin 1 → Fin n := fun _ => i
          have hφ : StrictMono φ := fun a b hab => by
            have ha := Fin.eq_zero a
            have hb := Fin.eq_zero b
            omega
          have htail : prodMem M 1 {ys : Fin 1 → Ω | x < ys 0} := by
            change {y : Ω | x < y} ∈ M.U
            exact M.tail x
          exact (prodMem_preimage_strictMono M hφ (S := {ys | x < ys 0})).mpr htail
        have hbi := prodMem_biInter_finset M (Finset.univ : Finset (Fin n)) (fun i _ => h1 i)
        exact prodMem_mono M (fun _ (hxs : ∀ i ∈ (Finset.univ : Finset (Fin n)), _) i =>
          hxs i (Finset.mem_univ i)) hbi
      refine Filter.mem_of_superset Filter.univ_mem (fun x _ => ?_)
      refine prodMem_mono M ?_ (prodMem_inter M (hall x) (prodMem_strictMono M n))
      intro xs ⟨hgt, hmono⟩ i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact (lt_irrefl _ hij).elim
        | succ j' => exact hgt j'
      | succ i' =>
        induction j using Fin.cases with
        | zero => exact (Fin.not_lt_zero _ hij).elim
        | succ j' => exact hmono (Fin.succ_lt_succ_iff.mp hij)

end ProdMeasure

section IterUltDef

variable {Ω : Type u} [LinearOrder Ω]

/-- A finite-support function representing an element of the `ω`-th iterated ultrapower. -/
structure PreUlt (Ω : Type u) where
  arity : ℕ
  fn : (Fin arity → Ω) → Ω

def liftFn {m n : ℕ} (h : m ≤ n) (f : (Fin m → Ω) → Ω) (xs : Fin n → Ω) : Ω :=
  f (xs ∘ Fin.castLE h)

theorem prodMem_lift_iff (M : NormalMeasure Ω) {m n : ℕ} (h : m ≤ n) {S : Set (Fin m → Ω)} :
    prodMem M n {xs | xs ∘ Fin.castLE h ∈ S} ↔ prodMem M m S :=
  prodMem_preimage_strictMono M (φ := Fin.castLE h) (fun _ _ hij => hij)

def PreUlt.equiv (M : NormalMeasure Ω) (a b : PreUlt Ω) : Prop :=
  prodMem M (max a.arity b.arity)
    {xs | liftFn (le_max_left _ _) a.fn xs = liftFn (le_max_right _ _) b.fn xs}

theorem PreUlt.equiv_iff_at (M : NormalMeasure Ω) (a b : PreUlt Ω) {N : ℕ}
    (ha : a.arity ≤ N) (hb : b.arity ≤ N) :
    PreUlt.equiv M a b ↔ prodMem M N {xs | liftFn ha a.fn xs = liftFn hb b.fn xs} := by
  have hmax : max a.arity b.arity ≤ N := max_le ha hb
  rw [PreUlt.equiv, ← prodMem_lift_iff M hmax]
  rfl

def PreUlt.lt (M : NormalMeasure Ω) (a b : PreUlt Ω) : Prop :=
  prodMem M (max a.arity b.arity)
    {xs | liftFn (le_max_left _ _) a.fn xs < liftFn (le_max_right _ _) b.fn xs}

theorem PreUlt.lt_iff_at (M : NormalMeasure Ω) (a b : PreUlt Ω) {N : ℕ}
    (ha : a.arity ≤ N) (hb : b.arity ≤ N) :
    PreUlt.lt M a b ↔ prodMem M N {xs | liftFn ha a.fn xs < liftFn hb b.fn xs} := by
  have hmax : max a.arity b.arity ≤ N := max_le ha hb
  rw [PreUlt.lt, ← prodMem_lift_iff M hmax]
  rfl

def preUltSetoid (M : NormalMeasure Ω) : Setoid (PreUlt Ω) where
  r := PreUlt.equiv M
  iseqv := {
    refl := fun a => by
      rw [PreUlt.equiv_iff_at M a a le_rfl le_rfl]
      exact prodMem_mono M (fun _ _ => rfl) (prodMem_univ M a.arity)
    symm := fun {a b} h => by
      rw [PreUlt.equiv_iff_at M b a (le_max_right _ _) (le_max_left _ _)]
      exact prodMem_mono M (fun _ hx => hx.symm) h
    trans := fun {a b c} hab hbc => by
      let N := max a.arity (max b.arity c.arity)
      have ha : a.arity ≤ N := le_max_left _ _
      have hb : b.arity ≤ N := (le_max_left _ _).trans (le_max_right _ _)
      have hc : c.arity ≤ N := (le_max_right _ _).trans (le_max_right _ _)
      rw [PreUlt.equiv_iff_at M a c ha hc]
      have h1 := (PreUlt.equiv_iff_at M a b ha hb).mp hab
      have h2 := (PreUlt.equiv_iff_at M b c hb hc).mp hbc
      exact prodMem_mono M (fun _ hx => hx.1.trans hx.2) (prodMem_inter M h1 h2)
  }

/-- The finite-support `ω`-th iterated ultrapower of `(Ω, <)` by `M`. -/
abbrev IterUlt (M : NormalMeasure Ω) : Type u := Quotient (preUltSetoid M)

def IterUlt.mk {M : NormalMeasure Ω} (a : PreUlt Ω) : IterUlt M :=
  Quotient.mk (preUltSetoid M) a

def IterUlt.lt {M : NormalMeasure Ω} : IterUlt M → IterUlt M → Prop :=
  Quotient.lift₂ (PreUlt.lt M) (by
    intro a₁ b₁ a₂ b₂ ha hb
    let N := max (max a₁.arity b₁.arity) (max a₂.arity b₂.arity)
    have ha₁ : a₁.arity ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hb₁ : b₁.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have ha₂ : a₂.arity ≤ N := (le_max_left _ _).trans (le_max_right _ _)
    have hb₂ : b₂.arity ≤ N := (le_max_right _ _).trans (le_max_right _ _)
    have hha := (PreUlt.equiv_iff_at M a₁ a₂ ha₁ ha₂).mp ha
    have hhb := (PreUlt.equiv_iff_at M b₁ b₂ hb₁ hb₂).mp hb
    rw [PreUlt.lt_iff_at M a₁ b₁ ha₁ hb₁, PreUlt.lt_iff_at M a₂ b₂ ha₂ hb₂]
    exact propext ⟨
      fun h => prodMem_mono M (fun _ hx => by
          change liftFn ha₂ a₂.fn _ < liftFn hb₂ b₂.fn _
          rw [← hx.2.1, ← hx.2.2]; exact hx.1)
        (prodMem_inter M h (prodMem_inter M hha hhb)),
      fun h => prodMem_mono M (fun _ hx => by
          change liftFn ha₁ a₁.fn _ < liftFn hb₁ b₁.fn _
          rw [hx.2.1, hx.2.2]; exact hx.1)
        (prodMem_inter M h (prodMem_inter M hha hhb))⟩)

instance (M : NormalMeasure Ω) : LT (IterUlt M) := ⟨IterUlt.lt⟩

instance (M : NormalMeasure Ω) : LE (IterUlt M) := ⟨fun x y => x < y ∨ x = y⟩

theorem IterUlt.mk_lt_iff {M : NormalMeasure Ω} (a b : PreUlt Ω) :
    IterUlt.mk (M := M) a < IterUlt.mk (M := M) b ↔ PreUlt.lt M a b := Iff.rfl

theorem IterUlt.mk_eq_iff {M : NormalMeasure Ω} (a b : PreUlt Ω) :
    IterUlt.mk (M := M) a = IterUlt.mk (M := M) b ↔ PreUlt.equiv M a b :=
  Quotient.eq (r := preUltSetoid M)

theorem IterUlt.lt_irrefl {M : NormalMeasure Ω} (x : IterUlt M) : ¬ x < x := by
  refine Quotient.inductionOn x (fun a h => ?_)
  have h' : prodMem M a.arity {xs | liftFn le_rfl a.fn xs < liftFn le_rfl a.fn xs} :=
    (PreUlt.lt_iff_at M a a le_rfl le_rfl).mp h
  obtain ⟨xs, hxs⟩ := prodMem_nonempty M h'
  exact _root_.lt_irrefl (liftFn le_rfl a.fn xs) hxs

theorem IterUlt.lt_trans {M : NormalMeasure Ω} {x y z : IterUlt M}
    (hxy : x < y) (hyz : y < z) : x < z := by
  refine Quotient.inductionOn₃ x y z (fun a b c hxy hyz => ?_) hxy hyz
  let N := max a.arity (max b.arity c.arity)
  have ha : a.arity ≤ N := le_max_left _ _
  have hb : b.arity ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have hc : c.arity ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  change PreUlt.lt M a c
  rw [PreUlt.lt_iff_at M a c ha hc]
  have h1 := (PreUlt.lt_iff_at M a b ha hb).mp hxy
  have h2 := (PreUlt.lt_iff_at M b c hb hc).mp hyz
  exact prodMem_mono M (fun _ hx => hx.1.trans hx.2) (prodMem_inter M h1 h2)

theorem IterUlt.trichotomy {M : NormalMeasure Ω} (x y : IterUlt M) :
    x < y ∨ x = y ∨ y < x := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  by_contra h
  push Not at h
  obtain ⟨h1, h2, h3⟩ := h
  let N := max a.arity b.arity
  have ha : a.arity ≤ N := le_max_left _ _
  have hb : b.arity ≤ N := le_max_right _ _
  have hn1 : prodMem M N {xs | ¬ liftFn ha a.fn xs < liftFn hb b.fn xs} := by
    refine (prodMem_compl_iff M).mpr (fun hlt => h1 ?_)
    exact (PreUlt.lt_iff_at M a b ha hb).mpr hlt
  have hn2 : prodMem M N {xs | liftFn ha a.fn xs ≠ liftFn hb b.fn xs} := by
    refine (prodMem_compl_iff M).mpr (fun heq => h2 ?_)
    exact Quotient.sound ((PreUlt.equiv_iff_at M a b ha hb).mpr heq)
  have hn3 : prodMem M N {xs | ¬ liftFn hb b.fn xs < liftFn ha a.fn xs} := by
    refine (prodMem_compl_iff M).mpr (fun hlt => h3 ?_)
    exact (PreUlt.lt_iff_at M b a hb ha).mpr hlt
  obtain ⟨xs, hxs1, hxs2, hxs3⟩ :=
    prodMem_nonempty M (prodMem_inter M hn1 (prodMem_inter M hn2 hn3))
  rcases lt_trichotomy (liftFn ha a.fn xs) (liftFn hb b.fn xs) with hlt | heq | hgt
  · exact hxs1 hlt
  · exact hxs2 heq
  · exact hxs3 hgt

noncomputable instance (M : NormalMeasure Ω) : LinearOrder (IterUlt M) where
  le := (· ≤ ·)
  lt := (· < ·)
  le_refl := fun _ => Or.inr rfl
  le_trans := fun _ _ _ h1 h2 => by
    rcases h1 with h1 | rfl
    · rcases h2 with h2 | rfl
      · exact Or.inl (IterUlt.lt_trans h1 h2)
      · exact Or.inl h1
    · exact h2
  lt_iff_le_not_ge := fun x y => by
    constructor
    · intro h
      refine ⟨Or.inl h, fun hyx => ?_⟩
      rcases hyx with hyx | rfl
      · exact IterUlt.lt_irrefl x (IterUlt.lt_trans h hyx)
      · exact IterUlt.lt_irrefl _ h
    · rintro ⟨h | rfl, hnot⟩
      · exact h
      · exact (hnot (Or.inr rfl)).elim
  le_antisymm := fun x y hxy hyx => by
    rcases hxy with hxy | rfl
    · rcases hyx with hyx | rfl
      · exact (IterUlt.lt_irrefl x (IterUlt.lt_trans hxy hyx)).elim
      · rfl
    · rfl
  le_total := fun x y => by
    rcases IterUlt.trichotomy x y with h | rfl | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr rfl)
    · exact Or.inr (Or.inl h)
  toDecidableLE := Classical.decRel _

end IterUltDef

section WellFoundedSection

variable {Ω : Type u} [LinearOrder Ω]

/-- `tailMem M m p S`: after fixing the first `m` coordinates to `p 0, ..., p (m - 1)`,
    the remaining coordinates of `S : Set (Fin n → Ω)` have `prodMem M`-measure 1. -/
def tailMem (M : NormalMeasure Ω) : (m : ℕ) → (ℕ → Ω) → {n : ℕ} → Set (Fin n → Ω) → Prop
  | 0, _, _, S => prodMem M _ S
  | _ + 1, _, 0, S => Fin.elim0 ∈ S
  | m + 1, p, _ + 1, S => tailMem M m (fun j => p (j + 1)) {xs | Fin.cons (p 0) xs ∈ S}

theorem tailMem_agree (M : NormalMeasure Ω) :
    ∀ (m : ℕ) {p q : ℕ → Ω} {n : ℕ} {S : Set (Fin n → Ω)},
      (∀ j < m, p j = q j) → (tailMem M m p S ↔ tailMem M m q S)
  | 0, _, _, _, _, _ => Iff.rfl
  | _ + 1, _, _, 0, _, _ => Iff.rfl
  | m + 1, p, q, _ + 1, S, h => by
      have h0 : p 0 = q 0 := h 0 (Nat.zero_lt_succ m)
      have h' : ∀ j < m, p (j + 1) = q (j + 1) := fun j hj => h (j + 1) (Nat.succ_lt_succ hj)
      change tailMem M m (fun j => p (j + 1)) {xs | Fin.cons (p 0) xs ∈ S} ↔
        tailMem M m (fun j => q (j + 1)) {xs | Fin.cons (q 0) xs ∈ S}
      rw [h0]
      exact tailMem_agree M m h'

theorem tailMem_of_le (M : NormalMeasure Ω) :
    ∀ {n m : ℕ} (p : ℕ → Ω) (S : Set (Fin n → Ω)), n ≤ m →
      (tailMem M m p S ↔ (fun i : Fin n => p i) ∈ S)
  | 0, m, p, S, _ => by
      have heq : (fun i : Fin 0 => p i) = Fin.elim0 := funext fun i => i.elim0
      cases m <;> simp [tailMem, prodMem, heq]
  | n + 1, 0, _, _, hnm => by omega
  | n + 1, m + 1, p, S, hnm => by
      have hcons : (fun i : Fin (n + 1) => p i) = Fin.cons (p 0) (fun j : Fin n => p (j + 1)) := by
        funext i
        induction i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      change tailMem M m (fun j => p (j + 1)) {xs | Fin.cons (p 0) xs ∈ S} ↔ _
      rw [hcons]
      exact tailMem_of_le M (fun j => p (j + 1)) {xs | Fin.cons (p 0) xs ∈ S} (Nat.le_of_succ_le_succ hnm)

theorem tailMem_step (M : NormalMeasure Ω) :
    ∀ (m : ℕ) (p : ℕ → Ω) {n : ℕ} (S : Set (Fin n → Ω)),
      tailMem M m p S → {x : Ω | tailMem M (m + 1) (Function.update p m x) S} ∈ M.U
  | 0, p, 0, S, h => by
      have : {x : Ω | tailMem M 1 (Function.update p 0 x) S} = Set.univ := by
        ext _; exact ⟨fun _ => trivial, fun _ => h⟩
      rw [this]; exact Filter.univ_mem
  | 0, p, _ + 1, S, h => by
      refine Filter.mem_of_superset h (fun x hx => ?_)
      change prodMem M _ {xs | Fin.cons (Function.update p 0 x 0) xs ∈ S}
      simpa using hx
  | m + 1, p, 0, S, h => by
      have : {x : Ω | tailMem M (m + 2) (Function.update p (m + 1) x) S} = Set.univ := by
        ext _; exact ⟨fun _ => trivial, fun _ => h⟩
      rw [this]; exact Filter.univ_mem
  | m + 1, p, k + 1, S, h => by
      have h' : tailMem M m (fun j => p (j + 1)) {xs : Fin k → Ω | Fin.cons (p 0) xs ∈ S} := h
      have hih := tailMem_step M m (fun j => p (j + 1)) {xs : Fin k → Ω | Fin.cons (p 0) xs ∈ S} h'
      refine Filter.mem_of_superset hih (fun x hx => ?_)
      change tailMem M (m + 1) (fun j => Function.update p (m + 1) x (j + 1))
        {xs : Fin k → Ω | Fin.cons (Function.update p (m + 1) x 0) xs ∈ S}
      have h0 : Function.update p (m + 1) x 0 = p 0 :=
        Function.update_of_ne (Nat.zero_ne_add_one m) x p
      have hfun : (fun j => Function.update p (m + 1) x (j + 1)) =
          Function.update (fun j => p (j + 1)) m x := by
        funext j
        by_cases hj : j = m
        · subst hj; simp
        · simp [Function.update_of_ne hj, Function.update_of_ne (by omega : j + 1 ≠ m + 1)]
      rw [h0, hfun]
      exact hx

private theorem wellFounded_of_no_descending {α : Type*} {r : α → α → Prop}
    (h : ¬ ∃ f : ℕ → α, ∀ n, r (f (n + 1)) (f n)) : WellFounded r := by
  classical
  refine ⟨fun a => ?_⟩
  by_contra hna
  have step : ∀ x, ¬ Acc r x → ∃ y, r y x ∧ ¬ Acc r y := by
    intro x hx
    by_contra hall
    push Not at hall
    exact hx ⟨x, fun y hy => hall y hy⟩
  let f : ℕ → {x // ¬ Acc r x} :=
    Nat.rec ⟨a, hna⟩ (fun _ s => ⟨(step s.1 s.2).choose, (step s.1 s.2).choose_spec.2⟩)
  exact h ⟨fun n => (f n).1, fun n => (step (f n).1 (f n).2).choose_spec.1⟩

/-- Countable completeness of `M` makes `IterUlt M` well-founded. -/
instance [WellFoundedLT Ω] (M : NormalMeasure Ω) : WellFoundedLT (IterUlt M) := by
  classical
  refine ⟨wellFounded_of_no_descending (fun ⟨f, hf⟩ => ?_)⟩
  have hrep : ∀ k : ℕ, ∃ a : PreUlt Ω, IterUlt.mk (M := M) a = f k :=
    fun k => Quotient.exists_rep (f k)
  let rep : ℕ → PreUlt Ω := fun k => (hrep k).choose
  have hrep_eq : ∀ k : ℕ, IterUlt.mk (M := M) (rep k) = f k := fun k => (hrep k).choose_spec
  let N : ℕ → ℕ := fun k => max (rep k).arity (rep (k + 1)).arity
  let S : (k : ℕ) → Set (Fin (N k) → Ω) := fun k =>
    {xs | liftFn (le_max_right _ _) (rep (k + 1)).fn xs < liftFn (le_max_left _ _) (rep k).fn xs}
  have hS : ∀ k : ℕ, prodMem M (N k) (S k) := fun k => by
    have hlt : IterUlt.mk (M := M) (rep (k + 1)) < IterUlt.mk (M := M) (rep k) := by
      rw [hrep_eq, hrep_eq]
      exact hf k
    exact (PreUlt.lt_iff_at M (rep (k + 1)) (rep k) (le_max_right _ _) (le_max_left _ _)).mp hlt
  obtain ⟨x₀⟩ := nonempty_of_normalMeasure M
  -- Recursively choose a sequence `p_m : ℕ → Ω` agreeing on `< m` with `∀ k, tailMem M m p_m (S k)`.
  let State (m : ℕ) := {p : ℕ → Ω // ∀ k, tailMem M m p (S k)}
  let step : ∀ (m : ℕ) (s : State m), {s' : State (m + 1) // ∀ j < m, s'.1 j = s.1 j} := fun m s => by
    have hcap : (⋂ k, {x : Ω | tailMem M (m + 1) (Function.update s.1 m x) (S k)}) ∈ M.U :=
      M.countable _ (fun k => tailMem_step M m s.1 (S k) (s.2 k))
    have hne := M.U.nonempty_of_mem hcap
    refine ⟨⟨Function.update s.1 m hne.choose, fun k => Set.mem_iInter.mp hne.choose_spec k⟩,
      fun j hj => Function.update_of_ne (ne_of_lt hj) hne.choose s.1⟩
  let seq : ∀ m : ℕ, State m := Nat.rec ⟨fun _ => x₀, hS⟩ (fun m s => (step m s).1)
  have hseq_agree : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ → ∀ j < m₁, (seq m₂).1 j = (seq m₁).1 j := by
    intro m₁ m₂ hle
    induction hle with
    | refl => intro _ _; rfl
    | @step m₂ hle ih =>
      intro j hj
      exact ((step m₂ (seq m₂)).2 j (lt_of_lt_of_le hj hle)).trans (ih j hj)
  let a : ℕ → Ω := fun m => (seq (m + 1)).1 m
  have ha_agree : ∀ (m : ℕ) (j : ℕ), j < m → a j = (seq m).1 j := fun m j hj =>
    (hseq_agree (Nat.succ_le_of_lt hj) j (Nat.lt_succ_self j)).symm
  have hdesc : ∀ k : ℕ,
      (rep (k + 1)).fn (fun i => a i) < (rep k).fn (fun i => a i) := by
    intro k
    have htail : tailMem M (N k) a (S k) :=
      (tailMem_agree M (N k) (fun j hj => (ha_agree (N k) j hj).symm)).mp ((seq (N k)).2 k)
    exact (tailMem_of_le M a (S k) le_rfl).mp htail
  have hwf : ∀ y : Ω, ∀ k, (rep k).fn (fun i => a i) ≠ y := fun y =>
    WellFounded.induction (C := fun y => ∀ k, (rep k).fn (fun i => a i) ≠ y)
      wellFounded_lt y (fun y ih k heq => ih _ (heq ▸ hdesc k) (k + 1) rfl)
  exact hwf _ 0 rfl

end WellFoundedSection

section SeedsAndNormality

variable {Ω : Type u} [LinearOrder Ω]

/-- The `i`-th seed `κ_i` of the iterated ultrapower: projection onto coordinate `i`. -/
def seed {M : NormalMeasure Ω} (i : ℕ) : IterUlt M :=
  IterUlt.mk ⟨i + 1, fun xs => xs (Fin.last i)⟩

theorem seed_strictMono (M : NormalMeasure Ω) : StrictMono (seed (M := M)) := by
  intro i j hij
  change PreUlt.lt M ⟨i + 1, fun xs => xs (Fin.last i)⟩ ⟨j + 1, fun xs => xs (Fin.last j)⟩
  rw [PreUlt.lt_iff_at M _ _ (Nat.succ_le_succ (le_of_lt hij)) le_rfl]
  refine prodMem_mono M (fun xs hxs => ?_) (prodMem_strictMono M (j + 1))
  exact hxs (show Fin.castLE (Nat.succ_le_succ (le_of_lt hij)) (Fin.last i) < Fin.last j by
    change i < j; exact hij)

/-- Every element of arity `k` lies strictly below `seed k`. -/
theorem arity_le_lt_seed (M : NormalMeasure Ω) {k : ℕ} (f : (Fin k → Ω) → Ω) :
    IterUlt.mk (M := M) ⟨k, f⟩ < seed (M := M) k := by
  change PreUlt.lt M ⟨k, f⟩ ⟨k + 1, fun xs => xs (Fin.last k)⟩
  rw [PreUlt.lt_iff_at M _ _ (Nat.le_succ k) le_rfl]
  -- By induction on k, `prodMem M (k + 1) {xs | f (xs ∘ Fin.castLE _) < xs (Fin.last k)}`.
  have aux : ∀ (k : ℕ) (f : (Fin k → Ω) → Ω),
      prodMem M (k + 1) {xs | f (xs ∘ Fin.castLE (Nat.le_succ k)) < xs (Fin.last k)} := by
    intro k
    induction k with
    | zero =>
      intro f
      refine Filter.mem_of_superset (M.tail (f Fin.elim0)) (fun x hx => ?_)
      have h0 : (Fin.cons x Fin.elim0 : Fin 1 → Ω) ∘ Fin.castLE (Nat.le_succ 0) = Fin.elim0 :=
        funext fun i => i.elim0
      change f ((Fin.cons x Fin.elim0 : Fin 1 → Ω) ∘ Fin.castLE (Nat.le_succ 0)) < x
      rwa [h0]
    | succ k ih =>
      intro f
      refine Filter.mem_of_superset Filter.univ_mem (fun x _ => ?_)
      have hih := ih (fun ys => f (Fin.cons x ys))
      refine prodMem_mono M (fun ys hys => ?_) hih
      have hcomp : (Fin.cons x ys : Fin (k + 2) → Ω) ∘ Fin.castLE (Nat.le_succ (k + 1)) =
          Fin.cons x (ys ∘ Fin.castLE (Nat.le_succ k)) := by
        funext i
        induction i using Fin.cases with
        | zero => rfl
        | succ j => rfl
      change f ((Fin.cons x ys : Fin (k + 2) → Ω) ∘ Fin.castLE (Nat.le_succ (k + 1))) <
        (Fin.cons x ys : Fin (k + 2) → Ω) (Fin.last (k + 1))
      rw [hcomp]
      exact hys
  exact aux k f

private theorem prodMem_cast (M : NormalMeasure Ω) {n m : ℕ} (heq : n = m) {S : Set (Fin n → Ω)}
    (hS : prodMem M n S) : prodMem M m {xs | xs ∘ Fin.cast heq ∈ S} := by
  subst heq
  exact hS

/-- Core normality lemma: any function of arity `i + 1 + d` bounded below coordinate `i` a.e.
    agrees a.e. with a function of arity `i` (depending only on coordinates `< i`). -/
theorem reduce_arity_lt_coord (M : NormalMeasure Ω) :
    ∀ (i d : ℕ) (g : (Fin (i + 1 + d) → Ω) → Ω),
      prodMem M (i + 1 + d) {xs | g xs < xs ⟨i, by omega⟩} →
      ∃ f : (Fin i → Ω) → Ω,
        prodMem M (i + 1 + d) {xs | g xs = f (xs ∘ Fin.castLE (by omega))}
  | 0, d, g, h => by
      classical
      have h' : prodMem M (d + 1) {xs | g (xs ∘ Fin.cast (by omega)) < xs 0} := by
        refine prodMem_mono M (fun xs hxs => ?_) (prodMem_cast M (by omega : 0 + 1 + d = d + 1) h)
        exact hxs
      let P (x : Ω) : Prop := prodMem M d {ys | g ((Fin.cons x ys) ∘ Fin.cast (by omega)) < x}
      let c : Ω → Ω := fun x =>
        if hx : P x then (prodMem_bounded_const M hx).choose else x
      have hc_lt : {x : Ω | c x < x} ∈ M.U := by
        refine Filter.mem_of_superset h' (fun x hx => ?_)
        have hPx : P x := hx
        change c x < x
        dsimp only [c]
        rw [dif_pos hPx]
        exact (prodMem_bounded_const M hPx).choose_spec.1
      obtain ⟨c₀, hc₀⟩ := fodor M hc_lt
      refine ⟨fun _ => c₀, ?_⟩
      have hres : prodMem M (d + 1) {xs | g (xs ∘ Fin.cast (by omega)) = c₀} := by
        refine Filter.mem_of_superset (M.U.inter_mem h' hc₀) (fun x hx => ?_)
        have hPx : P x := hx.1
        have hspec := (prodMem_bounded_const M hPx).choose_spec.2
        have hceq : (prodMem_bounded_const M hPx).choose = c₀ := by
          have hxc : c x = c₀ := hx.2
          dsimp only [c] at hxc
          rwa [dif_pos hPx] at hxc
        rwa [hceq] at hspec
      refine prodMem_mono M (fun xs hxs => ?_)
        (prodMem_cast M (by omega : d + 1 = 0 + 1 + d) hres)
      have heq : (xs ∘ Fin.cast (by omega : d + 1 = 0 + 1 + d)) ∘ Fin.cast (by omega : 0 + 1 + d = d + 1) = xs := by
        funext j; rfl
      change g xs = c₀
      rw [← heq]
      exact hxs
  | i + 1, d, g, h => by
      classical
      have h' : prodMem M ((i + 1 + d) + 1)
          {xs | g (xs ∘ Fin.cast (by omega)) < xs ⟨i + 1, by omega⟩} := by
        refine prodMem_mono M (fun xs hxs => ?_)
          (prodMem_cast M (by omega : i + 1 + 1 + d = (i + 1 + d) + 1) h)
        exact hxs
      let P (x : Ω) : Prop :=
        prodMem M (i + 1 + d)
          {ys | g ((Fin.cons x ys) ∘ Fin.cast (by omega)) < ys ⟨i, by omega⟩}
      have hP : {x : Ω | P x} ∈ M.U := by
        refine Filter.mem_of_superset h' (fun x hx => ?_)
        refine prodMem_mono M (fun ys hys => ?_) hx
        exact hys
      let f_x (x : Ω) : (Fin i → Ω) → Ω :=
        if hx : P x then (reduce_arity_lt_coord M i d _ hx).choose
        else fun _ => x
      refine ⟨fun zs => f_x (zs 0) (fun j => zs j.succ), ?_⟩
      have hres : prodMem M ((i + 1 + d) + 1)
          {xs | g (xs ∘ Fin.cast (by omega)) =
            f_x (xs 0) (fun j : Fin i => xs (Fin.castLE (by omega) j.succ))} := by
        refine Filter.mem_of_superset hP (fun x hx => ?_)
        have hPx : P x := hx
        have hspec := (reduce_arity_lt_coord M i d _ hPx).choose_spec
        refine prodMem_mono M (fun ys hys => ?_) hspec
        change g ((Fin.cons x ys) ∘ Fin.cast (by omega)) =
          f_x x (fun j : Fin i => ys (Fin.castLE (by omega) j))
        dsimp only [f_x]
        rw [dif_pos hPx]
        exact hys
      refine prodMem_mono M (fun xs hxs => ?_)
        (prodMem_cast M (by omega : (i + 1 + d) + 1 = i + 1 + 1 + d) hres)
      have heq : (xs ∘ Fin.cast (by omega : (i + 1 + d) + 1 = i + 1 + 1 + d)) ∘
          Fin.cast (by omega : i + 1 + 1 + d = (i + 1 + d) + 1) = xs := by
        funext j; rfl
      change g xs = f_x (xs (Fin.castLE (by omega) 0)) (fun j : Fin i => xs (Fin.castLE (by omega) j.succ))
      rw [← heq]
      exact hxs

/-- Normality in `IterUlt M`: every element strictly below `seed i` has a representative
    of arity `i` (depending only on coordinates `0, ..., i - 1`). -/
theorem exists_arity_le_of_lt_seed (M : NormalMeasure Ω) {i : ℕ} {α : IterUlt M}
    (h : α < seed (M := M) i) : ∃ f : (Fin i → Ω) → Ω, α = IterUlt.mk ⟨i, f⟩ := by
  refine Quotient.inductionOn α (fun a h => ?_) h
  let d := a.arity
  have ha : a.arity ≤ i + 1 + d := by omega
  have hi : i + 1 ≤ i + 1 + d := by omega
  have hlt : prodMem M (i + 1 + d)
      {xs | liftFn ha a.fn xs < liftFn hi (fun ys => ys (Fin.last i)) xs} :=
    (PreUlt.lt_iff_at M a ⟨i + 1, fun ys => ys (Fin.last i)⟩ ha hi).mp h
  have hlt' : prodMem M (i + 1 + d) {xs | liftFn ha a.fn xs < xs ⟨i, by omega⟩} := by
    refine prodMem_mono M (fun xs hxs => ?_) hlt
    exact hxs
  obtain ⟨f, hf⟩ := reduce_arity_lt_coord M i d (liftFn ha a.fn) hlt'
  refine ⟨f, Quotient.sound ?_⟩
  change PreUlt.equiv M a ⟨i, f⟩
  rw [PreUlt.equiv_iff_at M a ⟨i, f⟩ ha (show i ≤ i + 1 + d by omega)]
  exact hf

end SeedsAndNormality

section LosForT

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

def PreUlt.relT (M : NormalMeasure Ω) (a b c : PreUlt Ω) : Prop :=
  let N := max (max a.arity b.arity) c.arity
  have ha : a.arity ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hb : b.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hc : c.arity ≤ N := le_max_right _ _
  prodMem M N {xs | T (liftFn ha a.fn xs) (liftFn hb b.fn xs) (liftFn hc c.fn xs)}

theorem PreUlt.relT_iff_at (M : NormalMeasure Ω) (a b c : PreUlt Ω) {N : ℕ}
    (ha : a.arity ≤ N) (hb : b.arity ≤ N) (hc : c.arity ≤ N) :
    PreUlt.relT M a b c ↔
      prodMem M N {xs | T (liftFn ha a.fn xs) (liftFn hb b.fn xs) (liftFn hc c.fn xs)} := by
  let N₀ := max (max a.arity b.arity) c.arity
  let M₀ := max N₀ N
  have hN₀ : N₀ ≤ M₀ := le_max_left _ _
  have hN : N ≤ M₀ := le_max_right _ _
  have ha₀ : a.arity ≤ N₀ := (le_max_left _ _).trans (le_max_left _ _)
  have hb₀ : b.arity ≤ N₀ := (le_max_right _ _).trans (le_max_left _ _)
  have hc₀ : c.arity ≤ N₀ := le_max_right _ _
  change prodMem M N₀ {xs | T (liftFn ha₀ a.fn xs) (liftFn hb₀ b.fn xs) (liftFn hc₀ c.fn xs)} ↔ _
  rw [← prodMem_lift_iff M hN₀, ← prodMem_lift_iff M hN]
  rfl

theorem PreUlt.relT_congr (M : NormalMeasure Ω) {a₁ b₁ c₁ a₂ b₂ c₂ : PreUlt Ω}
    (ha : PreUlt.equiv M a₁ a₂) (hb : PreUlt.equiv M b₁ b₂) (hc : PreUlt.equiv M c₁ c₂) :
    PreUlt.relT M a₁ b₁ c₁ ↔ PreUlt.relT M a₂ b₂ c₂ := by
  let N := max (max (max a₁.arity b₁.arity) c₁.arity) (max (max a₂.arity b₂.arity) c₂.arity)
  have ha₁ : a₁.arity ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hb₁ : b₁.arity ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hc₁ : c₁.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have ha₂ : a₂.arity ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hb₂ : b₂.arity ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _)
  have hc₂ : c₂.arity ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hha := (PreUlt.equiv_iff_at M a₁ a₂ ha₁ ha₂).mp ha
  have hhb := (PreUlt.equiv_iff_at M b₁ b₂ hb₁ hb₂).mp hb
  have hhc := (PreUlt.equiv_iff_at M c₁ c₂ hc₁ hc₂).mp hc
  rw [PreUlt.relT_iff_at M a₁ b₁ c₁ ha₁ hb₁ hc₁, PreUlt.relT_iff_at M a₂ b₂ c₂ ha₂ hb₂ hc₂]
  exact ⟨
    fun h => prodMem_mono M (fun _ hx => by
        change T (liftFn ha₂ a₂.fn _) (liftFn hb₂ b₂.fn _) (liftFn hc₂ c₂.fn _)
        rw [← hx.2.1, ← hx.2.2.1, ← hx.2.2.2]; exact hx.1)
      (prodMem_inter M h (prodMem_inter M hha (prodMem_inter M hhb hhc))),
    fun h => prodMem_mono M (fun _ hx => by
        change T (liftFn ha₁ a₁.fn _) (liftFn hb₁ b₁.fn _) (liftFn hc₁ c₁.fn _)
        rw [hx.2.1, hx.2.2.1, hx.2.2.2]; exact hx.1)
      (prodMem_inter M h (prodMem_inter M hha (prodMem_inter M hhb hhc)))⟩

/-- Pointwise (ultrapower) lifting of `RecursiveTriples.T` to `IterUlt M`. -/
def T_ult (M : NormalMeasure Ω) (a b c : IterUlt M) : Prop :=
  Quotient.lift (fun a' =>
    Quotient.lift (fun b' =>
      Quotient.lift (fun c' => PreUlt.relT M a' b' c')
        (fun _ _ hc => propext (PreUlt.relT_congr M ((preUltSetoid M).iseqv.refl a')
          ((preUltSetoid M).iseqv.refl b') hc))
        c)
      (fun b₁ b₂ hb => by
        refine Quotient.inductionOn c (fun c' => propext ?_)
        exact PreUlt.relT_congr M ((preUltSetoid M).iseqv.refl a') hb ((preUltSetoid M).iseqv.refl c'))
      b)
    (fun a₁ a₂ ha => by
      refine Quotient.inductionOn₂ b c (fun b' c' => propext ?_)
      exact PreUlt.relT_congr M ha ((preUltSetoid M).iseqv.refl b') ((preUltSetoid M).iseqv.refl c'))
    a

theorem T_ult_mk_iff (M : NormalMeasure Ω) (a b c : PreUlt Ω) :
    T_ult M (IterUlt.mk a) (IterUlt.mk b) (IterUlt.mk c) ↔ PreUlt.relT M a b c := Iff.rfl

private theorem T_ult_forward (M : NormalMeasure Ω) (a b c : IterUlt M)
    (hT : T_ult M a b c) :
    EarlierReflect a b c (fun x y z => z < c ∧ T_ult M x y z) := by
  classical
  refine Quotient.inductionOn₃ a b c (fun a' b' c' hT => ?_) hT
  have hab : IterUlt.mk (M := M) a' < IterUlt.mk (M := M) b' := by
    let N := max (max a'.arity b'.arity) c'.arity
    have ha : a'.arity ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hb : b'.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have hc : c'.arity ≤ N := le_max_right _ _
    change PreUlt.lt M a' b'
    rw [PreUlt.lt_iff_at M a' b' ha hb]
    exact prodMem_mono M (fun xs hx => ((unfold_T (liftFn ha a'.fn xs) (liftFn hb b'.fn xs) (liftFn hc c'.fn xs)).mp hx).1)
      ((PreUlt.relT_iff_at M a' b' c' ha hb hc).mp hT)
  have hbc : IterUlt.mk (M := M) b' < IterUlt.mk (M := M) c' := by
    let N := max (max a'.arity b'.arity) c'.arity
    have ha : a'.arity ≤ N := (le_max_left _ _).trans (le_max_left _ _)
    have hb : b'.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
    have hc : c'.arity ≤ N := le_max_right _ _
    change PreUlt.lt M b' c'
    rw [PreUlt.lt_iff_at M b' c' hb hc]
    exact prodMem_mono M (fun xs hx => ((unfold_T (liftFn ha a'.fn xs) (liftFn hb b'.fn xs) (liftFn hc c'.fn xs)).mp hx).2.1)
      ((PreUlt.relT_iff_at M a' b' c' ha hb hc).mp hT)
  refine ⟨hab, hbc, fun F hF => ?_⟩
  let rep : IterUlt M → PreUlt Ω := fun x => (Quotient.exists_rep x).choose
  have hrep : ∀ x, IterUlt.mk (M := M) (rep x) = x := fun x => (Quotient.exists_rep x).choose_spec
  let N := max (max (max a'.arity b'.arity) c'.arity) (F.sup (fun x => (rep x).arity))
  have ha : a'.arity ≤ N := ((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hb : b'.arity ≤ N := ((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_left _ _)
  have hc : c'.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hr : ∀ x ∈ F, (rep x).arity ≤ N := fun x hx =>
    (Finset.le_sup (f := fun x => (rep x).arity) hx).trans (le_max_right _ _)
  let fa : (Fin N → Ω) → Ω := liftFn ha a'.fn
  let fb : (Fin N → Ω) → Ω := liftFn hb b'.fn
  let fc : (Fin N → Ω) → Ω := liftFn hc c'.fn
  let fx (x : IterUlt M) : (Fin N → Ω) → Ω :=
    if hx : x ∈ F then liftFn (hr x hx) (rep x).fn else fa
  have hfx_eq : ∀ x (hx : x ∈ F), fx x = liftFn (hr x hx) (rep x).fn := fun x hx => dif_pos hx
  have hG_T : prodMem M N {xs | T (fa xs) (fb xs) (fc xs)} :=
    (PreUlt.relT_iff_at M a' b' c' ha hb hc).mp hT
  have hG_ltc : prodMem M N {xs | ∀ x ∈ F, fx x xs < fc xs} := by
    refine prodMem_biInter_finset M F (fun x hx => ?_)
    have hlt : IterUlt.mk (M := M) (rep x) < IterUlt.mk (M := M) c' := by rw [hrep x]; exact hF x hx
    rw [hfx_eq x hx]
    exact (PreUlt.lt_iff_at M (rep x) c' (hr x hx) hc).mp hlt
  have hG_ord : prodMem M N {xs | ∀ x ∈ F, ∀ y ∈ F, x < y → fx x xs < fx y xs} := by
    refine prodMem_biInter_finset M F (fun x hx => prodMem_biInter_finset M F (fun y hy => ?_))
    by_cases hxy : x < y
    · have hlt : IterUlt.mk (M := M) (rep x) < IterUlt.mk (M := M) (rep y) := by
        rw [hrep x, hrep y]; exact hxy
      have h' := (PreUlt.lt_iff_at M (rep x) (rep y) (hr x hx) (hr y hy)).mp hlt
      rw [hfx_eq x hx, hfx_eq y hy]
      exact prodMem_mono M (fun _ hxs _ => hxs) h'
    · exact prodMem_mono M (fun _ _ h => absurd h hxy) (prodMem_univ M N)
  have hG_lta : prodMem M N {xs | ∀ x ∈ F, x < IterUlt.mk (M := M) a' → fx x xs < fa xs} := by
    refine prodMem_biInter_finset M F (fun x hx => ?_)
    by_cases hxa : x < IterUlt.mk (M := M) a'
    · have hlt : IterUlt.mk (M := M) (rep x) < IterUlt.mk (M := M) a' := by rw [hrep x]; exact hxa
      have h' := (PreUlt.lt_iff_at M (rep x) a' (hr x hx) ha).mp hlt
      rw [hfx_eq x hx]
      exact prodMem_mono M (fun _ hxs _ => hxs) h'
    · exact prodMem_mono M (fun _ _ h => absurd h hxa) (prodMem_univ M N)
  have hG_eqb : prodMem M N {xs | ∀ x ∈ F, x = IterUlt.mk (M := M) b' → fx x xs = fb xs} := by
    refine prodMem_biInter_finset M F (fun x hx => ?_)
    by_cases hxb : x = IterUlt.mk (M := M) b'
    · have heq : PreUlt.equiv M (rep x) b' :=
        (IterUlt.mk_eq_iff (M := M) (rep x) b').mp (by rw [hrep x]; exact hxb)
      have h' := (PreUlt.equiv_iff_at M (rep x) b' (hr x hx) hb).mp heq
      rw [hfx_eq x hx]
      exact prodMem_mono M (fun _ hxs _ => hxs) h'
    · exact prodMem_mono M (fun _ _ h => absurd h hxb) (prodMem_univ M N)
  have hG_old : prodMem M N {xs | ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F,
      (z < IterUlt.mk (M := M) c' ∧ T_ult M x y z) →
        fx z xs < fc xs ∧ T (fx x xs) (fx y xs) (fx z xs)} := by
    refine prodMem_biInter_finset M F (fun x hx =>
      prodMem_biInter_finset M F (fun y hy =>
        prodMem_biInter_finset M F (fun z hz => ?_)))
    by_cases hold : z < IterUlt.mk (M := M) c' ∧ T_ult M x y z
    · have hzc : IterUlt.mk (M := M) (rep z) < IterUlt.mk (M := M) c' := by rw [hrep z]; exact hold.1
      have hTxyz : PreUlt.relT M (rep x) (rep y) (rep z) := by
        rw [← T_ult_mk_iff, hrep x, hrep y, hrep z]; exact hold.2
      have h1 := (PreUlt.lt_iff_at M (rep z) c' (hr z hz) hc).mp hzc
      have h2 := (PreUlt.relT_iff_at M (rep x) (rep y) (rep z) (hr x hx) (hr y hy) (hr z hz)).mp hTxyz
      rw [hfx_eq x hx, hfx_eq y hy, hfx_eq z hz]
      exact prodMem_mono M (fun _ hxs _ => hxs) (prodMem_inter M h1 h2)
    · exact prodMem_mono M (fun _ _ h => absurd h hold) (prodMem_univ M N)
  let G : Set (Fin N → Ω) :=
    {xs | T (fa xs) (fb xs) (fc xs)} ∩
    {xs | ∀ x ∈ F, fx x xs < fc xs} ∩
    {xs | ∀ x ∈ F, ∀ y ∈ F, x < y → fx x xs < fx y xs} ∩
    {xs | ∀ x ∈ F, x < IterUlt.mk (M := M) a' → fx x xs < fa xs} ∩
    {xs | ∀ x ∈ F, x = IterUlt.mk (M := M) b' → fx x xs = fb xs} ∩
    {xs | ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F,
      (z < IterUlt.mk (M := M) c' ∧ T_ult M x y z) →
        fx z xs < fc xs ∧ T (fx x xs) (fx y xs) (fx z xs)}
  have hG : prodMem M N G :=
    prodMem_inter M (prodMem_inter M (prodMem_inter M
      (prodMem_inter M (prodMem_inter M hG_T hG_ltc) hG_ord) hG_lta) hG_eqb) hG_old
  have hex_h : ∀ xs ∈ G, ∃ h_xs : Ω → Ω,
      (∀ u ∈ F.image (fun x => fx x xs), ∀ v ∈ F.image (fun x => fx x xs), u < v → h_xs u < h_xs v) ∧
      (∀ u ∈ F.image (fun x => fx x xs), u < fa xs → h_xs u = u) ∧
      (fb xs ∈ F.image (fun x => fx x xs) → h_xs (fb xs) = fa xs) ∧
      (∀ u ∈ F.image (fun x => fx x xs), h_xs u < fb xs) ∧
      (∀ u ∈ F.image (fun x => fx x xs), ∀ v ∈ F.image (fun x => fx x xs),
        ∀ w ∈ F.image (fun x => fx x xs),
        (w < fc xs ∧ T u v w) →
          (h_xs w < fc xs ∧ T (h_xs u) (h_xs v) (h_xs w))) := by
    intro xs hxs
    have hTxs : T (fa xs) (fb xs) (fc xs) := hxs.1.1.1.1.1
    have hFxs : ∀ u ∈ F.image (fun x => fx x xs), u < fc xs := by
      intro u hu
      obtain ⟨x, hxF, rfl⟩ := Finset.mem_image.mp hu
      exact hxs.1.1.1.1.2 x hxF
    exact ((unfold_T (fa xs) (fb xs) (fc xs)).mp hTxs).2.2 (F.image (fun x => fx x xs)) hFxs
  let h_pt (xs : Fin N → Ω) : Ω → Ω :=
    if hxs : xs ∈ G then (hex_h xs hxs).choose else id
  let h : IterUlt M → IterUlt M := fun x =>
    IterUlt.mk ⟨N, fun xs => h_pt xs (fx x xs)⟩
  refine ⟨h, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    change PreUlt.lt M ⟨N, fun xs => h_pt xs (fx x xs)⟩ ⟨N, fun xs => h_pt xs (fx y xs)⟩
    rw [PreUlt.lt_iff_at M ⟨N, fun xs => h_pt xs (fx x xs)⟩ ⟨N, fun xs => h_pt xs (fx y xs)⟩ le_rfl le_rfl]
    refine prodMem_mono M (fun xs hxs => ?_) hG
    change h_pt xs (fx x xs) < h_pt xs (fx y xs)
    dsimp only [h_pt]
    rw [dif_pos hxs]
    have hspec := (hex_h xs hxs).choose_spec
    have hlt_xy : fx x xs < fx y xs := hxs.1.1.1.2 x hx y hy hxy
    exact hspec.1 _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy) hlt_xy
  · intro x hx hxa
    have hGoal : IterUlt.mk (M := M) ⟨N, fun xs => h_pt xs (fx x xs)⟩ = IterUlt.mk (M := M) (rep x) := by
      apply Quotient.sound
      change PreUlt.equiv M ⟨N, fun xs => h_pt xs (fx x xs)⟩ (rep x)
      rw [PreUlt.equiv_iff_at M _ _ le_rfl (hr x hx)]
      refine prodMem_mono M (fun xs hxs => ?_) hG
      change h_pt xs (fx x xs) = liftFn (hr x hx) (rep x).fn xs
      rw [← hfx_eq x hx]
      dsimp only [h_pt]
      rw [dif_pos hxs]
      have hspec := (hex_h xs hxs).choose_spec
      have hlt_xa : fx x xs < fa xs := hxs.1.1.2 x hx hxa
      exact hspec.2.1 _ (Finset.mem_image_of_mem _ hx) hlt_xa
    exact hGoal.trans (hrep x)
  · intro hbF
    apply Quotient.sound
    change PreUlt.equiv M ⟨N, fun xs => h_pt xs (fx (IterUlt.mk b') xs)⟩ a'
    rw [PreUlt.equiv_iff_at M _ _ le_rfl ha]
    refine prodMem_mono M (fun xs hxs => ?_) hG
    change h_pt xs (fx (IterUlt.mk b') xs) = fa xs
    dsimp only [h_pt]
    rw [dif_pos hxs]
    have hspec := (hex_h xs hxs).choose_spec
    have heq : fx (IterUlt.mk b') xs = fb xs := hxs.1.2 (IterUlt.mk b') hbF rfl
    rw [heq]
    refine hspec.2.2.1 ?_
    rw [← heq]
    exact Finset.mem_image_of_mem _ hbF
  · intro x hx
    change PreUlt.lt M ⟨N, fun xs => h_pt xs (fx x xs)⟩ b'
    rw [PreUlt.lt_iff_at M _ _ le_rfl hb]
    refine prodMem_mono M (fun xs hxs => ?_) hG
    change h_pt xs (fx x xs) < fb xs
    dsimp only [h_pt]
    rw [dif_pos hxs]
    exact (hex_h xs hxs).choose_spec.2.2.2.1 _ (Finset.mem_image_of_mem _ hx)
  · intro x hx y hy z hz hold
    refine ⟨?_, ?_⟩
    · change PreUlt.lt M ⟨N, fun xs => h_pt xs (fx z xs)⟩ c'
      rw [PreUlt.lt_iff_at M _ _ le_rfl hc]
      refine prodMem_mono M (fun xs hxs => ?_) hG
      change h_pt xs (fx z xs) < fc xs
      dsimp only [h_pt]
      rw [dif_pos hxs]
      have hspec := (hex_h xs hxs).choose_spec
      have hold_xs : fx z xs < fc xs ∧ T (fx x xs) (fx y xs) (fx z xs) :=
        hxs.2 x hx y hy z hz hold
      exact (hspec.2.2.2.2 _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)
        _ (Finset.mem_image_of_mem _ hz) hold_xs).1
    · change PreUlt.relT M ⟨N, fun xs => h_pt xs (fx x xs)⟩ ⟨N, fun xs => h_pt xs (fx y xs)⟩
        ⟨N, fun xs => h_pt xs (fx z xs)⟩
      rw [PreUlt.relT_iff_at M ⟨N, fun xs => h_pt xs (fx x xs)⟩ ⟨N, fun xs => h_pt xs (fx y xs)⟩
        ⟨N, fun xs => h_pt xs (fx z xs)⟩ le_rfl le_rfl le_rfl]
      refine prodMem_mono M (fun xs hxs => ?_) hG
      change T (h_pt xs (fx x xs)) (h_pt xs (fx y xs)) (h_pt xs (fx z xs))
      dsimp only [h_pt]
      rw [dif_pos hxs]
      have hspec := (hex_h xs hxs).choose_spec
      have hold_xs : fx z xs < fc xs ∧ T (fx x xs) (fx y xs) (fx z xs) :=
        hxs.2 x hx y hy z hz hold
      exact (hspec.2.2.2.2 _ (Finset.mem_image_of_mem _ hx) _ (Finset.mem_image_of_mem _ hy)
        _ (Finset.mem_image_of_mem _ hz) hold_xs).2

private theorem T_ult_backward (M : NormalMeasure Ω) (a b c : IterUlt M)
    (hER : EarlierReflect a b c (fun x y z => z < c ∧ T_ult M x y z)) :
    T_ult M a b c := by
  classical
  refine Quotient.inductionOn₃ a b c (fun a' b' c' hER => ?_) hER
  by_contra hnotT
  let N := max (max a'.arity b'.arity) c'.arity
  have ha : a'.arity ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hb : b'.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hc : c'.arity ≤ N := le_max_right _ _
  let fa : (Fin N → Ω) → Ω := liftFn ha a'.fn
  let fb : (Fin N → Ω) → Ω := liftFn hb b'.fn
  let fc : (Fin N → Ω) → Ω := liftFn hc c'.fn
  have hS_notT : prodMem M N {xs | ¬ T (fa xs) (fb xs) (fc xs)} := by
    have h' : ¬ prodMem M N {xs | T (fa xs) (fb xs) (fc xs)} := fun h =>
      hnotT ((PreUlt.relT_iff_at M a' b' c' ha hb hc).mpr h)
    exact (prodMem_compl_iff M).mpr h'
  have hS_ab : prodMem M N {xs | fa xs < fb xs} :=
    (PreUlt.lt_iff_at M a' b' ha hb).mp hER.1
  have hS_bc : prodMem M N {xs | fb xs < fc xs} :=
    (PreUlt.lt_iff_at M b' c' hb hc).mp hER.2.1
  let S₁ : Set (Fin N → Ω) :=
    {xs | ¬ T (fa xs) (fb xs) (fc xs)} ∩ {xs | fa xs < fb xs} ∩ {xs | fb xs < fc xs}
  have hS₁ : prodMem M N S₁ := prodMem_inter M (prodMem_inter M hS_notT hS_ab) hS_bc
  have hex_F : ∀ xs ∈ S₁, ∃ F_xs : Finset Ω,
      (∀ u ∈ F_xs, u < fc xs) ∧
      ¬ ∃ h_xs : Ω → Ω,
        (∀ u ∈ F_xs, ∀ v ∈ F_xs, u < v → h_xs u < h_xs v) ∧
        (∀ u ∈ F_xs, u < fa xs → h_xs u = u) ∧
        (fb xs ∈ F_xs → h_xs (fb xs) = fa xs) ∧
        (∀ u ∈ F_xs, h_xs u < fb xs) ∧
        (∀ u ∈ F_xs, ∀ v ∈ F_xs, ∀ w ∈ F_xs,
          (w < fc xs ∧ T u v w) →
            (h_xs w < fc xs ∧ T (h_xs u) (h_xs v) (h_xs w))) := by
    intro xs hxs
    by_contra hnone
    apply hxs.1.1
    rw [unfold_T]
    refine ⟨hxs.1.2, hxs.2, fun F_xs hF_xs => ?_⟩
    by_contra hno_h
    exact hnone ⟨F_xs, hF_xs, hno_h⟩
  let F_pt (xs : Fin N → Ω) : Finset Ω :=
    if hxs : xs ∈ S₁ then (hex_F xs hxs).choose else ∅
  obtain ⟨k, hk⟩ := prodMem_nat_const M (fun xs => (F_pt xs).card)
  let S₂ : Set (Fin N → Ω) := S₁ ∩ {xs | (F_pt xs).card = k}
  have hS₂ : prodMem M N S₂ := prodMem_inter M hS₁ hk
  let g (j : Fin k) : (Fin N → Ω) → Ω := fun xs =>
    if hxs : xs ∈ S₂ then (F_pt xs).orderEmbOfFin hxs.2 j else fa xs
  let x : Fin k → IterUlt M := fun j => IterUlt.mk ⟨N, g j⟩
  let F : Finset (IterUlt M) := Finset.univ.image x
  have hF : ∀ y ∈ F, y < IterUlt.mk (M := M) c' := by
    intro y hy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hy
    change PreUlt.lt M ⟨N, g j⟩ c'
    rw [PreUlt.lt_iff_at M _ _ le_rfl hc]
    refine prodMem_mono M (fun xs hxs => ?_) hS₂
    change g j xs < fc xs
    dsimp only [g]
    rw [dif_pos hxs]
    have hmem : (F_pt xs).orderEmbOfFin hxs.2 j ∈ F_pt xs := Finset.orderEmbOfFin_mem _ hxs.2 j
    have hFpt : F_pt xs = (hex_F xs hxs.1).choose := dif_pos hxs.1
    exact (hex_F xs hxs.1).choose_spec.1 _ (hFpt ▸ hmem)
  obtain ⟨h, h_ord, h_fix, h_b, h_ltb, h_old⟩ := hER.2.2 F hF
  have hx_strict : ∀ j₁ j₂ : Fin k, j₁ < j₂ → x j₁ < x j₂ := by
    intro j₁ j₂ hj
    change PreUlt.lt M ⟨N, g j₁⟩ ⟨N, g j₂⟩
    rw [PreUlt.lt_iff_at M ⟨N, g j₁⟩ ⟨N, g j₂⟩ le_rfl le_rfl]
    refine prodMem_mono M (fun xs hxs => ?_) hS₂
    change g j₁ xs < g j₂ xs
    dsimp only [g]
    rw [dif_pos hxs, dif_pos hxs]
    exact ((F_pt xs).orderEmbOfFin hxs.2).strictMono hj
  let r : Fin k → PreUlt Ω := fun j => (Quotient.exists_rep (h (x j))).choose
  have hr_eq : ∀ j, IterUlt.mk (M := M) (r j) = h (x j) := fun j =>
    (Quotient.exists_rep (h (x j))).choose_spec
  let N' := max N (Finset.univ.sup (fun j : Fin k => (r j).arity))
  have hN : N ≤ N' := le_max_left _ _
  have hr_le : ∀ j : Fin k, (r j).arity ≤ N' := fun j =>
    (Finset.le_sup (f := fun j => (r j).arity) (Finset.mem_univ j)).trans (le_max_right _ _)
  let proj : (Fin N' → Ω) → (Fin N → Ω) := fun ys => ys ∘ Fin.castLE hN
  let G_S₂ : Set (Fin N' → Ω) := {ys | proj ys ∈ S₂}
  have hG_S₂ : prodMem M N' G_S₂ := (prodMem_lift_iff M hN).mpr hS₂
  let R (j : Fin k) : (Fin N' → Ω) → Ω := liftFn (hr_le j) (r j).fn
  have hG_ord : prodMem M N' {ys | ∀ j₁ ∈ (Finset.univ : Finset (Fin k)),
      ∀ j₂ ∈ (Finset.univ : Finset (Fin k)), j₁ < j₂ → R j₁ ys < R j₂ ys} := by
    refine prodMem_biInter_finset M Finset.univ (fun j₁ _ =>
      prodMem_biInter_finset M Finset.univ (fun j₂ _ => ?_))
    by_cases hj : j₁ < j₂
    · have hlt : IterUlt.mk (M := M) (r j₁) < IterUlt.mk (M := M) (r j₂) := by
        rw [hr_eq j₁, hr_eq j₂]
        exact h_ord _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₁))
          _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₂)) (hx_strict j₁ j₂ hj)
      have h' := (PreUlt.lt_iff_at M (r j₁) (r j₂) (hr_le j₁) (hr_le j₂)).mp hlt
      exact prodMem_mono M (fun _ hys _ => hys) h'
    · exact prodMem_mono M (fun _ _ h => absurd h hj) (prodMem_univ M N')
  have hG_fix : prodMem M N' {ys | ∀ j ∈ (Finset.univ : Finset (Fin k)),
      g j (proj ys) < fa (proj ys) → R j ys = g j (proj ys)} := by
    refine prodMem_biInter_finset M Finset.univ (fun j _ => ?_)
    by_cases hja : x j < IterUlt.mk (M := M) a'
    · have heq : PreUlt.equiv M (r j) ⟨N, g j⟩ :=
        (IterUlt.mk_eq_iff (M := M) (r j) ⟨N, g j⟩).mp (by
          rw [hr_eq j]; exact h_fix _ (Finset.mem_image_of_mem _ (Finset.mem_univ j)) hja)
      have h' := (PreUlt.equiv_iff_at M (r j) ⟨N, g j⟩ (hr_le j) hN).mp heq
      exact prodMem_mono M (fun _ hys _ => hys) h'
    · have hge : ¬ prodMem M N' {ys | g j (proj ys) < fa (proj ys)} := fun hlt =>
        hja ((PreUlt.lt_iff_at M ⟨N, g j⟩ a' hN (ha.trans hN)).mpr hlt)
      have hcpl := (prodMem_compl_iff M).mpr hge
      exact prodMem_mono M (fun _ hys h => absurd h hys) hcpl
  have hG_b : prodMem M N' {ys | ∀ j ∈ (Finset.univ : Finset (Fin k)),
      g j (proj ys) = fb (proj ys) → R j ys = fa (proj ys)} := by
    refine prodMem_biInter_finset M Finset.univ (fun j _ => ?_)
    by_cases hjb : x j = IterUlt.mk (M := M) b'
    · have heq : PreUlt.equiv M (r j) a' :=
        (IterUlt.mk_eq_iff (M := M) (r j) a').mp (by
          rw [hr_eq j, hjb]
          have hbF : IterUlt.mk (M := M) b' ∈ F :=
            hjb ▸ Finset.mem_image_of_mem _ (Finset.mem_univ j)
          exact h_b hbF)
      have h' := (PreUlt.equiv_iff_at M (r j) a' (hr_le j) (ha.trans hN)).mp heq
      exact prodMem_mono M (fun _ hys _ => hys) h'
    · have hne : ¬ prodMem M N' {ys | g j (proj ys) = fb (proj ys)} := fun heq =>
        hjb ((IterUlt.mk_eq_iff (M := M) ⟨N, g j⟩ b').mpr
          ((PreUlt.equiv_iff_at M ⟨N, g j⟩ b' hN (hb.trans hN)).mpr heq))
      have hcpl := (prodMem_compl_iff M).mpr hne
      exact prodMem_mono M (fun _ hys h => absurd h hys) hcpl
  have hG_ltb : prodMem M N' {ys | ∀ j ∈ (Finset.univ : Finset (Fin k)), R j ys < fb (proj ys)} := by
    refine prodMem_biInter_finset M Finset.univ (fun j _ => ?_)
    have hlt : IterUlt.mk (M := M) (r j) < IterUlt.mk (M := M) b' := by
      rw [hr_eq j]; exact h_ltb _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    exact (PreUlt.lt_iff_at M (r j) b' (hr_le j) (hb.trans hN)).mp hlt
  have hG_old : prodMem M N' {ys | ∀ j₁ ∈ (Finset.univ : Finset (Fin k)),
      ∀ j₂ ∈ (Finset.univ : Finset (Fin k)), ∀ j₃ ∈ (Finset.univ : Finset (Fin k)),
      T (g j₁ (proj ys)) (g j₂ (proj ys)) (g j₃ (proj ys)) →
        R j₃ ys < fc (proj ys) ∧ T (R j₁ ys) (R j₂ ys) (R j₃ ys)} := by
    refine prodMem_biInter_finset M Finset.univ (fun j₁ _ =>
      prodMem_biInter_finset M Finset.univ (fun j₂ _ =>
        prodMem_biInter_finset M Finset.univ (fun j₃ _ => ?_)))
    by_cases hT123 : T_ult M (x j₁) (x j₂) (x j₃)
    · have hold := h_old _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₁))
        _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₂))
        _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₃))
        ⟨hF _ (Finset.mem_image_of_mem _ (Finset.mem_univ j₃)), hT123⟩
      have h1 : prodMem M N' {ys | R j₃ ys < fc (proj ys)} := by
        have hlt : IterUlt.mk (M := M) (r j₃) < IterUlt.mk (M := M) c' := by
          rw [hr_eq j₃]; exact hold.1
        exact (PreUlt.lt_iff_at M (r j₃) c' (hr_le j₃) (hc.trans hN)).mp hlt
      have h2 : prodMem M N' {ys | T (R j₁ ys) (R j₂ ys) (R j₃ ys)} := by
        have hT' : PreUlt.relT M (r j₁) (r j₂) (r j₃) := by
          rw [← T_ult_mk_iff, hr_eq j₁, hr_eq j₂, hr_eq j₃]; exact hold.2
        exact (PreUlt.relT_iff_at M (r j₁) (r j₂) (r j₃) (hr_le j₁) (hr_le j₂) (hr_le j₃)).mp hT'
      exact prodMem_mono M (fun _ hys _ => hys) (prodMem_inter M h1 h2)
    · have hnot : ¬ prodMem M N' {ys | T (g j₁ (proj ys)) (g j₂ (proj ys)) (g j₃ (proj ys))} :=
        fun hT' => hT123 ((PreUlt.relT_iff_at M ⟨N, g j₁⟩ ⟨N, g j₂⟩ ⟨N, g j₃⟩ hN hN hN).mpr hT')
      have hcpl := (prodMem_compl_iff M).mpr hnot
      exact prodMem_mono M (fun _ hys h => absurd h hys) hcpl
  have hAll :=
    prodMem_inter M (prodMem_inter M (prodMem_inter M
      (prodMem_inter M (prodMem_inter M hG_S₂ hG_ord) hG_fix) hG_b) hG_ltb) hG_old
  obtain ⟨ys, hys⟩ := prodMem_nonempty M hAll
  let xs := proj ys
  have hxs₂ : xs ∈ S₂ := hys.1.1.1.1.1
  have hxs₁ : xs ∈ S₁ := hxs₂.1
  let e : Fin k ↪o Ω := (F_pt xs).orderEmbOfFin hxs₂.2
  have hg_eq : ∀ j : Fin k, g j xs = e j := fun j => dif_pos hxs₂
  have hmem_iff : ∀ u : Ω, u ∈ F_pt xs ↔ ∃ j : Fin k, e j = u := fun u => by
    constructor
    · intro hu
      have : u ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hu
      exact this
    · rintro ⟨j, rfl⟩
      exact Finset.orderEmbOfFin_mem _ hxs₂.2 j
  let h_xs : Ω → Ω := fun u =>
    if hu : ∃ j : Fin k, e j = u then R hu.choose ys else fa xs
  have hh_xs_e : ∀ j : Fin k, h_xs (e j) = R j ys := by
    intro j
    have hex : ∃ j' : Fin k, e j' = e j := ⟨j, rfl⟩
    dsimp only [h_xs]
    rw [dif_pos hex]
    have hjeq : hex.choose = j := e.injective hex.choose_spec
    rw [hjeq]
  have hno := (hex_F xs hxs₁).choose_spec.2
  have hFpt_eq : F_pt xs = (hex_F xs hxs₁).choose := dif_pos hxs₁
  apply hno
  refine ⟨h_xs, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu v hv huv
    rw [← hFpt_eq] at hu hv
    obtain ⟨j₁, rfl⟩ := (hmem_iff u).mp hu
    obtain ⟨j₂, rfl⟩ := (hmem_iff v).mp hv
    rw [hh_xs_e j₁, hh_xs_e j₂]
    have hj : j₁ < j₂ := e.lt_iff_lt.mp huv
    exact hys.1.1.1.1.2 j₁ (Finset.mem_univ j₁) j₂ (Finset.mem_univ j₂) hj
  · intro u hu hua
    rw [← hFpt_eq] at hu
    obtain ⟨j, rfl⟩ := (hmem_iff u).mp hu
    rw [hh_xs_e j, ← hg_eq j]
    exact hys.1.1.1.2 j (Finset.mem_univ j) (by rw [hg_eq j]; exact hua)
  · intro hfb
    rw [← hFpt_eq] at hfb
    obtain ⟨j, hj⟩ := (hmem_iff (fb xs)).mp hfb
    rw [← hj, hh_xs_e j]
    exact hys.1.1.2 j (Finset.mem_univ j) (by rw [hg_eq j]; exact hj)
  · intro u hu
    rw [← hFpt_eq] at hu
    obtain ⟨j, rfl⟩ := (hmem_iff u).mp hu
    rw [hh_xs_e j]
    exact hys.1.2 j (Finset.mem_univ j)
  · intro u hu v hv w hw hold
    rw [← hFpt_eq] at hu hv hw
    obtain ⟨j₁, rfl⟩ := (hmem_iff u).mp hu
    obtain ⟨j₂, rfl⟩ := (hmem_iff v).mp hv
    obtain ⟨j₃, rfl⟩ := (hmem_iff w).mp hw
    rw [hh_xs_e j₁, hh_xs_e j₂, hh_xs_e j₃]
    exact hys.2 j₁ (Finset.mem_univ j₁) j₂ (Finset.mem_univ j₂) j₃ (Finset.mem_univ j₃)
      (by rw [hg_eq j₁, hg_eq j₂, hg_eq j₃]; exact hold.2)

/-- Łoś's theorem for `RecursiveTriples.T` in the iterated ultrapower `IterUlt M`. -/
theorem T_ult_iff_T (M : NormalMeasure Ω) (a b c : IterUlt M) :
    T_ult M a b c ↔ T a b c :=
  unique (T_ult M) (fun x y z => ⟨T_ult_forward M x y z, T_ult_backward M x y z⟩) a b c

end LosForT

section TupleAppend

variable {Ω : Type u}

/-- Append one coordinate at the end of a `Fin i → Ω` tuple. -/
def append1 {i : ℕ} (p : Fin i → Ω) (w : Ω) : Fin (i + 1) → Ω :=
  fun k => if h : k.1 < i then p ⟨k.1, h⟩ else w

/-- Append two coordinates at the end of a `Fin i → Ω` tuple. -/
def append2 {i : ℕ} (p : Fin i → Ω) (u v : Ω) : Fin (i + 2) → Ω :=
  fun k => if h : k.1 < i then p ⟨k.1, h⟩ else if k.1 = i then u else v

theorem append1_castLE {i : ℕ} (p : Fin i → Ω) (w : Ω) (k : Fin i) :
    append1 p w (Fin.castLE (Nat.le_succ i) k) = p k := by
  simp [append1, k.2]

theorem append1_last {i : ℕ} (p : Fin i → Ω) (w : Ω) :
    append1 p w (Fin.last i) = w := by
  simp [append1]

theorem append2_castLE {i : ℕ} (p : Fin i → Ω) (u v : Ω) (k : Fin i) :
    append2 p u v (Fin.castLE (by omega) k) = p k := by
  simp [append2, k.2]

theorem append2_penult {i : ℕ} (p : Fin i → Ω) (u v : Ω) :
    append2 p u v ⟨i, by omega⟩ = u := by
  simp [append2]

theorem append2_last {i : ℕ} (p : Fin i → Ω) (u v : Ω) :
    append2 p u v (Fin.last (i + 1)) = v := by
  simp [append2]

theorem append1_eta {i : ℕ} (q : Fin (i + 1) → Ω) :
    append1 (fun k : Fin i => q (Fin.castLE (Nat.le_succ i) k)) (q (Fin.last i)) = q := by
  funext k
  unfold append1
  split_ifs with h
  · rfl
  · congr 1
    apply Fin.ext
    simp only [Fin.val_last]
    omega

end TupleAppend

section NamedSubsetLifts

variable {Ω : Type u} [LinearOrder Ω]

theorem prodMem_append1 (M : NormalMeasure Ω) :
    ∀ (i : ℕ) (S : Set (Fin (i + 1) → Ω)),
      prodMem M (i + 1) S ↔ prodMem M i {p | {w | append1 p w ∈ S} ∈ M.U}
  | 0, S => by
    have heq : {w : Ω | append1 (Fin.elim0 : Fin 0 → Ω) w ∈ S} =
        {w : Ω | Fin.cons w (Fin.elim0 : Fin 0 → Ω) ∈ S} := by
      ext w
      change append1 Fin.elim0 w ∈ S ↔ Fin.cons w Fin.elim0 ∈ S
      have hfn : append1 (Fin.elim0 : Fin 0 → Ω) w = Fin.cons w Fin.elim0 := by
        funext k
        fin_cases k
        rfl
      rw [hfn]
    change {w : Ω | prodMem M 0 {ys | Fin.cons w ys ∈ S}} ∈ M.U ↔
      {w : Ω | append1 (Fin.elim0 : Fin 0 → Ω) w ∈ S} ∈ M.U
    rw [heq]
    rfl
  | i + 1, S => by
    change {x : Ω | prodMem M (i + 1) {ys | Fin.cons x ys ∈ S}} ∈ M.U ↔
      {x : Ω | prodMem M i {p | {w | append1 (Fin.cons x p) w ∈ S} ∈ M.U}} ∈ M.U
    have heq : {x : Ω | prodMem M (i + 1) {ys | Fin.cons x ys ∈ S}} =
        {x : Ω | prodMem M i {p | {w | append1 (Fin.cons x p) w ∈ S} ∈ M.U}} := by
      ext x
      change prodMem M (i + 1) {ys | Fin.cons x ys ∈ S} ↔
        prodMem M i {p | {w | append1 (Fin.cons x p) w ∈ S} ∈ M.U}
      rw [prodMem_append1 M i {ys | Fin.cons x ys ∈ S}]
      have hset : {p : Fin i → Ω | {w : Ω | Fin.cons x (append1 p w) ∈ S} ∈ M.U} =
          {p : Fin i → Ω | {w : Ω | append1 (Fin.cons x p) w ∈ S} ∈ M.U} := by
        ext p
        have hcons : ∀ w, Fin.cons x (append1 p w) = append1 (Fin.cons x p) w := by
          intro w
          funext k
          cases k using Fin.cases with
          | zero => simp [append1]
          | succ j =>
            simp only [Fin.cons_succ, append1]
            by_cases hj : j.1 < i
            · have hj' : j.1 + 1 < i + 1 := Nat.succ_lt_succ hj
              simp [hj, hj']
              exact (Fin.cons_succ (α := fun _ => Ω) x p ⟨j.1, hj⟩).symm
            · have hj' : ¬ (j.1 + 1 < i + 1) := fun h => hj (Nat.lt_of_succ_lt_succ h)
              simp [hj, hj']
        simp only [Set.mem_setOf_eq, hcons]
      exact congrArg (prodMem M i) hset |> Eq.to_iff
    rw [heq]

theorem prodMem_append2 (M : NormalMeasure Ω) (i : ℕ) (S : Set (Fin (i + 2) → Ω)) :
    prodMem M (i + 2) S ↔
      prodMem M i {p | {u | {v | append2 p u v ∈ S} ∈ M.U} ∈ M.U} := by
  rw [prodMem_append1 M (i + 1) S, prodMem_append1 M i]
  have hset : {p : Fin i → Ω | {u : Ω | {v : Ω | append1 (append1 p u) v ∈ S} ∈ M.U} ∈ M.U} =
      {p : Fin i → Ω | {u : Ω | {v : Ω | append2 p u v ∈ S} ∈ M.U} ∈ M.U} := by
    ext p
    have happ : ∀ u v, append1 (append1 p u) v = append2 p u v := by
      intro u v
      funext k
      unfold append1 append2
      by_cases h1 : k.1 < i
      · have h2 : k.1 < i + 1 := by omega
        simp [h1, h2]
      · by_cases h2 : k.1 = i
        · simp [h2]
        · have h3 : ¬ (k.1 < i + 1) := by omega
          simp [h1, h2, h3]
    simp only [Set.mem_setOf_eq, happ]
  exact congrArg (prodMem M i) hset |> Eq.to_iff

/-- Pointwise lifting of a unary subset predicate `A : Set Ω` to `PreUlt Ω`. -/
def PreUlt.memLift (M : NormalMeasure Ω) (A : Set Ω) (a : PreUlt Ω) : Prop :=
  prodMem M a.arity {xs | a.fn xs ∈ A}

theorem PreUlt.memLift_iff_at (M : NormalMeasure Ω) (A : Set Ω) (a : PreUlt Ω)
    {N : ℕ} (ha : a.arity ≤ N) :
    PreUlt.memLift M A a ↔ prodMem M N {xs | liftFn ha a.fn xs ∈ A} := by
  exact (prodMem_lift_iff M ha).symm

theorem PreUlt.memLift_congr (M : NormalMeasure Ω) (A : Set Ω) {a b : PreUlt Ω}
    (hab : PreUlt.equiv M a b) :
    PreUlt.memLift M A a ↔ PreUlt.memLift M A b := by
  let N := max a.arity b.arity
  have ha : a.arity ≤ N := le_max_left _ _
  have hb : b.arity ≤ N := le_max_right _ _
  have hhab := (PreUlt.equiv_iff_at M a b ha hb).mp hab
  rw [PreUlt.memLift_iff_at M A a ha, PreUlt.memLift_iff_at M A b hb]
  exact ⟨
    fun h => prodMem_mono M (fun _ hx => by
        change liftFn hb b.fn _ ∈ A
        rw [← hx.2]; exact hx.1) (prodMem_inter M h hhab),
    fun h => prodMem_mono M (fun _ hx => by
        change liftFn ha a.fn _ ∈ A
        rw [hx.2]; exact hx.1) (prodMem_inter M h hhab)⟩

/-- The canonical lift `j(A)` of a subset `A : Set Ω` to `IterUlt M`:
    `MemLift M A [f] ↔ {xs | f xs ∈ A} ∈ U^n`. -/
def MemLift (M : NormalMeasure Ω) (A : Set Ω) : IterUlt M → Prop :=
  Quotient.lift (PreUlt.memLift M A) (fun _ _ hab => propext (PreUlt.memLift_congr M A hab))

theorem memLift_mk_iff (M : NormalMeasure Ω) (A : Set Ω) (a : PreUlt Ω) :
    MemLift M A (IterUlt.mk a) ↔ PreUlt.memLift M A a := Iff.rfl

/-- Every seed `κ_i` tests membership in the measure `M.U` via `MemLift`:
    `κ_i ∈ j(A) ↔ A ∈ M.U`. -/
theorem memLift_seed (M : NormalMeasure Ω) (A : Set Ω) (i : ℕ) :
    MemLift M A (seed (M := M) i) ↔ A ∈ M.U := by
  change prodMem M (i + 1) {xs | xs (Fin.last i) ∈ A} ↔ A ∈ M.U
  rw [prodMem_append1 M i]
  have hset : {p : Fin i → Ω | {w : Ω | append1 p w ∈ {xs | xs (Fin.last i) ∈ A}} ∈ M.U} =
      {p : Fin i → Ω | A ∈ M.U} := by
    ext p
    simp [append1_last]
  rw [hset]
  exact prodMem_const_iff M (A ∈ M.U)

end NamedSubsetLifts

section SeedClique

variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Strong consecutive window theorem: for any `i : ℕ`, any finite family `𝒜 : Finset (Set Ω)`
    of named subsets of `Ω`, and any finite `F` strictly below `seed (i + 2)`, there is a
    responder `h : IterUlt M → IterUlt M` witnessing `EarlierReflect (seed i) (seed (i+1)) (seed (i+2))`
    on `F` that simultaneously preserves and reflects `MemLift M A` for every `A ∈ 𝒜`. -/
theorem seed_window_preserves_memLift (M : NormalMeasure Ω) (i : ℕ)
    (𝒜 : Finset (Set Ω)) (F : Finset (IterUlt M))
    (hF : ∀ x ∈ F, x < seed (M := M) (i + 2)) :
    ∃ h : IterUlt M → IterUlt M,
      (∀ x ∈ F, ∀ y ∈ F, x < y → h x < h y) ∧
      (∀ x ∈ F, x < seed (M := M) i → h x = x) ∧
      (seed (M := M) (i + 1) ∈ F → h (seed (M := M) (i + 1)) = seed (M := M) i) ∧
      (∀ x ∈ F, h x < seed (M := M) (i + 1)) ∧
      (∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F,
        (z < seed (M := M) (i + 2) ∧ T x y z) →
          (h z < seed (M := M) (i + 2) ∧ T (h x) (h y) (h z))) ∧
      (∀ A ∈ 𝒜, ∀ x ∈ F, MemLift M A (h x) ↔ MemLift M A x) := by
  classical
  have hrep : ∀ x ∈ F, ∃ f : (Fin (i + 2) → Ω) → Ω, x = IterUlt.mk (M := M) ⟨i + 2, f⟩ :=
    fun x hx => exists_arity_le_of_lt_seed M (hF x hx)
  let fx (x : IterUlt M) : (Fin (i + 2) → Ω) → Ω :=
    if hx : x ∈ F then (hrep x hx).choose else fun xs => xs (Fin.last (i + 1))
  have hfx_eq : ∀ x (hx : x ∈ F), x = IterUlt.mk (M := M) ⟨i + 2, fx x⟩ := by
    intro x hx
    dsimp only [fx]
    rw [dif_pos hx]
    exact (hrep x hx).choose_spec
  have hrep_i : ∀ x : IterUlt M, x < seed (M := M) i →
      ∃ g : (Fin i → Ω) → Ω, x = IterUlt.mk (M := M) ⟨i, g⟩ :=
    fun _ hx => exists_arity_le_of_lt_seed M hx
  let gx (x : IterUlt M) : (Fin i → Ω) → Ω :=
    if hx : x < seed (M := M) i then (hrep_i x hx).choose else fun _ =>
      (nonempty_of_normalMeasure M).some
  have hgx_eq : ∀ x (hx : x < seed (M := M) i), x = IterUlt.mk (M := M) ⟨i, gx x⟩ := by
    intro x hx
    dsimp only [gx]
    rw [dif_pos hx]
    exact (hrep_i x hx).choose_spec
  have hG_ord : prodMem M (i + 2) {xs | ∀ x ∈ F, ∀ y ∈ F, x < y → fx x xs < fx y xs} := by
    refine prodMem_biInter_finset M F (fun x hx => prodMem_biInter_finset M F (fun y hy => ?_))
    by_cases hxy : x < y
    · have hlt : IterUlt.mk (M := M) ⟨i + 2, fx x⟩ < IterUlt.mk (M := M) ⟨i + 2, fx y⟩ := by
        rw [← hfx_eq x hx, ← hfx_eq y hy]; exact hxy
      have h' := (PreUlt.lt_iff_at M ⟨i + 2, fx x⟩ ⟨i + 2, fx y⟩ le_rfl le_rfl).mp hlt
      exact prodMem_mono M (fun _ hxs _ => hxs) h'
    · exact prodMem_mono M (fun _ _ h => absurd h hxy) (prodMem_univ M (i + 2))
  have hG_fix : prodMem M (i + 2) {xs | ∀ x ∈ F, x < seed (M := M) i →
      fx x xs = liftFn (by omega : i ≤ i + 2) (gx x) xs} := by
    refine prodMem_biInter_finset M F (fun x hx => ?_)
    by_cases hxi : x < seed (M := M) i
    · have heq : PreUlt.equiv M ⟨i + 2, fx x⟩ ⟨i, gx x⟩ :=
        (IterUlt.mk_eq_iff (M := M) ⟨i + 2, fx x⟩ ⟨i, gx x⟩).mp
          ((hfx_eq x hx).symm.trans (hgx_eq x hxi))
      have h' := (PreUlt.equiv_iff_at M ⟨i + 2, fx x⟩ ⟨i, gx x⟩ le_rfl (show i ≤ i + 2 by omega)).mp heq
      exact prodMem_mono M (fun _ hxs _ => hxs) h'
    · exact prodMem_mono M (fun _ _ h => absurd h hxi) (prodMem_univ M (i + 2))
  have hG_b : prodMem M (i + 2) {xs | seed (M := M) (i + 1) ∈ F →
      fx (seed (M := M) (i + 1)) xs = xs (Fin.last (i + 1))} := by
    by_cases hbF : seed (M := M) (i + 1) ∈ F
    · have heq : PreUlt.equiv M ⟨i + 2, fx (seed (M := M) (i + 1))⟩
          ⟨i + 2, fun xs => xs (Fin.last (i + 1))⟩ :=
        (IterUlt.mk_eq_iff (M := M) _ _).mp (hfx_eq _ hbF).symm
      have h' := (PreUlt.equiv_iff_at M ⟨i + 2, fx (seed (M := M) (i + 1))⟩
        ⟨i + 2, fun xs => xs (Fin.last (i + 1))⟩ le_rfl le_rfl).mp heq
      exact prodMem_mono M (fun _ hxs _ => hxs) h'
    · exact prodMem_mono M (fun _ _ h => absurd h hbF) (prodMem_univ M (i + 2))
  have hG_T : prodMem M (i + 2) {xs | ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F,
      T x y z → T (fx x xs) (fx y xs) (fx z xs)} := by
    refine prodMem_biInter_finset M F (fun x hx =>
      prodMem_biInter_finset M F (fun y hy =>
        prodMem_biInter_finset M F (fun z hz => ?_)))
    by_cases hT : T x y z
    · have hTu : PreUlt.relT M ⟨i + 2, fx x⟩ ⟨i + 2, fx y⟩ ⟨i + 2, fx z⟩ := by
        rw [← T_ult_mk_iff, ← hfx_eq x hx, ← hfx_eq y hy, ← hfx_eq z hz]
        exact (T_ult_iff_T M x y z).mpr hT
      have h' := (PreUlt.relT_iff_at M ⟨i + 2, fx x⟩ ⟨i + 2, fx y⟩ ⟨i + 2, fx z⟩ le_rfl le_rfl le_rfl).mp hTu
      exact prodMem_mono M (fun _ hxs _ => hxs) h'
    · exact prodMem_mono M (fun _ _ h => absurd h hT) (prodMem_univ M (i + 2))
  have hG_mem : prodMem M (i + 2) {xs | ∀ A ∈ 𝒜, ∀ x ∈ F,
      fx x xs ∈ A ↔ MemLift M A x} := by
    refine prodMem_biInter_finset M 𝒜 (fun A _ =>
      prodMem_biInter_finset M F (fun x hx => ?_))
    by_cases hAx : MemLift M A x
    · have h' : prodMem M (i + 2) {xs | fx x xs ∈ A} := by
        change PreUlt.memLift M A ⟨i + 2, fx x⟩
        rw [← memLift_mk_iff, ← hfx_eq x hx]; exact hAx
      exact prodMem_mono M (fun _ hxs => ⟨fun _ => hAx, fun _ => hxs⟩) h'
    · have hnot : ¬ prodMem M (i + 2) {xs | fx x xs ∈ A} := by
        change ¬ PreUlt.memLift M A ⟨i + 2, fx x⟩
        rw [← memLift_mk_iff, ← hfx_eq x hx]; exact hAx
      have hcpl := (prodMem_compl_iff M).mpr hnot
      exact prodMem_mono M (fun _ hxs => ⟨fun h => absurd h hxs, fun h => absurd h hAx⟩) hcpl
  let Good : Set (Fin (i + 2) → Ω) :=
    {xs | ∀ x ∈ F, ∀ y ∈ F, x < y → fx x xs < fx y xs} ∩
    {xs | ∀ x ∈ F, x < seed (M := M) i → fx x xs = liftFn (by omega : i ≤ i + 2) (gx x) xs} ∩
    {xs | seed (M := M) (i + 1) ∈ F → fx (seed (M := M) (i + 1)) xs = xs (Fin.last (i + 1))} ∩
    {xs | ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, T x y z → T (fx x xs) (fx y xs) (fx z xs)} ∩
    {xs | ∀ A ∈ 𝒜, ∀ x ∈ F, fx x xs ∈ A ↔ MemLift M A x}
  have hGood : prodMem M (i + 2) Good :=
    prodMem_inter M (prodMem_inter M (prodMem_inter M (prodMem_inter M hG_ord hG_fix) hG_b) hG_T) hG_mem
  have hGood2 : prodMem M i {p | {u | {v | append2 p u v ∈ Good} ∈ M.U} ∈ M.U} :=
    (prodMem_append2 M i Good).mp hGood
  let P (p : Fin i → Ω) : Prop := ∃ u : Ω, {v | append2 p u v ∈ Good} ∈ M.U
  have hP : prodMem M i {p | P p} := by
    refine prodMem_mono M (fun p hp => ?_) hGood2
    obtain ⟨u, hu⟩ := M.U.nonempty_of_mem hp
    exact ⟨u, hu⟩
  let u₀ (p : Fin i → Ω) : Ω :=
    if hp : P p then hp.choose else (nonempty_of_normalMeasure M).some
  let init (q : Fin (i + 1) → Ω) : Fin i → Ω := fun k => q (Fin.castLE (Nat.le_succ i) k)
  let emb (q : Fin (i + 1) → Ω) : Fin (i + 2) → Ω :=
    append2 (init q) (u₀ (init q)) (q (Fin.last i))
  have hEmbGood : prodMem M (i + 1) {q | emb q ∈ Good} := by
    rw [prodMem_append1 M i]
    refine prodMem_mono M (fun p hp => ?_) hP
    have hspec : {v | append2 p (u₀ p) v ∈ Good} ∈ M.U := by
      have hp' : P p := hp
      dsimp only [u₀]
      rw [dif_pos hp']
      exact hp'.choose_spec
    refine Filter.mem_of_superset hspec (fun v hv => ?_)
    have hinit : init (append1 p v) = p := by
      funext k; exact append1_castLE p v k
    have hlast : append1 p v (Fin.last i) = v := append1_last p v
    change append2 (init (append1 p v)) (u₀ (init (append1 p v))) (append1 p v (Fin.last i)) ∈ Good
    rw [hinit, hlast]
    exact hv
  let h : IterUlt M → IterUlt M := fun x =>
    IterUlt.mk ⟨i + 1, fun q => fx x (emb q)⟩
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hxy
    change PreUlt.lt M ⟨i + 1, fun q => fx x (emb q)⟩ ⟨i + 1, fun q => fx y (emb q)⟩
    rw [PreUlt.lt_iff_at M ⟨i + 1, fun q => fx x (emb q)⟩ ⟨i + 1, fun q => fx y (emb q)⟩ le_rfl le_rfl]
    exact prodMem_mono M (fun q hq => hq.1.1.1.1 x hx y hy hxy) hEmbGood
  · intro x hx hxi
    have hGoal : IterUlt.mk (M := M) ⟨i + 1, fun q => fx x (emb q)⟩ =
        IterUlt.mk (M := M) ⟨i, gx x⟩ := by
      apply Quotient.sound
      change PreUlt.equiv M ⟨i + 1, fun q => fx x (emb q)⟩ ⟨i, gx x⟩
      rw [PreUlt.equiv_iff_at M ⟨i + 1, fun q => fx x (emb q)⟩ ⟨i, gx x⟩ le_rfl (Nat.le_succ i)]
      refine prodMem_mono M (fun q hq => ?_) hEmbGood
      change fx x (emb q) = gx x (init q)
      have h1 := hq.1.1.1.2 x hx hxi
      rw [h1]
      change gx x (fun k => emb q (Fin.castLE (by omega) k)) = gx x (init q)
      congr 1
      funext k
      exact append2_castLE (init q) (u₀ (init q)) (q (Fin.last i)) k
    exact hGoal.trans (hgx_eq x hxi).symm
  · intro hbF
    apply Quotient.sound
    change PreUlt.equiv M ⟨i + 1, fun q => fx (seed (M := M) (i + 1)) (emb q)⟩
      ⟨i + 1, fun q => q (Fin.last i)⟩
    rw [PreUlt.equiv_iff_at M ⟨i + 1, fun q => fx (seed (M := M) (i + 1)) (emb q)⟩
      ⟨i + 1, fun q => q (Fin.last i)⟩ le_rfl le_rfl]
    refine prodMem_mono M (fun q hq => ?_) hEmbGood
    change fx (seed (M := M) (i + 1)) (emb q) = q (Fin.last i)
    rw [hq.1.1.2 hbF]
    exact append2_last (init q) (u₀ (init q)) (q (Fin.last i))
  · intro x _
    exact arity_le_lt_seed M (fun q => fx x (emb q))
  · intro x hx y hy z hz hold
    refine ⟨(arity_le_lt_seed M (fun q => fx z (emb q))).trans
      (seed_strictMono M (Nat.lt_succ_self (i + 1))), ?_⟩
    rw [← T_ult_iff_T M]
    change PreUlt.relT M ⟨i + 1, fun q => fx x (emb q)⟩ ⟨i + 1, fun q => fx y (emb q)⟩
      ⟨i + 1, fun q => fx z (emb q)⟩
    rw [PreUlt.relT_iff_at M ⟨i + 1, fun q => fx x (emb q)⟩ ⟨i + 1, fun q => fx y (emb q)⟩
      ⟨i + 1, fun q => fx z (emb q)⟩ le_rfl le_rfl le_rfl]
    exact prodMem_mono M (fun q hq => hq.1.2 x hx y hy z hz hold.2) hEmbGood
  · intro A hA x hx
    change prodMem M (i + 1) {q | fx x (emb q) ∈ A} ↔ MemLift M A x
    constructor
    · intro hmem
      obtain ⟨q, hq⟩ := prodMem_nonempty M (prodMem_inter M hmem hEmbGood)
      exact (hq.2.2 A hA x hx).mp hq.1
    · intro hAx
      exact prodMem_mono M (fun q hq => (hq.2 A hA x hx).mpr hAx) hEmbGood

/-- Consecutive seed triples belong to `RecursiveTriples.T`. -/
theorem seed_window (M : NormalMeasure Ω) (i : ℕ) :
    T (seed (M := M) i) (seed (M := M) (i + 1)) (seed (M := M) (i + 2)) := by
  rw [unfold_T]
  refine ⟨seed_strictMono M (Nat.lt_succ_self i), seed_strictMono M (Nat.lt_succ_self (i + 1)),
    fun F hF => ?_⟩
  obtain ⟨h, h1, h2, h3, h4, h5, _⟩ := seed_window_preserves_memLift M i ∅ F hF
  exact ⟨h, h1, h2, h3, h4, h5⟩

/-- **Main Theorem (TRIPLES, Seed Clique)**: The seeds `κ_0 < κ_1 < κ_2 < ...` of an
    iterated normal measure form a complete `T`-clique: every strictly increasing triple
    `i < j < k` satisfies `T (seed i) (seed j) (seed k)`. -/
theorem seed_clique (M : NormalMeasure Ω) :
    ∀ i j k : ℕ, i < j → j < k →
      T (seed (M := M) i) (seed (M := M) j) (seed (M := M) k) :=
  RoadmapTriples.windows (seed (M := M)) (seed_strictMono M) (seed_window M)

/-- Exact characterization of `T` on the seed sequence: `T (seed i) (seed j) (seed k)`
    holds if and only if `i < j < k`. -/
theorem seed_T_iff (M : NormalMeasure Ω) (i j k : ℕ) :
    T (seed (M := M) i) (seed (M := M) j) (seed (M := M) k) ↔ i < j ∧ j < k := by
  constructor
  · intro hT
    have hER := (unfold_T _ _ _).mp hT
    exact ⟨(seed_strictMono M).lt_iff_lt.mp hER.1, (seed_strictMono M).lt_iff_lt.mp hER.2.1⟩
  · rintro ⟨hij, hjk⟩
    exact seed_clique M i j k hij hjk

end SeedClique

section FactorMapsAndSeparation

variable {Ω : Type u} [LinearOrder Ω]

/-- Slot-shift on representatives along a strictly increasing map `φ : ℕ → ℕ`. -/
def PreUlt.shift (φ : ℕ → ℕ) (hφ : StrictMono φ) (a : PreUlt Ω) : PreUlt Ω :=
  ⟨φ a.arity, fun xs => a.fn (fun k : Fin a.arity => xs ⟨φ k.1, hφ k.2⟩)⟩

theorem PreUlt.shift_congr (M : NormalMeasure Ω) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    {a b : PreUlt Ω} (hab : PreUlt.equiv M a b) :
    PreUlt.equiv M (PreUlt.shift φ hφ a) (PreUlt.shift φ hφ b) := by
  let N := max a.arity b.arity
  have ha : a.arity ≤ N := le_max_left _ _
  have hb : b.arity ≤ N := le_max_right _ _
  have hhab := (PreUlt.equiv_iff_at M a b ha hb).mp hab
  let g : Fin N → Fin (φ N) := fun k => ⟨φ k.1, hφ k.2⟩
  have hg : StrictMono g := fun _ _ h => hφ h
  rw [PreUlt.equiv_iff_at M _ _ (hφ.monotone ha) (hφ.monotone hb)]
  exact (prodMem_preimage_strictMono M hg).mpr hhab

/-- Functorial elementary factor embedding `j_φ : IterUlt M → IterUlt M` induced by
    any strictly increasing slot map `φ : ℕ → ℕ`. -/
def shift (M : NormalMeasure Ω) (φ : ℕ → ℕ) (hφ : StrictMono φ) : IterUlt M → IterUlt M :=
  Quotient.lift (fun a => IterUlt.mk (PreUlt.shift φ hφ a))
    (fun _ _ hab => Quotient.sound (PreUlt.shift_congr M φ hφ hab))

theorem shift_mk (M : NormalMeasure Ω) (φ : ℕ → ℕ) (hφ : StrictMono φ) (a : PreUlt Ω) :
    shift M φ hφ (IterUlt.mk a) = IterUlt.mk (PreUlt.shift φ hφ a) := rfl

theorem shift_lt_iff (M : NormalMeasure Ω) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (x y : IterUlt M) :
    shift M φ hφ x < shift M φ hφ y ↔ x < y := by
  refine Quotient.inductionOn₂ x y (fun a b => ?_)
  let N := max a.arity b.arity
  have ha : a.arity ≤ N := le_max_left _ _
  have hb : b.arity ≤ N := le_max_right _ _
  change PreUlt.lt M (PreUlt.shift φ hφ a) (PreUlt.shift φ hφ b) ↔ PreUlt.lt M a b
  rw [PreUlt.lt_iff_at M _ _ (hφ.monotone ha) (hφ.monotone hb), PreUlt.lt_iff_at M a b ha hb]
  let g : Fin N → Fin (φ N) := fun k => ⟨φ k.1, hφ k.2⟩
  have hg : StrictMono g := fun _ _ h => hφ h
  exact prodMem_preimage_strictMono M hg (S := {xs | liftFn ha a.fn xs < liftFn hb b.fn xs})

theorem shift_strictMono (M : NormalMeasure Ω) (φ : ℕ → ℕ) (hφ : StrictMono φ) :
    StrictMono (shift M φ hφ) := fun x y hxy => (shift_lt_iff M φ hφ x y).mpr hxy

theorem shift_seed (M : NormalMeasure Ω) (φ : ℕ → ℕ) (hφ : StrictMono φ) (i : ℕ) :
    shift M φ hφ (seed (M := M) i) = seed (M := M) (φ i) := by
  apply Quotient.sound
  change PreUlt.equiv M (PreUlt.shift φ hφ ⟨i + 1, fun xs => xs (Fin.last i)⟩)
    ⟨φ i + 1, fun xs => xs (Fin.last (φ i))⟩
  have hle : φ i + 1 ≤ φ (i + 1) := Nat.succ_le_of_lt (hφ (Nat.lt_succ_self i))
  rw [PreUlt.equiv_iff_at M _ _ le_rfl hle]
  exact prodMem_mono M (fun _ _ => rfl) (prodMem_univ M (φ (i + 1)))

theorem shift_fix_lt_seed (M : NormalMeasure Ω) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (i : ℕ) (hfix : ∀ k < i, φ k = k) {α : IterUlt M} (hα : α < seed (M := M) i) :
    shift M φ hφ α = α := by
  obtain ⟨f, rfl⟩ := exists_arity_le_of_lt_seed M hα
  apply Quotient.sound
  change PreUlt.equiv M (PreUlt.shift φ hφ ⟨i, f⟩) ⟨i, f⟩
  rw [PreUlt.equiv_iff_at M _ _ le_rfl (hφ.id_le i)]
  refine prodMem_mono M (fun xs _ => ?_) (prodMem_univ M (φ i))
  change f (fun k : Fin i => xs ⟨φ k.1, hφ k.2⟩) = f (fun k : Fin i => xs (Fin.castLE (hφ.id_le i) k))
  congr 1
  funext k
  congr 1
  apply Fin.ext
  exact hfix k.1 k.2

theorem shift_memLift_iff (M : NormalMeasure Ω) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (A : Set Ω) (x : IterUlt M) :
    MemLift M A (shift M φ hφ x) ↔ MemLift M A x := by
  refine Quotient.inductionOn x (fun a => ?_)
  change prodMem M (φ a.arity) {xs | a.fn (fun k => xs ⟨φ k.1, hφ k.2⟩) ∈ A} ↔
    prodMem M a.arity {ys | a.fn ys ∈ A}
  let g : Fin a.arity → Fin (φ a.arity) := fun k => ⟨φ k.1, hφ k.2⟩
  have hg : StrictMono g := fun _ _ h => hφ h
  exact prodMem_preimage_strictMono M hg (S := {ys | a.fn ys ∈ A})

theorem shift_T_iff [WellFoundedLT Ω] (M : NormalMeasure Ω) (φ : ℕ → ℕ) (hφ : StrictMono φ)
    (a b c : IterUlt M) :
    T (shift M φ hφ a) (shift M φ hφ b) (shift M φ hφ c) ↔ T a b c := by
  rw [← T_ult_iff_T M, ← T_ult_iff_T M]
  refine Quotient.inductionOn₃ a b c (fun a' b' c' => ?_)
  let N := max (max a'.arity b'.arity) c'.arity
  have ha : a'.arity ≤ N := (le_max_left _ _).trans (le_max_left _ _)
  have hb : b'.arity ≤ N := (le_max_right _ _).trans (le_max_left _ _)
  have hc : c'.arity ≤ N := le_max_right _ _
  change PreUlt.relT M (PreUlt.shift φ hφ a') (PreUlt.shift φ hφ b') (PreUlt.shift φ hφ c') ↔
    PreUlt.relT M a' b' c'
  rw [PreUlt.relT_iff_at M _ _ _ (hφ.monotone ha) (hφ.monotone hb) (hφ.monotone hc),
      PreUlt.relT_iff_at M a' b' c' ha hb hc]
  let g : Fin N → Fin (φ N) := fun k => ⟨φ k.1, hφ k.2⟩
  have hg : StrictMono g := fun _ _ h => hφ h
  exact prodMem_preimage_strictMono M hg
    (S := {xs | T (liftFn ha a'.fn xs) (liftFn hb b'.fn xs) (liftFn hc c'.fn xs)})

theorem shift_id (M : NormalMeasure Ω) (x : IterUlt M) :
    shift M id strictMono_id x = x := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  change PreUlt.equiv M (PreUlt.shift id strictMono_id a) a
  rw [PreUlt.equiv_iff_at M (PreUlt.shift id strictMono_id a) a le_rfl le_rfl]
  exact prodMem_mono M (fun _ _ => rfl) (prodMem_univ M a.arity)

theorem shift_comp (M : NormalMeasure Ω) (φ ψ : ℕ → ℕ)
    (hφ : StrictMono φ) (hψ : StrictMono ψ) (x : IterUlt M) :
    shift M (φ ∘ ψ) (hφ.comp hψ) x = shift M φ hφ (shift M ψ hψ x) := by
  refine Quotient.inductionOn x (fun a => ?_)
  apply Quotient.sound
  change PreUlt.equiv M (PreUlt.shift (φ ∘ ψ) (hφ.comp hψ) a)
    (PreUlt.shift φ hφ (PreUlt.shift ψ hψ a))
  rw [PreUlt.equiv_iff_at M (PreUlt.shift (φ ∘ ψ) (hφ.comp hψ) a)
    (PreUlt.shift φ hφ (PreUlt.shift ψ hψ a)) le_rfl le_rfl]
  exact prodMem_mono M (fun _ _ => rfl) (prodMem_univ M (φ (ψ a.arity)))

/-- **Measure-blindness of pure `T` on seeds**: the `T`-table on the seed sequence
    `κ_0 < κ_1 < ...` is identical for any two normal measures `M₁, M₂` on `(Ω, <)`. -/
theorem seed_table_measure_blind [WellFoundedLT Ω] (M₁ M₂ : NormalMeasure Ω) (i j k : ℕ) :
    T (seed (M := M₁) i) (seed (M := M₁) j) (seed (M := M₁) k) ↔
      T (seed (M := M₂) i) (seed (M := M₂) j) (seed (M := M₂) k) := by
  rw [seed_T_iff M₁, seed_T_iff M₂]

/-- **Exact separation criterion**: two normal measures `M₁, M₂` on `(Ω, <)` agree as
    ultrafilters if and only if their lifted unary subset predicates `MemLift M A` agree
    on `seed i` (equivalently on `seed 0`, or on all seeds) for every `A : Set Ω`. -/
theorem measures_eq_iff_memLift_seed (M₁ M₂ : NormalMeasure Ω) (i : ℕ) :
    M₁.U = M₂.U ↔ ∀ A : Set Ω,
      MemLift M₁ A (seed (M := M₁) i) ↔ MemLift M₂ A (seed (M := M₂) i) := by
  constructor
  · intro h A
    rw [memLift_seed M₁, memLift_seed M₂, h]
  · intro h
    ext A
    rw [← memLift_seed M₁ A i, ← memLift_seed M₂ A i]
    exact h A

/-- **Single named subset test suffices to separate any two distinct measures**:
    whenever `M₁.U ≠ M₂.U`, there exists a single named subset `A : Set Ω` whose lifted
    unary predicate `MemLift M A` holds at every seed of `M₁` and fails at every seed of `M₂`. -/
theorem exists_separating_subset_test (M₁ M₂ : NormalMeasure Ω) (hne : M₁.U ≠ M₂.U) :
    ∃ A : Set Ω, ∀ i : ℕ,
      MemLift M₁ A (seed (M := M₁) i) ∧ ¬ MemLift M₂ A (seed (M := M₂) i) := by
  have hex : ∃ B : Set Ω, ¬ (B ∈ M₁.U ↔ B ∈ M₂.U) := by
    by_contra hall
    push Not at hall
    apply hne
    ext B
    exact hall B
  obtain ⟨B, hB⟩ := hex
  by_cases h1 : B ∈ M₁.U
  · have h2 : B ∉ M₂.U := fun h2 => hB ⟨fun _ => h2, fun _ => h1⟩
    exact ⟨B, fun i => ⟨(memLift_seed M₁ B i).mpr h1, fun h => h2 ((memLift_seed M₂ B i).mp h)⟩⟩
  · have h2 : B ∈ M₂.U := by
      by_contra h2
      exact hB ⟨fun h => absurd h h1, fun h => absurd h h2⟩
    have h1c : Bᶜ ∈ M₁.U := (Ultrafilter.compl_mem_iff_notMem).mpr h1
    have h2c : Bᶜ ∉ M₂.U := fun h => (Ultrafilter.compl_mem_iff_notMem).mp h h2
    exact ⟨Bᶜ, fun i => ⟨(memLift_seed M₁ Bᶜ i).mpr h1c, fun h => h2c ((memLift_seed M₂ Bᶜ i).mp h)⟩⟩

end FactorMapsAndSeparation

#print axioms LogicUnity.CrossRepo.TriplesMeasureSeeds.T_ult_iff_T
#print axioms LogicUnity.CrossRepo.TriplesMeasureSeeds.seed_window_preserves_memLift
#print axioms LogicUnity.CrossRepo.TriplesMeasureSeeds.seed_window
#print axioms LogicUnity.CrossRepo.TriplesMeasureSeeds.seed_clique
#print axioms LogicUnity.CrossRepo.TriplesMeasureSeeds.seed_T_iff
#print axioms LogicUnity.CrossRepo.TriplesMeasureSeeds.shift_T_iff
#print axioms LogicUnity.CrossRepo.TriplesMeasureSeeds.shift_memLift_iff
#print axioms LogicUnity.CrossRepo.TriplesMeasureSeeds.seed_table_measure_blind
#print axioms LogicUnity.CrossRepo.TriplesMeasureSeeds.measures_eq_iff_memLift_seed
#print axioms LogicUnity.CrossRepo.TriplesMeasureSeeds.exists_separating_subset_test

end LogicUnity.CrossRepo.TriplesMeasureSeeds
