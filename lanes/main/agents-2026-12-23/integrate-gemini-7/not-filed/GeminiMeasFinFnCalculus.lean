import LogicUnity.CrossRepo.RoadCrossRootMainMeasTermIter
import LogicUnity.CrossRepo.RoadCrossRootMainMeasMemUndec

/-!
# Unified theorem for one-measure calculi with order, points, and finitely many functions

Let `V` be a normal measure on `κ = place c` for `L_δ[V]` (`hE : Ample (typeLT A)`, `H : NormalAt V (place c) (typeLT A)`),
and let `F` be a finite list of functions `κ^{a_r} → κ` in `L_δ[V]` (`F.fn r ∈ (inM hE H).fn (ar[r])`).

This module settles all four parts of Row 22 of `BLOCKED-OPUS56.md`:

1. **General setting (`fnLevel`, `closedFnLevel`)**: finite relational patterns `FnPat` with strict order,
   optional point/non-point tags, and graph equations of `F`, interpreted in `KI hE H I` and in the term hull
   `TermHull hE H F I`, with embeddings `kmap hE H hσ`.
2. **Recovery and least copies**:
   - `fnLevel_carries_eq_kmap_on_terms`: every map carrying copies to copies agrees with `kmap hE H hσ`
     on every term-named element.
   - `closedFnLevel_recover`: on `TermHull hE H F I`, recovery holds unconditionally for every `F` and all worlds `I, J`.
   - `fnLevel_not_least_general`: on unrestricted graph patterns, least copies fail even for a single unary function
     `f(0) = 3, f(1) = 2, f(x) = 0 (x ≥ 2)` in every world `I`.
   - `closedPat_leastCopy` (using `kmap_shift`): for every `F` and every `Good` order `I`, every occurring closed
     (term-generated) pattern has a unique pointwise-least copy in both `TermHull hE H F I` and full `KI hE H I`,
     given by evaluating its syntactic terms at the least strictly increasing tuple `ι_r : Fin r → I`.
   - `closedFnLevel_least_iff_good`: `(closedFnLevel hE H F).Least I ↔ MainBench.Good I.I`.
   - `term_is_leastCopy_value`: conversely, every term evaluated at `ι_r` is a value of the least copy of an explicit
     closed pattern.
3. **Exact criterion for `Passes` and examples for/against**:
   - `closedFnLevel_good_passes_iff`: over `Good` linear orders, `(closedFnLevelGood hE H F).Passes ↔ ComputablePred (DAGTermLE hE H F)`.
   - Positive examples (`Passes` holds): `F_empty` (`[]`) and `F_succ` (`[succ]`).
   - Negative example (`Passes` fails unconditionally): `F_halt` (`[0, succ, f_halt]` built in `L_δ[V]` from `Kv 0`).
4. **What the calculus sees of the measure `V`**:
   - `termLE_iff_al`: `TermLE` is completely determined by the product-measure `Al` answers to term inequalities on `κ^r`.
   - `same_termLE_same_calculus`: two measures with the same `TermLE` on `F` yield identical occurring closed patterns
     and identical order on least-copy values in every world.
   - `sees_measure_set`, `separates_measures`: for any `B ⊆ κ` in `L_δ[V]`, the single unary function
     `f_B(x) = if x ∈ B then x else 0` yields a 1-node closed pattern occurring in any nonempty `I` iff `B ∈ V`,
     separating any two measures that disagree on a set in `L_δ[V] ∩ L_δ[V']`.
-/

namespace LogicUnity.CrossRepo.GeminiMeasFinFnCalculus

open Set Ordinal Filter
open LogicUnity.CrossRepo.MainCoitPart
open LogicUnity.CrossRepo.MainBench

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### Section 1: Abstract `Measured` helpers & `knmEquiv` -/

section MeasuredHelpers
variable {Ω : Type u} [LinearOrder Ω] (M : Measured Ω)

open Classical in
/-- Piecewise definition of a function in `M.fn n` using definable choice. -/
theorem fn_ite (ch : M.Choice) {n : ℕ} {R : Set (Fin n → Ω)} (hR : R ∈ M.rel n)
    {f g : (Fin n → Ω) → Ω} (hf : f ∈ M.fn n) (hg : g ∈ M.fn n) :
    (fun s => if s ∈ R then f s else g s) ∈ M.fn n := by
  let R' : Set (Fin (n+1) → Ω) := {u : Fin (n+1) → Ω | u ∘ Fin.castSucc ∈ R}
  have hR' : R' ∈ M.rel (n+1) := M.pull hR (fun i => M.coord i.castSucc)
  have hf' : (fun u : Fin (n+1) → Ω => f (u ∘ Fin.castSucc)) ∈ M.fn (n+1) := M.comp hf (fun i => M.coord i.castSucc)
  have hg' : (fun u : Fin (n+1) → Ω => g (u ∘ Fin.castSucc)) ∈ M.fn (n+1) := M.comp hg (fun i => M.coord i.castSucc)
  let Q1 : Set (Fin (n+1) → Ω) := R' ∩ {u | u (Fin.last n) = f (u ∘ Fin.castSucc)}
  let Q2 : Set (Fin (n+1) → Ω) := R'ᶜ ∩ {u | u (Fin.last n) = g (u ∘ Fin.castSucc)}
  have hQ1 : Q1 ∈ M.rel (n+1) := M.inter hR' (M.eq_mem (M.coord (Fin.last n)) hf')
  have hQ2 : Q2 ∈ M.rel (n+1) := M.inter (M.compl hR') (M.eq_mem (M.coord (Fin.last n)) hg')
  let Q : Set (Fin (n+1) → Ω) := (Q1ᶜ ∩ Q2ᶜ)ᶜ
  have hQ : Q ∈ M.rel (n+1) := M.compl (M.inter (M.compl hQ1) (M.compl hQ2))
  obtain ⟨h, hh, eh⟩ := ch hQ
  have eqh : h = fun s => if s ∈ R then f s else g s := by
    funext s
    have hsn_c : ∀ a, sn s a ∘ Fin.castSucc = s := fun a => funext fun i => by simp [sn]
    have hsn_l : ∀ a, sn s a (Fin.last n) = a := fun a => by simp [sn]
    have hsn : sn s (if s ∈ R then f s else g s) ∈ Q := by
      by_cases hs : s ∈ R
      · intro h1; exact h1.1 ⟨by simpa [R', hsn_c] using hs, by simp [hsn_c, hsn_l, hs]⟩
      · intro h1; exact h1.2 ⟨by simpa [R', hsn_c] using hs, by simp [hsn_c, hsn_l, hs]⟩
    have hsh := eh s _ hsn
    by_cases hs : s ∈ R
    · rw [if_pos hs]
      by_contra hne
      apply hsh
      refine ⟨?_, ?_⟩
      · rintro ⟨_, h2⟩; exact hne (by simpa [hsn_c, hsn_l] using h2)
      · rintro ⟨h1, _⟩; exact h1 (by simpa [R', hsn_c] using hs)
    · rw [if_neg hs]
      by_contra hne
      apply hsh
      refine ⟨?_, ?_⟩
      · rintro ⟨h1, _⟩; exact hs (by simpa [R', hsn_c] using h1)
      · rintro ⟨_, h2⟩; exact hne (by simpa [hsn_c, hsn_l] using h2)
  rwa [← eqh]

/-- Finite conjunction of `M.ae` properties over `Fin m`. -/
theorem ae_fin_all {I : Type u} [LinearOrder I] : ∀ {m : ℕ} {P : Fin m → Set (I → Ω)},
    (∀ k, M.ae (P k)) → M.ae {s | ∀ k, s ∈ P k}
  | 0, _, _ => ae_of_forall _ fun _ k => k.elim0
  | m + 1, P, h => by
    have h0 := h (Fin.last m)
    have hrest : M.ae {s | ∀ k : Fin m, s ∈ P k.castSucc} := ae_fin_all (fun k => h k.castSucc)
    exact AE.mono (AE.inter h0 hrest) fun s ⟨hs0, hsr⟩ k =>
      Fin.lastCases hs0 hsr k

/-- The strict successor function on a well-ordered `Ω` with no maximum, in `M.fn 1`. -/
theorem ex_fn_succ [WellFoundedLT Ω] (ch : M.Choice) :
    ∃ sc : Ω → Ω, (fun s : Fin 1 → Ω => sc (s 0)) ∈ M.fn 1 ∧ ∀ x, x < sc x ∧ ∀ y, x < y → sc x ≤ y := by
  let E : Set (Fin 3 → Ω) := {u | u 0 < u 2} ∩ {u | u 2 < u 1}
  have hE : E ∈ M.rel 3 := M.inter (M.lt (M.coord 0) (M.coord 2)) (M.lt (M.coord 2) (M.coord 1))
  let R : Set (Fin 2 → Ω) := {u | u 0 < u 1} ∩ ({u | ∃ z, sn u z ∈ E}ᶜ)
  have hR : R ∈ M.rel 2 := M.inter (M.lt (M.coord 0) (M.coord 1)) (M.compl (Measured.ex_rel ch hE))
  obtain ⟨f, hf, ef⟩ := ch hR
  refine ⟨fun x => f ![x], ?_, fun x => ?_⟩
  · refine cast (congrArg (· ∈ M.fn 1) (funext fun s => ?_)) hf
    congr 1; funext i; fin_cases i; rfl
  · have hne : {y : Ω | x < y}.Nonempty := Filter.nonempty_of_mem (M.tail x)
    obtain ⟨m, hm, hmin⟩ := WellFounded.has_min (r := ((· < ·) : Ω → Ω → Prop)) wellFounded_lt _ hne
    have hsm : sn (![x] : Fin 1 → Ω) m ∈ R := by
      refine ⟨?_, ?_⟩
      · simpa [sn] using hm
      · rintro ⟨z, hz1, hz2⟩
        simp only [sn] at hz1 hz2
        exact hmin z hz1 hz2
    have hsf := ef ![x] m hsm
    refine ⟨?_, fun y hy => ?_⟩
    · simpa [sn] using hsf.1
    · by_contra hlt
      exact hsf.2 ⟨y, by simpa [sn] using hy, by simpa [sn] using not_le.mp hlt⟩

end MeasuredHelpers

/-! ### Section 2: `knmEquiv` and lifted operations `opF` on `KI hE H I` -/

section LiftOps
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

theorem inM_choice : (inM hE H).Choice :=
  inner_choice ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2

theorem inM_const : (inM hE H).Constants :=
  inner_const ((normalAt_iff hE).mp H).1 hE ((normalAt_iff hE).mp H).2

section Iso
variable {I J : Type u} [LinearOrder I] [LinearOrder J]

/-- Map from `(inM hE H).Iter I` to `KI hE H I`. -/
noncomputable def fromIter (p : (inM hE H).Iter I) : KI hE H I :=
  knm hE H ((inM hE H).nm_mem p)

theorem fromIter_le (p q : (inM hE H).Iter I) :
    fromIter hE H p ≤ fromIter hE H q ↔ p ≤ q := by
  unfold fromIter
  rw [knm_le, Measured.el_nm, Measured.el_nm]

theorem fromIter_el {f : (I → Iio c) → Iio c} (hf : f ∈ (inM hE H).names I) :
    fromIter hE H ((inM hE H).el f hf) = knm hE H hf := by
  refine le_antisymm ?_ ?_
  · exact (knm_le hE H _ _).mpr (by rw [Measured.el_nm])
  · exact (knm_le hE H _ _).mpr (by rw [Measured.el_nm])

theorem fromIter_surj : Function.Surjective (fromIter hE H (I := I)) := by
  intro x
  obtain ⟨f, hf, rfl⟩ := knm_onto hE H x
  exact ⟨(inM hE H).el f hf, fromIter_el hE H hf⟩

theorem fromIter_inj : Function.Injective (fromIter hE H (I := I)) := by
  intro p q h
  exact le_antisymm ((fromIter_le hE H p q).mp h.le) ((fromIter_le hE H q p).mp h.ge)

/-- Order isomorphism between `(inM hE H).Iter I` and `KI hE H I`. -/
noncomputable def knmEquiv : (inM hE H).Iter I ≃o KI hE H I where
  toEquiv := Equiv.ofBijective (fromIter hE H) ⟨fromIter_inj hE H, fromIter_surj hE H⟩
  map_rel_iff' := fun {p q} => fromIter_le hE H p q

theorem knmEquiv_el {f : (I → Iio c) → Iio c} (hf : f ∈ (inM hE H).names I) :
    knmEquiv hE H ((inM hE H).el f hf) = knm hE H hf :=
  fromIter_el hE H hf

theorem knmEquiv_seed (i : I) :
    knmEquiv hE H ((inM hE H).seed i) = kpt hE H i := by
  change fromIter hE H ((inM hE H).el _ ((inM hE H).coord_names i)) = kpt hE H i
  rw [fromIter_el]
  refine Subtype.ext ?_
  exact (cl_eq hE H).mpr (ae_of_forall _ fun _ => rfl)

theorem knmEquiv_ext {σ : I → J} (hσ : StrictMono σ) (p : (inM hE H).Iter I) :
    knmEquiv hE H ((inM hE H).ext hσ p) = kmap hE H hσ (knmEquiv hE H p) := by
  obtain ⟨n, f, a, hf, -, rfl⟩ := (inM hE H).name_increasing p
  rw [Measured.ext_el, knmEquiv_el, knmEquiv_el]
  refine Subtype.ext ?_
  exact (cl_eq hE H).mpr (ae_of_forall _ fun _ => rfl)

theorem knmEquiv_symm_kmap {σ : I → J} (hσ : StrictMono σ) (x : KI hE H I) :
    (knmEquiv hE H).symm (kmap hE H hσ x) = (inM hE H).ext hσ ((knmEquiv hE H).symm x) := by
  apply (knmEquiv hE H).injective
  rw [OrderIso.apply_symm_apply, knmEquiv_ext, OrderIso.apply_symm_apply]

theorem knmEquiv_symm_kpt (i : I) :
    (knmEquiv hE H).symm (kpt hE H i) = (inM hE H).seed i := by
  apply (knmEquiv hE H).injective
  rw [OrderIso.apply_symm_apply, knmEquiv_seed]

end Iso

/-- A finite list of functions `κ^{ar[r]} → κ` in `L_δ[V]` (i.e. in `inM hE H`). -/
structure FnList (ar : List ℕ) where
  fn : (r : Fin ar.length) → (Fin (ar.get r) → Iio c) → Iio c
  mem : ∀ r, fn r ∈ (inM hE H).fn (ar.get r)

section OpF
variable {ar : List ℕ} (F : FnList hE H ar) {I J : Type u} [LinearOrder I] [LinearOrder J]

/-- Lifted operation on `(inM hE H).Iter I`. -/
noncomputable def opFIter (r : Fin ar.length) (v : Fin (ar.get r) → (inM hE H).Iter I) : (inM hE H).Iter I :=
  (inM hE H).el _ ((inM hE H).comp_names (F.mem r) (fun k => (inM hE H).nm (v k)) fun k => (inM hE H).nm_mem (v k))

/-- Lifted operation on `KI hE H I`. -/
noncomputable def opF (I : Type u) [LinearOrder I] (r : Fin ar.length) (v : Fin (ar.get r) → KI hE H I) : KI hE H I :=
  knmEquiv hE H (opFIter hE H F r fun k => (knmEquiv hE H).symm (v k))

theorem ext_opFIter {σ : I → J} (hσ : StrictMono σ) (r : Fin ar.length) (v : Fin (ar.get r) → (inM hE H).Iter I) :
    (inM hE H).ext hσ (opFIter hE H F r v) = opFIter hE H F r (fun k => (inM hE H).ext hσ (v k)) := by
  unfold opFIter
  rw [Measured.ext_el, Measured.el_eq]
  have all : (inM hE H).ae {s : J → Iio c | ∀ k, (inM hE H).nm ((inM hE H).ext hσ (v k)) s = (inM hE H).nm (v k) (s ∘ σ)} :=
    ae_fin_all (inM hE H) fun k => (inM hE H).nm_el _
  exact AE.mono all fun s hs => congrArg (F.fn r) (funext fun k => (hs k).symm)

/-- Every index-induced map `kmap hE H hσ` commutes with every operation in `F`. -/
theorem kmap_opF {σ : I → J} (hσ : StrictMono σ) (r : Fin ar.length) (v : Fin (ar.get r) → KI hE H I) :
    kmap hE H hσ (opF hE H F I r v) = opF hE H F J r (kmap hE H hσ ∘ v) := by
  unfold opF
  rw [← knmEquiv_ext, ext_opFIter]
  congr 1; congr 1; funext k
  exact (knmEquiv_symm_kmap hE H hσ (v k)).symm

/-- `opF` applied to named elements has the composed name. -/
theorem opF_knm (r : Fin ar.length) {fs : Fin (ar.get r) → (I → Iio c) → Iio c}
    (hfs : ∀ k, fs k ∈ (inM hE H).names I) :
    opF hE H F I r (fun k => knm hE H (hfs k)) =
      knm hE H ((inM hE H).comp_names (F.mem r) fs hfs) := by
  unfold opF opFIter
  rw [knmEquiv_el]
  have h1 : ∀ k, (knmEquiv hE H).symm (knm hE H (hfs k)) = (inM hE H).el (fs k) (hfs k) := by
    intro k; apply (knmEquiv hE H).injective; rw [OrderIso.apply_symm_apply, knmEquiv_el]
  simp only [h1]
  rw [← knmEquiv_el, ← knmEquiv_el]
  congr 1
  rw [Measured.el_eq]
  have all : (inM hE H).ae {s : I → Iio c | ∀ k, (inM hE H).nm ((inM hE H).el (fs k) (hfs k)) s = fs k s} :=
    ae_fin_all (inM hE H) fun k => (inM hE H).nm_el (hfs k)
  exact AE.mono all fun s hs => congrArg (F.fn r) (funext hs)

end OpF
end LiftOps

/-! ### Section 3: Terms, Term Hull, and `TermLE` -/

/-- Tree terms over function signature `ar` with variables in `α`. -/
inductive FTerm (ar : List ℕ) (α : Type*)
  | var (a : α) : FTerm ar α
  | app (r : Fin ar.length) (args : Fin (ar.get r) → FTerm ar α) : FTerm ar α

namespace FTerm
variable {ar : List ℕ}

def map {α β : Type*} (f : α → β) : FTerm ar α → FTerm ar β
  | .var a => .var (f a)
  | .app r args => .app r (fun k => (args k).map f)

theorem map_comp {α β γ : Type*} (f : α → β) (g : β → γ) : ∀ t : FTerm ar α,
    (t.map f).map g = t.map (g ∘ f)
  | .var _ => rfl
  | .app r args => by simp [map, map_comp]

theorem map_id {α : Type*} : ∀ t : FTerm ar α, t.map id = t
  | .var _ => rfl
  | .app r args => by simp [map, map_id]

end FTerm

section TermEval
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {ar : List ℕ} (F : FnList hE H ar)

/-- Evaluate a term in `KI hE H I`. -/
noncomputable def evalF (I : Type u) [LinearOrder I] : FTerm ar I → KI hE H I
  | .var i => kpt hE H i
  | .app r args => opF hE H F I r (fun k => evalF I (args k))

/-- Evaluate a term directly as a function `(Fin n → Iio c) → Iio c`. -/
def evalOnKappa {n : ℕ} : FTerm ar (Fin n) → (Fin n → Iio c) → Iio c
  | .var i, s => s i
  | .app r args, s => F.fn r (fun k => evalOnKappa (args k) s)

theorem evalOnKappa_mem {n : ℕ} : ∀ t : FTerm ar (Fin n), evalOnKappa hE H F t ∈ (inM hE H).fn n
  | .var i => (inM hE H).coord i
  | .app r args => by
    change (fun s => F.fn r (fun k => evalOnKappa hE H F (args k) s)) ∈ (inM hE H).fn n
    exact (inM hE H).comp (F.mem r) (fun k => evalOnKappa_mem (args k))

theorem evalF_eq_knm {I : Type u} [LinearOrder I] {n : ℕ} (σ : Fin n → I) :
    ∀ t : FTerm ar (Fin n),
      evalF hE H F I (t.map σ) = knm hE H ⟨n, evalOnKappa hE H F t, σ, evalOnKappa_mem hE H F t, rfl⟩
  | .var i => by
    change kpt hE H (σ i) = _
    rw [← knmEquiv_seed, ← knmEquiv_el]
    congr 1
  | .app r args => by
    change opF hE H F I r (fun k => evalF hE H F I ((args k).map σ)) = _
    have ih : ∀ k, evalF hE H F I ((args k).map σ) =
        knm hE H ⟨n, evalOnKappa hE H F (args k), σ, evalOnKappa_mem hE H F (args k), rfl⟩ :=
      fun k => evalF_eq_knm σ (args k)
    simp only [ih]
    rw [opF_knm]
    rw [← knmEquiv_el, ← knmEquiv_el]
    congr 1

theorem kmap_evalF {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ) :
    ∀ t : FTerm ar I, kmap hE H hσ (evalF hE H F I t) = evalF hE H F J (t.map σ)
  | .var i => rfl
  | .app r args => by
    change kmap hE H hσ (opF hE H F I r (fun k => evalF hE H F I (args k))) = _
    rw [kmap_opF]
    congr 1; funext k
    exact kmap_evalF hσ (args k)

/-- The canonical term order in `KI hE H (ULift ℕ)`. -/
def TermLE (t u : FTerm ar ℕ) : Prop :=
  evalF hE H F (ULift.{u} ℕ) (t.map ULift.up) ≤ evalF hE H F (ULift.{u} ℕ) (u.map ULift.up)

/-- **Question 4 (first half)**: `TermLE` is completely determined by the product-measure `Al` answers
to term inequalities on `κ^n`. -/
theorem termLE_iff_al {n : ℕ} (t u : FTerm ar (Fin n)) :
    TermLE hE H F (t.map Fin.val) (u.map Fin.val) ↔
      (inM hE H).Al n {s : Fin n → Iio c | evalOnKappa hE H F t s ≤ evalOnKappa hE H F u s} := by
  unfold TermLE
  rw [FTerm.map_comp, FTerm.map_comp]
  let σ : Fin n → ULift.{u} ℕ := ULift.up ∘ Fin.val
  have hσ : StrictMono σ := fun a b h => h
  rw [evalF_eq_knm hE H F σ t, evalF_eq_knm hE H F σ u, knm_le, Measured.el_le]
  have hR : {s : Fin n → Iio c | evalOnKappa hE H F t s ≤ evalOnKappa hE H F u s} ∈ (inM hE H).rel n := by
    have := (inM hE H).compl ((inM hE H).lt (evalOnKappa_mem hE H F u) (evalOnKappa_mem hE H F t))
    convert this using 1
    ext s; simp [not_lt]
  exact Measured.ae_al hR hσ

/-- Evaluation order is invariant across all linear orders `I` and strictly increasing `σ : Fin n → I`. -/
theorem evalF_le_iff_termLE {I : Type u} [LinearOrder I] {n : ℕ} {σ : Fin n → I} (hσ : StrictMono σ)
    (t u : FTerm ar (Fin n)) :
    evalF hE H F I (t.map σ) ≤ evalF hE H F I (u.map σ) ↔
      TermLE hE H F (t.map Fin.val) (u.map Fin.val) := by
  rw [termLE_iff_al, evalF_eq_knm hE H F σ t, evalF_eq_knm hE H F σ u, knm_le, Measured.el_le]
  have hR : {s : Fin n → Iio c | evalOnKappa hE H F t s ≤ evalOnKappa hE H F u s} ∈ (inM hE H).rel n := by
    have := (inM hE H).compl ((inM hE H).lt (evalOnKappa_mem hE H F u) (evalOnKappa_mem hE H F t))
    convert this using 1
    ext s; simp [not_lt]
  exact Measured.ae_al hR hσ

/-- Whether a term evaluates to a point `κ_j` is invariant across all `I` and `σ`, and reduces to equality with `var k`. -/
theorem evalF_isPt_iff {I : Type u} [LinearOrder I] {n : ℕ} {σ : Fin n → I} (hσ : StrictMono σ)
    (t : FTerm ar (Fin n)) :
    (∃ j : I, evalF hE H F I (t.map σ) = kpt hE H j) ↔
      ∃ k : Fin n, TermLE hE H F (t.map Fin.val) (.var k.1) ∧ TermLE hE H F (.var k.1) (t.map Fin.val) := by
  let τ : ULift.{u} (Fin n) → I := fun x => σ x.down
  have hτ : StrictMono τ := fun a b h => hσ h
  have eq1 : t.map σ = (t.map ULift.up).map τ := by rw [FTerm.map_comp]; rfl
  rw [eq1, ← kmap_evalF hE H F hτ, kmap_point]
  constructor
  · rintro ⟨⟨k⟩, hk⟩
    refine ⟨k, ?_, ?_⟩
    · have := (evalF_le_iff_termLE hE H F hσ t (.var k)).mp
      apply this
      rw [eq1, ← kmap_evalF hE H F hτ, hk]
      rfl
    · have := (evalF_le_iff_termLE hE H F hσ (.var k) t).mp
      apply this
      rw [eq1, ← kmap_evalF hE H F hτ, hk]
      rfl
  · rintro ⟨k, h1, h2⟩
    have le1 := (evalF_le_iff_termLE hE H F hσ t (.var k)).mpr h1
    have le2 := (evalF_le_iff_termLE hE H F hσ (.var k) t).mpr h2
    have eq2 : evalF hE H F I (t.map σ) = kpt hE H (σ k) := le_antisymm le1 le2
    rw [eq1, ← kmap_evalF hE H F hτ] at eq2
    refine ⟨ULift.up k, (kmap_mono hE H hτ).injective ?_⟩
    exact eq2

/-- The term hull of `F` in `KI hE H I`. -/
def TermHull (I : Type u) [LinearOrder I] : Type (u+1) :=
  {x : KI hE H I // ∃ t : FTerm ar I, evalF hE H F I t = x}

noncomputable instance (I : Type u) [LinearOrder I] : LinearOrder (TermHull hE H F I) :=
  Subtype.instLinearOrder _

/-- Restriction of `kmap hE H hσ` to `TermHull`. -/
noncomputable def tmap {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)
    (x : TermHull hE H F I) : TermHull hE H F J :=
  ⟨kmap hE H hσ x.1, by obtain ⟨t, ht⟩ := x.2; exact ⟨t.map σ, by rw [← kmap_evalF, ht]⟩⟩

end TermEval

/-! ### Section 4: General Pattern Calculus (`fnLevel`), Recovery on Terms, and Failure of `Least` -/

/-- A finite pattern with `size = p.1` nodes, optional point/non-point tags `p.2.1`
(`some true` = point, `some false` = non-point, `none` = unconstrained),
and graph equations `p.2.2` of the form `(r, args, res)` meaning `F_r(c(args)) = c(res)`. -/
abbrev FnPat := ℕ × List (Option Bool) × List (ℕ × List ℕ × ℕ)

section GeneralLevel
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
variable {ar : List ℕ} (F : FnList hE H ar)

/-- A copy of `p : FnPat` in `KI hE H I`: strictly increasing tuple matching point/non-point tags
and all graph equations of `F`. -/
def FnCopy (p : FnPat) (I : Type u) [LinearOrder I] (d : Fin p.1 → KI hE H I) : Prop :=
  StrictMono d ∧
  (∀ k : Fin p.1,
    match p.2.1.getD k.1 none with
    | some true  => ∃ i : I, d k = kpt hE H i
    | some false => ¬ ∃ i : I, d k = kpt hE H i
    | none       => True) ∧
  (∀ e ∈ p.2.2,
    ∃ (hr : e.1 < ar.length) (_ : e.2.1.length = ar.get ⟨e.1, hr⟩)
      (hargs : ∀ k : Fin (ar.get ⟨e.1, hr⟩), e.2.1.getD k.1 0 < p.1)
      (hres : e.2.2 < p.1),
      opF hE H F I ⟨e.1, hr⟩ (fun k => d ⟨e.2.1.getD k.1 0, hargs k⟩) = d ⟨e.2.2, hres⟩)

/-- **Question 1**: The general level of finite patterns with order, points, and the graphs of `F`. -/
noncomputable def fnLevel : Level.{u+1, u+1} where
  Pat := FnPat
  size := Prod.fst
  size_comp := Computable.fst
  World := Ix.{u}
  Pt w := KI hE H w.I
  Copy p w d := FnCopy hE H F p w.I d
  Emb w w' g := ∃ (σ : w.I → w'.I) (h : StrictMono σ), g = kmap hE H h

/-- Every index-induced map `kmap hE H hσ` carries copies to copies. -/
theorem kmap_fnCopy {I J : Type u} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ)
    {p : FnPat} {d : Fin p.1 → KI hE H I} (hd : FnCopy hE H F p I d) :
    FnCopy hE H F p J (kmap hE H hσ ∘ d) := by
  refine ⟨(kmap_mono hE H hσ).comp hd.1, fun k => ?_, fun e he => ?_⟩
  · have hk := hd.2.1 k
    cases htag : p.2.1.getD k.1 none with
    | none => trivial
    | some b =>
      rw [htag] at hk
      cases b with
      | true =>
        obtain ⟨i, hi⟩ := hk
        exact ⟨σ i, by simp [hi, kmap_pt]⟩
      | false =>
        rintro ⟨j, hj⟩
        exact hk ((kmap_point hE H hσ (d k)).mp ⟨j, hj⟩)
  · obtain ⟨hr, hl, hargs, hres, heq⟩ := hd.2.2 e he
    refine ⟨hr, hl, hargs, hres, ?_⟩
    change opF hE H F J ⟨e.1, hr⟩ (kmap hE H hσ ∘ fun k => d ⟨e.2.1.getD k.1 0, hargs k⟩) = _
    rw [← kmap_opF, heq]
    rfl

theorem fnLevel_emb_carries {w w' : Ix.{u}} {g : KI hE H w.I → KI hE H w'.I}
    (hg : (fnLevel hE H F).Emb w w' g) : (fnLevel hE H F).Carries w w' g := by
  obtain ⟨σ, hσ, rfl⟩ := hg
  intro p d hd
  exact kmap_fnCopy hE H F hσ hd

/-- **Question 2 (Recovery at term-named elements)**: every map carrying copies to copies
induces a strictly increasing `σ : I → J` and agrees with `kmap hE H hσ` on every term-named element. -/
theorem fnLevel_carries_eq_kmap_on_terms {w w' : Ix.{u}} {g : KI hE H w.I → KI hE H w'.I}
    (hg : (fnLevel hE H F).Carries w w' g) :
    ∃ (σ : w.I → w'.I) (hσ : StrictMono σ),
      ∀ t : FTerm ar w.I, g (evalF hE H F w.I t) = kmap hE H hσ (evalF hE H F w.I t) := by
  classical
  have hg_mono : StrictMono g := by
    intro x y hxy
    let p : FnPat := (2, [], [])
    let d : Fin 2 → KI hE H w.I := ![x, y]
    have hd : FnCopy hE H F p w.I d := by
      refine ⟨?_, fun k => by simp [p], fun _ h => by simp [p] at h⟩
      intro a b hab
      fin_cases a <;> fin_cases b <;> simp_all [d]
    have := (hg p d hd).1 (show (0 : Fin 2) < 1 by decide)
    simpa [d] using this
  have hpt : ∀ i : w.I, ∃ j : w'.I, g (kpt hE H i) = kpt hE H j := by
    intro i
    let p : FnPat := (1, [some true], [])
    let d : Fin 1 → KI hE H w.I := ![kpt hE H i]
    have hd : FnCopy hE H F p w.I d := by
      refine ⟨fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _),
        fun k => by fin_cases k; exact ⟨i, rfl⟩, fun _ h => by simp [p] at h⟩
    exact (hg p d hd).2.1 0
  choose σ hσ_eq using hpt
  have hσ : StrictMono σ := by
    intro a b hab
    have := hg_mono (kpt_mono hE H hab)
    rw [hσ_eq a, hσ_eq b] at this
    exact (kpt_mono hE H).lt_iff_lt.mp this
  have hg_op : ∀ (r : Fin ar.length) (v : Fin (ar.get r) → KI hE H w.I),
      g (opF hE H F w.I r v) = opF hE H F w'.I r (g ∘ v) := by
    intro r v
    let y := opF hE H F w.I r v
    let S : Finset (KI hE H w.I) := insert y (Finset.univ.image v)
    let e := S.orderEmbOfFin rfl
    have hyS : y ∈ S := Finset.mem_insert_self _ _
    have hvS : ∀ k, v k ∈ S := fun k => Finset.mem_insert_of_mem (Finset.mem_image_of_mem v (Finset.mem_univ k))
    have hsurj : ∀ z ∈ S, ∃ idx : Fin S.card, e idx = z := fun z hz => by
      have hz' : z ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact hz
      exact hz'
    choose b hb using hsurj y hyS
    choose a ha using fun k => hsurj (v k) (hvS k)
    let argsList : List ℕ := List.ofFn (fun k => (a k).1)
    let p : FnPat := (S.card, [], [(r.1, argsList, b.1)])
    have hd : FnCopy hE H F p w.I e := by
      refine ⟨e.strictMono, fun k => by simp [p], fun eq heq => ?_⟩
      simp only [p, List.mem_singleton] at heq
      subst heq
      refine ⟨r.2, by simp [argsList], fun k => ?_, b.2, ?_⟩
      · simp only [argsList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.2, ↓reduceDIte, Option.getD_some]
        exact (a k).2
      · simp only [argsList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.is_lt, ↓reduceDIte, Option.getD_some, Fin.eta]
        convert hb.symm using 2
        funext k; exact ha k
    have hgc := hg p e hd
    obtain ⟨hr, hl, hargs, hres, heq⟩ := hgc.2.2 (r.1, argsList, b.1) (by simp [p])
    have heq' : opF hE H F w'.I r (g ∘ v) = g y := by
      convert heq using 1
      · congr 1
        funext k
        simp only [Function.comp_apply, argsList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.2, ↓reduceDIte, Option.getD_some, Fin.eta]
        exact congrArg g (ha k).symm
      · exact congrArg g hb.symm
    exact heq'.symm
  refine ⟨σ, hσ, fun t => ?_⟩
  induction t with
  | var i => exact hσ_eq i
  | app r args ih =>
    change g (opF hE H F w.I r (fun k => evalF hE H F w.I (args k))) =
      kmap hE H hσ (opF hE H F w.I r (fun k => evalF hE H F w.I (args k)))
    rw [hg_op, kmap_opF]
    congr 1; funext k
    exact ih k

end GeneralLevel

/-! ### Counterexample: Unrestricted `fnLevel` fails `Least` for a single unary function -/

section CounterexampleLeast
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
variable (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))

include hE H in
/-- Minimum element of `Iio c`. -/
theorem exists_min_iio : ∃ z0 : Iio c, ∀ x : Iio c, z0 ≤ x := by
  obtain ⟨x⟩ := Filter.nonempty_of_neBot (inM hE H).D
  have hne : (Set.univ : Set (Iio c)).Nonempty := ⟨x, trivial⟩
  obtain ⟨z0, -, hmin⟩ := WellFounded.has_min (r := ((· < ·) : Iio c → Iio c → Prop)) wellFounded_lt _ hne
  exact ⟨z0, fun x => not_lt.mp fun h => hmin x trivial h⟩

open Classical in
/-- **Question 2 (Failure of least copies on unrestricted graph patterns)**:
There exists a single unary function `f ∈ (inM hE H).fn 1` (`f(0)=3, f(1)=2, f(x)=0` for `x ≥ 2`)
such that `(fnLevel hE H F).Least w` fails in EVERY world `w : Ix.{u}`. -/
theorem fnLevel_not_least_general :
    ∃ F : FnList hE H [1], ∀ w : Ix.{u}, ¬ (fnLevel hE H F).Least w := by
  obtain ⟨z0, hz0⟩ := exists_min_iio hE H
  obtain ⟨sc, hsc_mem, hsc⟩ := ex_fn_succ (inM hE H) (inM_choice hE H)
  let z1 := sc z0
  let z2 := sc z1
  let z3 := sc z2
  have h01 : z0 < z1 := (hsc z0).1
  have h12 : z1 < z2 := (hsc z1).1
  have h23 : z2 < z3 := (hsc z2).1
  let M := inM hE H
  have hch : M.Choice := inM_choice hE H
  have hco : M.Constants := inM_const hE H
  have c0m : (fun _ : Fin 1 → Iio c => z0) ∈ M.fn 1 := Measured.const_fn hco 1 z0
  have c1m : (fun _ : Fin 1 → Iio c => z1) ∈ M.fn 1 := Measured.const_fn hco 1 z1
  have c2m : (fun _ : Fin 1 → Iio c => z2) ∈ M.fn 1 := Measured.const_fn hco 1 z2
  have c3m : (fun _ : Fin 1 → Iio c => z3) ∈ M.fn 1 := Measured.const_fn hco 1 z3
  let R0 : Set (Fin 1 → Iio c) := {s | s 0 = z0}
  let R1 : Set (Fin 1 → Iio c) := {s | s 0 = z1}
  have hR0 : R0 ∈ M.rel 1 := M.eq_mem (M.coord 0) c0m
  have hR1 : R1 ∈ M.rel 1 := M.eq_mem (M.coord 0) c1m
  let f1 : (Fin 1 → Iio c) → Iio c := fun s => if s ∈ R1 then z2 else z0
  have hf1 : f1 ∈ M.fn 1 := by convert fn_ite M hch hR1 c2m c0m
  let f0 : (Fin 1 → Iio c) → Iio c := fun s => if s ∈ R0 then z3 else f1 s
  have hf0 : f0 ∈ M.fn 1 := by convert fn_ite M hch hR0 c3m hf1
  let F : FnList hE H [1] := ⟨fun ⟨0, _⟩ => f0, fun ⟨0, _⟩ => hf0⟩
  refine ⟨F, fun w hleast => ?_⟩
  let constK (z : Iio c) : KI hE H w.I :=
    knm hE H ⟨0, fun _ => z, Fin.elim0, Measured.const_fn hco 0 z, rfl⟩
  have constK_lt : ∀ {a b : Iio c}, a < b → constK a < constK b := fun {a b} hab => by
    rw [← not_le, knm_le, not_le, Measured.el_lt]
    exact ae_of_forall _ fun _ => hab
  have constK_min : ∀ x : KI hE H w.I, constK z0 ≤ x := by
    intro x
    obtain ⟨g, hg, rfl⟩ := knm_onto hE H x
    rw [knm_le, Measured.el_le]
    exact ae_of_forall _ fun s => hz0 (g s)
  have op_const : ∀ z : Iio c, opF hE H F w.I ⟨0, Nat.zero_lt_one⟩ ![constK z] = constK (f0 ![z]) := by
    intro z
    have hfs : ∀ k : Fin 1, (fun _ : w.I → Iio c => z) ∈ M.names w.I :=
      fun _ => ⟨0, fun _ => z, Fin.elim0, Measured.const_fn hco 0 z, rfl⟩
    have heq : (![constK z] : Fin 1 → KI hE H w.I) = fun k : Fin 1 => knm hE H (hfs k) :=
      funext fun k => by fin_cases k; rfl
    rw [heq]
    refine (opF_knm hE H F ⟨0, Nat.zero_lt_one⟩ hfs).trans ?_
    change knm hE H _ = knm hE H _
    rw [← knmEquiv_el, ← knmEquiv_el]
    congr 1
  let p : FnPat := (2, [], [(0, [0], 1)])
  have hf0_z0 : f0 ![z0] = z3 := by simp [f0, R0]
  have hf0_z1 : f0 ![z1] = z2 := by simp [f0, f1, R0, R1, h01.ne']
  have copyA : FnCopy hE H F p w.I ![constK z0, constK z3] := by
    refine ⟨fun a b h => ?_, fun k => by simp [p], fun eq heq => ?_⟩
    · fin_cases a <;> fin_cases b
      · exact absurd h (lt_irrefl _)
      · exact constK_lt (h01.trans (h12.trans h23))
      · exact absurd h (by decide)
      · exact absurd h (lt_irrefl _)
    · simp only [p, List.mem_singleton] at heq; subst heq
      refine ⟨Nat.zero_lt_one, rfl, fun k => by fin_cases k; exact Nat.zero_lt_two, Nat.one_lt_two, ?_⟩
      refine (congrArg (opF hE H F w.I ⟨0, Nat.zero_lt_one⟩)
        (show _ = ![constK z0] from funext fun k => by fin_cases k; rfl)).trans ?_
      rw [op_const z0, hf0_z0]; rfl
  have copyB : FnCopy hE H F p w.I ![constK z1, constK z2] := by
    refine ⟨fun a b h => ?_, fun k => by simp [p], fun eq heq => ?_⟩
    · fin_cases a <;> fin_cases b
      · exact absurd h (lt_irrefl _)
      · exact constK_lt h12
      · exact absurd h (by decide)
      · exact absurd h (lt_irrefl _)
    · simp only [p, List.mem_singleton] at heq; subst heq
      refine ⟨Nat.zero_lt_one, rfl, fun k => by fin_cases k; exact Nat.zero_lt_two, Nat.one_lt_two, ?_⟩
      refine (congrArg (opF hE H F w.I ⟨0, Nat.zero_lt_one⟩)
        (show _ = ![constK z1] from funext fun k => by fin_cases k; rfl)).trans ?_
      rw [op_const z1, hf0_z1]; rfl
  obtain ⟨d, hd_copy, hd_min⟩ := hleast p ⟨![constK z0, constK z3], copyA⟩
  change Fin 2 → KI hE H w.I at d
  have hd0 : d 0 = constK z0 := le_antisymm ((hd_min _ copyA : d ≤ ![constK z0, constK z3]) (0 : Fin 2)) (constK_min (d 0))
  have hd1_le : d 1 ≤ constK z2 := (hd_min _ copyB : d ≤ ![constK z1, constK z2]) (1 : Fin 2)
  obtain ⟨_, _, _, _, hdeq⟩ := hd_copy.2.2 (0, [0], 1) (by simp [p])
  have hd1_eq : d 1 = constK z3 := by
    have h1 : opF hE H F w.I ⟨0, Nat.zero_lt_one⟩ ![constK z0] = d 1 :=
      (congrArg (opF hE H F w.I ⟨0, Nat.zero_lt_one⟩) (funext fun k => by fin_cases k; exact hd0.symm)).trans hdeq
    rw [← h1, op_const z0, hf0_z0]
  rw [hd1_eq] at hd1_le
  exact not_lt.mpr hd1_le (constK_lt h23)

end CounterexampleLeast

/-! ### Section 5: Closed (Term-Generated) Patterns, Least Copies, and `Passes ↔ ComputablePred (DAGTermLE)` -/

section ComputabilityHelpers

/-- `List.range` is computable. -/
theorem computable_list_range : Computable List.range := by
  have h : Computable (fun n : ℕ => (Nat.rec ([] : List ℕ) (fun i acc => acc ++ [i]) n : List ℕ)) :=
    Computable.nat_rec .id (.const [])
      (Primrec.list_append.to_comp.comp (Computable.snd.comp Computable.snd)
        (Primrec.list_cons.to_comp.comp (Computable.fst.comp Computable.snd) (.const []))).to₂
  refine h.of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ k ih => rw [List.range_succ, ← ih]

/-- `List.foldl` with an environment parameter `a` is computable. -/
theorem computable_list_foldl {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ]
    {f : α → List β} {g : α → σ} {h : α × σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable h) :
    Computable (fun a => (f a).foldl (fun s b => h (a, s, b)) (g a)) := by
  have hfold : Computable (fun a => ((f a).foldl (fun (p : α × σ) (b : β) => (p.1, h (p.1, p.2, b))) (a, g a)).2) :=
    Computable.snd.comp
      (comp_foldl (h := fun q : (α × σ) × β => (q.1.1, h (q.1.1, q.1.2, q.2)))
        hf (Computable.id.pair hg)
        ((Computable.fst.comp Computable.fst).pair
          (hh.comp ((Computable.fst.comp Computable.fst).pair ((Computable.snd.comp Computable.fst).pair Computable.snd)))))
  refine hfold.of_eq fun a => ?_
  suffices ∀ (l : List β) (s : σ),
      (l.foldl (fun (p : α × σ) (b : β) => (p.1, h (p.1, p.2, b))) (a, s)).2 =
        l.foldl (fun s b => h (a, s, b)) s from this (f a) (g a)
  intro l
  induction l with
  | nil => intro s; rfl
  | cons x xs ih => intro s; exact ih (h (a, s, x))

/-- `List.all` with a computable predicate is computable. -/
theorem computable_list_all {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Computable f) (hp : Computable p) :
    Computable (fun a => (f a).all (fun b => p (a, b))) := by
  have h : Computable (fun a => (f a).foldl (fun acc b => acc && p (a, b)) true) :=
    computable_list_foldl hf (.const true)
      (Primrec.and.to_comp.comp (Computable.fst.comp Computable.snd)
        (hp.comp (Computable.fst.pair (Computable.snd.comp Computable.snd))))
  refine h.of_eq fun a => ?_
  suffices ∀ (l : List β) (init : Bool),
      l.foldl (fun acc b => acc && p (a, b)) init = (init && l.all (fun b => p (a, b))) by
    simpa using this (f a) true
  intro l
  induction l with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons, List.all_cons, ih, Bool.and_assoc]

/-- `List.any` with a computable predicate is computable. -/
theorem computable_list_any {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Computable f) (hp : Computable p) :
    Computable (fun a => (f a).any (fun b => p (a, b))) := by
  have h : Computable (fun a => (f a).foldl (fun acc b => acc || p (a, b)) false) :=
    computable_list_foldl hf (.const false)
      (Primrec.or.to_comp.comp (Computable.fst.comp Computable.snd)
        (hp.comp (Computable.fst.pair (Computable.snd.comp Computable.snd))))
  refine h.of_eq fun a => ?_
  suffices ∀ (l : List β) (init : Bool),
      l.foldl (fun acc b => acc || p (a, b)) init = (init || l.any (fun b => p (a, b))) by
    simpa using this (f a) false
  intro l
  induction l with
  | nil => intro init; simp
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons, List.any_cons, ih, Bool.or_assoc]

/-- `List.find?` with a computable predicate is computable. -/
theorem computable_list_find? {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Computable f) (hp : Computable p) :
    Computable (fun a => (f a).find? (fun b => p (a, b))) := by
  have step : Computable (fun q : α × Option β × β =>
      match q.2.1 with
      | some x => some x
      | none => if p (q.1, q.2.2) then some q.2.2 else none) := by
    have hnone : Computable (fun q : α × Option β × β => if p (q.1, q.2.2) then some q.2.2 else none) :=
      (Computable.cond (hp.comp (Computable.fst.pair (Computable.snd.comp Computable.snd)))
        (Computable.option_some.comp (Computable.snd.comp Computable.snd)) (.const none)).of_eq fun q => by
          cases p (q.1, q.2.2) <;> rfl
    have hsome : Computable₂ (fun (_ : α × Option β × β) (x : β) => some x) :=
      (Computable.option_some.comp Computable.snd).to₂
    exact (Computable.option_casesOn (Computable.fst.comp Computable.snd) hnone hsome).of_eq fun ⟨a, o, b⟩ => by
      cases o <;> rfl
  have h : Computable (fun a => (f a).foldl (fun acc b =>
      match acc with
      | some x => some x
      | none => if p (a, b) then some b else none) none) :=
    computable_list_foldl hf (.const none) step
  refine h.of_eq fun a => ?_
  suffices ∀ (l : List β) (init : Option β),
      l.foldl (fun acc b => match acc with | some x => some x | none => if p (a, b) then some b else none) init =
        init.or (l.find? (fun b => p (a, b))) by
    simpa using this (f a) none
  intro l
  induction l with
  | nil => intro init; cases init <;> rfl
  | cons x xs ih =>
    intro init
    cases init with
    | some y =>
      simp only [List.foldl_cons, ih, Option.some_or]
    | none =>
      simp only [List.foldl_cons, List.find?_cons, Option.none_or]
      cases hpx : p (a, x) <;> simp [ih]

/-- `List.getD` is computable. -/
theorem computable_list_getD {α β : Type} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → ℕ} {d : α → β}
    (hf : Computable f) (hg : Computable g) (hd : Computable d) :
    Computable (fun a => (f a).getD (g a) (d a)) := by
  have hget : Computable (fun a => (f a)[g a]?) :=
    Computable.list_getElem?.comp hf hg
  exact (Computable.option_casesOn hget hd (Computable.snd (α := α) (β := β)).to₂).of_eq fun a => by
    simp only [List.getD_eq_getElem?_getD]
    cases (f a)[g a]? <;> rfl

/-- `List.map` with a computable function of `(a, b)` is computable. -/
theorem computable_list_map {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α × β → γ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => (f a).map (fun b => g (a, b))) := by
  have h : Computable (fun a => (f a).foldl (fun acc b => acc ++ [g (a, b)]) []) :=
    computable_list_foldl hf (.const [])
      (Primrec.list_append.to_comp.comp (Computable.fst.comp Computable.snd)
        (Primrec.list_cons.to_comp.comp (hg.comp (Computable.fst.pair (Computable.snd.comp Computable.snd))) (.const [])))
  refine h.of_eq fun a => ?_
  suffices ∀ (l : List β) (acc : List γ),
      l.foldl (fun acc b => acc ++ [g (a, b)]) acc = acc ++ l.map (fun b => g (a, b)) by
    simpa using this (f a) []
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih => intro acc; simp [List.foldl_cons, ih]

/-- `List.flatMap` with a computable function of `(a, b)` is computable. -/
theorem computable_list_flatMap {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    {f : α → List β} {g : α × β → List γ} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => (f a).flatMap (fun b => g (a, b))) := by
  have h : Computable (fun a => (f a).foldl (fun acc b => acc ++ g (a, b)) []) :=
    computable_list_foldl hf (.const [])
      (Primrec.list_append.to_comp.comp (Computable.fst.comp Computable.snd)
        (hg.comp (Computable.fst.pair (Computable.snd.comp Computable.snd))))
  refine h.of_eq fun a => ?_
  suffices ∀ (l : List β) (acc : List γ),
      l.foldl (fun acc b => acc ++ g (a, b)) acc = acc ++ l.flatMap (fun b => g (a, b)) by
    simpa using this (f a) []
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih => intro acc; simp [List.foldl_cons, ih]

/-- Iterating a computable step function `n` times is computable. -/
theorem computable_iterate {α β : Type} [Primcodable α] [Primcodable β]
    {n : α → ℕ} {init : α → β} {step : α × β → β}
    (hn : Computable n) (hinit : Computable init) (hstep : Computable step) :
    Computable (fun a => (fun b => step (a, b))^[n a] (init a)) := by
  have h : Computable (fun a => (Nat.rec (init a) (fun _ (acc : β) => step (a, acc)) (n a) : β)) :=
    Computable.nat_rec hn hinit (hstep.comp (Computable.fst.pair (Computable.snd.comp Computable.snd))).to₂
  refine h.of_eq fun a => ?_
  suffices ∀ k : ℕ, (Nat.rec (init a) (fun _ (acc : β) => step (a, acc)) k : β) = (fun b => step (a, b))^[k] (init a) from
    this (n a)
  intro k
  induction k with
  | zero => rfl
  | succ j ih => simp [Function.iterate_succ_apply', ih]

end ComputabilityHelpers

/-! ### DAG representation of terms and computable pattern resolution -/

/-- A node in a term DAG: `inl v` is variable `v`, `inr (r, args)` applies `F_r` to child indices `args`. -/
abbrev DAGNode := ℕ ⊕ (ℕ × List ℕ)

/-- A term encoded as `(root, nodes)`. -/
abbrev DAGTerm := ℕ × List DAGNode

section DAGSemantics

/-- Sequence a `Fin m`-indexed family of `Option`s. -/
def seqFin {α : Type*} : ∀ {m : ℕ}, (Fin m → Option α) → Option (Fin m → α)
  | 0, _ => some Fin.elim0
  | m + 1, f =>
    match f (Fin.last m), seqFin (fun k : Fin m => f k.castSucc) with
    | some x, some g => some (Fin.snoc g x)
    | _, _ => none

theorem seqFin_eq_some_iff {α : Type*} : ∀ {m : ℕ} {f : Fin m → Option α} {g : Fin m → α},
    seqFin f = some g ↔ ∀ k, f k = some (g k)
  | 0, _, _ => ⟨fun _ k => k.elim0, fun _ => congrArg some (funext fun k => k.elim0)⟩
  | m + 1, f, g => by
    unfold seqFin
    constructor
    · intro h
      cases hx : f (Fin.last m) with
      | none => simp [hx] at h
      | some x =>
        cases hg' : seqFin (fun k : Fin m => f k.castSucc) with
        | none => simp [hx, hg'] at h
        | some g' =>
          simp only [hx, hg', Option.some.injEq] at h
          subst h
          have ih := (seqFin_eq_some_iff (m := m)).mp hg'
          intro k
          refine Fin.lastCases ?_ ?_ k
          · simp [hx]
          · intro j; simp [ih j]
    · intro h
      have hl : f (Fin.last m) = some (g (Fin.last m)) := h (Fin.last m)
      have hrest : seqFin (fun k : Fin m => f k.castSucc) = some (fun k : Fin m => g k.castSucc) :=
        (seqFin_eq_some_iff (m := m)).mpr fun k => h k.castSucc
      rw [hl, hrest]
      dsimp only
      congr 1
      funext k
      exact Fin.lastCases (by simp) (fun j => by simp) k

theorem seqFin_isSome_iff {α : Type*} : ∀ {m : ℕ} {f : Fin m → Option α},
    (seqFin f).isSome ↔ ∀ k, (f k).isSome
  | 0, _ => by simp [seqFin]
  | m + 1, f => by
    unfold seqFin
    cases hx : f (Fin.last m) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_forall]
      exact ⟨Fin.last m, by simp [hx]⟩
    | some x =>
      cases hg : seqFin (fun k : Fin m => f k.castSucc) with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, false_iff, not_forall]
        have hnot : ¬ ∀ k : Fin m, (f k.castSucc).isSome := by
          rw [← seqFin_isSome_iff (m := m), hg]; simp
        push Not at hnot
        obtain ⟨k, hk⟩ := hnot
        exact ⟨k.castSucc, hk⟩
      | some g =>
        simp only [Option.isSome_some, true_iff]
        have ih : ∀ k : Fin m, (f k.castSucc).isSome := (seqFin_isSome_iff (m := m)).mp (by simp [hg])
        intro k
        exact Fin.lastCases (by simp [hx]) ih k

/-- Decode a DAG node into an `FTerm ar ℕ` with recursion bound `fuel`. -/
def dagToFTerm (ar : List ℕ) (nodes : List DAGNode) : ℕ → ℕ → Option (FTerm ar ℕ)
  | 0, _ => none
  | fuel + 1, idx =>
    match nodes[idx]? with
    | none => none
    | some (Sum.inl v) => some (.var v)
    | some (Sum.inr (r, args)) =>
      if hr : r < ar.length then
        if _hl : args.length = ar.get ⟨r, hr⟩ then
          (seqFin (fun k : Fin (ar.get ⟨r, hr⟩) => dagToFTerm ar nodes fuel (args.getD k.1 0))).map
            (FTerm.app ⟨r, hr⟩)
        else none
      else none

/-- Monotonicity of `dagToFTerm` in `fuel`. -/
theorem dagToFTerm_mono (ar : List ℕ) (nodes : List DAGNode) :
    ∀ {f1 f2 : ℕ}, f1 ≤ f2 → ∀ {idx : ℕ} {t : FTerm ar ℕ},
      dagToFTerm ar nodes f1 idx = some t → dagToFTerm ar nodes f2 idx = some t
  | 0, _, _, _, _, h => by simp [dagToFTerm] at h
  | f1 + 1, 0, hle, _, _, _ => absurd hle (by omega)
  | f1 + 1, f2 + 1, hle, idx, t, h => by
    unfold dagToFTerm at h ⊢
    cases hnode : nodes[idx]? with
    | none => simp [hnode] at h
    | some nd =>
      rw [hnode] at h
      cases nd with
      | inl v => exact h
      | inr ra =>
        rcases ra with ⟨r, args⟩
        dsimp only at h ⊢
        split_ifs at h ⊢ with hr hl
        simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨g, hg, rfl⟩ := h
        refine ⟨g, (seqFin_eq_some_iff).mpr fun k => ?_, rfl⟩
        exact dagToFTerm_mono ar nodes (by omega) ((seqFin_eq_some_iff).mp hg k)

/-- Boolean validity check matching `(dagToFTerm ar nodes fuel idx).isSome`. -/
def validDAGFuel (ar : List ℕ) (nodes : List DAGNode) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, idx =>
    match nodes[idx]? with
    | none => false
    | some (Sum.inl _) => true
    | some (Sum.inr (r, args)) =>
      decide (r < ar.length) && decide (args.length = ar.getD r 0) &&
        args.all (fun a => validDAGFuel ar nodes fuel a)

theorem validDAGFuel_eq_isSome (ar : List ℕ) (nodes : List DAGNode) :
    ∀ fuel idx, validDAGFuel ar nodes fuel idx = (dagToFTerm ar nodes fuel idx).isSome
  | 0, _ => rfl
  | fuel + 1, idx => by
    unfold validDAGFuel dagToFTerm
    cases hnode : nodes[idx]? with
    | none => rfl
    | some nd =>
      cases nd with
      | inl _ => rfl
      | inr ra =>
        rcases ra with ⟨r, args⟩
        by_cases hr : r < ar.length
        · have hget : ar.getD r 0 = ar.get ⟨r, hr⟩ := by
            simp [List.getD_eq_getElem?_getD, hr]
          by_cases hl : args.length = ar.get ⟨r, hr⟩
          · simp only [hr, hl, hget, decide_true, Bool.true_and, ↓reduceDIte, Option.isSome_map]
            rw [Bool.eq_iff_iff, List.all_eq_true, seqFin_isSome_iff]
            constructor
            · intro h k
              rw [← validDAGFuel_eq_isSome]
              have hlt : k.1 < args.length := hl.symm ▸ k.2
              have hmem : args.getD k.1 0 ∈ args := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
                exact List.getElem_mem hlt
              exact h _ hmem
            · intro h a ha
              rw [validDAGFuel_eq_isSome]
              obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ha
              have h1 := h ⟨i, hl ▸ hi⟩
              simpa [List.getD_eq_getElem?_getD, hi] using h1
          · rw [List.get_eq_getElem] at hl
            simp [hr, hl]
        · simp [hr]

/-- Well-formedness of a single graph equation in `FnPat`. -/
def wfEq (ar : List ℕ) (n : ℕ) (e : ℕ × List ℕ × ℕ) : Bool :=
  decide (e.1 < ar.length) && decide (e.2.1.length = ar.getD e.1 0) &&
    e.2.1.all (fun a => decide (a < n)) && decide (e.2.2 < n)

/-- Well-formedness of a pattern `p : FnPat`. -/
def wfPat (ar : List ℕ) (p : FnPat) : Bool :=
  p.2.2.all (wfEq ar p.1)

/-- Number of point-tagged nodes strictly before `k`. -/
def ptRank (tags : List (Option Bool)) (k : ℕ) : ℕ :=
  ((List.range k).filter (fun j => tags.getD j none == some true)).length

/-- Initial assignment: point-tagged nodes get `some (inl (ptRank tags k))`, others get `none`. -/
def initAssign (p : FnPat) : List (Option DAGNode) :=
  (List.range p.1).map fun k =>
    if p.2.1.getD k none == some true then some (Sum.inl (ptRank p.2.1 k)) else none

/-- One round of resolving nodes whose equation inputs are already resolved. -/
def stepAssign (eqs : List (ℕ × List ℕ × ℕ)) (assign : List (Option DAGNode)) : List (Option DAGNode) :=
  (List.range assign.length).map fun k =>
    match assign.getD k none with
    | some d => some d
    | none =>
      match eqs.find? (fun e => (e.2.2 == k) && e.2.1.all (fun a => (assign.getD a none).isSome)) with
      | some e => some (Sum.inr (e.1, e.2.1))
      | none => none

/-- Resolve all nodes of `p : FnPat` into a DAG of length `p.1`, returning `some (r, nodes)` iff `p` is closed. -/
def resolvePat (ar : List ℕ) (p : FnPat) : Option (ℕ × List DAGNode) :=
  let final := (stepAssign p.2.2)^[p.1] (initAssign p)
  if wfPat ar p && final.all Option.isSome then
    some (ptRank p.2.1 p.1, final.map (fun o => o.getD (Sum.inl 0)))
  else none

/-- A pattern is closed (term-generated) if `resolvePat ar p` succeeds. -/
def IsClosed (ar : List ℕ) (p : FnPat) : Prop := (resolvePat ar p).isSome = true

theorem computable_nat_lt_bool : Computable (fun p : ℕ × ℕ => decide (p.1 < p.2)) := by
  obtain ⟨_, h⟩ := Primrec.nat_lt
  exact h.to_comp.of_eq fun _ => by congr

theorem computable_nat_le_bool : Computable (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  obtain ⟨_, h⟩ := Primrec.nat_le
  exact h.to_comp.of_eq fun _ => by congr

theorem computable_eq_bool {α : Type} [Primcodable α] [DecidableEq α] :
    Computable (fun p : α × α => decide (p.1 = p.2)) := by
  obtain ⟨_, h⟩ := Primrec.eq (α := α)
  exact h.to_comp.of_eq fun _ => by congr

theorem computable_and_bool {α : Type} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable (fun a => f a && g a) :=
  Primrec.and.to_comp.comp hf hg

theorem computable_or_bool {α : Type} [Primcodable α] {f g : α → Bool}
    (hf : Computable f) (hg : Computable g) : Computable (fun a => f a || g a) :=
  Primrec.or.to_comp.comp hf hg

theorem computable_nat_lt {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun a => decide (f a < g a)) :=
  computable_nat_lt_bool.comp (hf.pair hg)

theorem computable_nat_le {α : Type} [Primcodable α] {f g : α → ℕ}
    (hf : Computable f) (hg : Computable g) : Computable (fun a => decide (f a ≤ g a)) :=
  computable_nat_le_bool.comp (hf.pair hg)

theorem computable_eq {α β : Type} [Primcodable α] [Primcodable β] [DecidableEq β]
    {f g : α → β} (hf : Computable f) (hg : Computable g) :
    Computable (fun a => decide (f a = g a)) :=
  computable_eq_bool.comp (hf.pair hg)

theorem wfPat_computable (ar : List ℕ) : Computable (wfPat ar) := by
  have hwfEq : Computable (fun q : ℕ × (ℕ × List ℕ × ℕ) => wfEq ar q.1 q.2) := by
    unfold wfEq
    have h1 : Computable (fun q : ℕ × (ℕ × List ℕ × ℕ) => decide (q.2.1 < ar.length)) :=
      computable_nat_lt (Computable.fst.comp Computable.snd) (.const ar.length)
    have h2 : Computable (fun q : ℕ × (ℕ × List ℕ × ℕ) => decide (q.2.2.1.length = ar.getD q.2.1 0)) :=
      computable_eq (Primrec.list_length.to_comp.comp (Computable.fst.comp (Computable.snd.comp Computable.snd)))
        (computable_list_getD (.const ar) (Computable.fst.comp Computable.snd) (.const 0))
    have h3 : Computable (fun q : ℕ × (ℕ × List ℕ × ℕ) => q.2.2.1.all (fun a => decide (a < q.1))) := by
      have hf3 : Computable (fun q : ℕ × (ℕ × List ℕ × ℕ) => q.2.2.1) :=
        Computable.fst.comp (Computable.snd.comp Computable.snd)
      have hp3 : Computable (fun p : (ℕ × (ℕ × List ℕ × ℕ)) × ℕ => decide (p.2 < p.1.1)) :=
        computable_nat_lt Computable.snd (Computable.fst.comp Computable.fst)
      exact (computable_list_all hf3 hp3).of_eq fun _ => rfl
    have h4 : Computable (fun q : ℕ × (ℕ × List ℕ × ℕ) => decide (q.2.2.2 < q.1)) :=
      computable_nat_lt (Computable.snd.comp (Computable.snd.comp Computable.snd)) Computable.fst
    exact (computable_and_bool (computable_and_bool (computable_and_bool h1 h2) h3) h4).of_eq fun _ => rfl
  exact (computable_list_all (Computable.snd.comp Computable.snd)
    (hwfEq.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))).of_eq fun _ => rfl

theorem computable_ite {α β : Type*} [Primcodable α] [Primcodable β]
    {c : α → Bool} {t f : α → β} (hc : Computable c) (ht : Computable t) (hf : Computable f) :
    Computable (fun a => if c a then t a else f a) :=
  (Computable.cond hc ht hf).of_eq fun a => by cases c a <;> rfl

theorem computable_option_match {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]
    {o : α → Option β} {n : α → γ} {s : α × β → γ}
    (ho : Computable o) (hn : Computable n) (hs : Computable s) :
    Computable (fun a => match o a with | none => n a | some b => s (a, b)) :=
  (Computable.option_casesOn ho hn hs.to₂).of_eq fun a => by cases o a <;> rfl

theorem ptRank_computable : Computable (fun q : List (Option Bool) × ℕ => ptRank q.1 q.2) := by
  have htagEq : Computable (fun q : List (Option Bool) × ℕ => (q.1.getD q.2 none == some true)) := by
    have hg := computable_list_getD (α := List (Option Bool) × ℕ) Computable.fst Computable.snd (.const none)
    apply Computable.of_eq (computable_eq hg (.const (some true)))
    intro q
    cases q.1.getD q.2 none with
    | none => rfl
    | some b => cases b <;> rfl
  have hstep : Computable (fun q : (List (Option Bool) × ℕ) × ℕ × ℕ =>
      if q.1.1.getD q.2.2 none == some true then q.2.1 + 1 else q.2.1) := by
    refine Computable.of_eq (computable_ite
      (htagEq.comp ((Computable.fst.comp Computable.fst).pair (Computable.snd.comp Computable.snd)))
      (Primrec.succ.to_comp.comp (Computable.fst.comp Computable.snd))
      (Computable.fst.comp Computable.snd)) (fun q => rfl)
  have hfilt : Computable (fun q : List (Option Bool) × ℕ =>
      (List.range q.2).foldl (fun acc j => if q.1.getD j none == some true then acc + 1 else acc) 0) :=
    Computable.of_eq (computable_list_foldl (computable_list_range.comp Computable.snd) (.const 0) hstep)
      (fun _ => rfl)
  apply Computable.of_eq hfilt
  intro q
  unfold ptRank
  suffices ∀ (l : List ℕ) (acc : ℕ),
      l.foldl (fun acc j => if q.1.getD j none == some true then acc + 1 else acc) acc =
        acc + (l.filter (fun j => q.1.getD j none == some true)).length by
    simpa using this (List.range q.2) 0
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x xs ih =>
    intro acc
    simp only [List.foldl_cons, List.filter_cons]
    cases h : (q.1.getD x none == some true)
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih acc
    · simp only [↓reduceIte, List.length_cons]; rw [ih (acc + 1)]; omega

theorem initAssign_computable : Computable initAssign := by
  have htagEq : Computable (fun q : List (Option Bool) × ℕ => (q.1.getD q.2 none == some true)) := by
    have hg := computable_list_getD (α := List (Option Bool) × ℕ) Computable.fst Computable.snd (.const none)
    apply Computable.of_eq (computable_eq hg (.const (some true)))
    intro q
    cases q.1.getD q.2 none with
    | none => rfl
    | some b => cases b <;> rfl
  have hbody : Computable (fun q : FnPat × ℕ =>
      if q.1.2.1.getD q.2 none == some true then some (Sum.inl (ptRank q.1.2.1 q.2) : DAGNode) else none) :=
    Computable.of_eq (computable_ite
      (htagEq.comp ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))
      (Computable.option_some.comp ((Primrec.sumInl (α := ℕ) (β := ℕ × List ℕ)).to_comp.comp
        (ptRank_computable.comp ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair Computable.snd))))
      (.const (none : Option DAGNode))) (fun _ => rfl)
  exact Computable.of_eq (computable_list_map (computable_list_range.comp Computable.fst) hbody) (fun _ => rfl)

theorem stepAssign_computable :
    Computable (fun q : List (ℕ × List ℕ × ℕ) × List (Option DAGNode) => stepAssign q.1 q.2) := by
  have hlen : Computable (fun q : List (ℕ × List ℕ × ℕ) × List (Option DAGNode) => List.range q.2.length) :=
    Computable.of_eq (computable_list_range.comp (Primrec.list_length.to_comp.comp
      (Computable.snd (α := List (ℕ × List ℕ × ℕ)) (β := List (Option DAGNode))))) (fun _ => rfl)
  have hget : Computable (fun q : (List (ℕ × List ℕ × ℕ) × List (Option DAGNode)) × ℕ => q.1.2.getD q.2 none) :=
    Computable.of_eq (computable_list_getD (Computable.snd.comp Computable.fst) Computable.snd (.const none))
      (fun _ => rfl)
  have hfind : Computable (fun q : (List (ℕ × List ℕ × ℕ) × List (Option DAGNode)) × ℕ =>
      q.1.1.find? (fun e => (e.2.2 == q.2) && e.2.1.all (fun a => (q.1.2.getD a none).isSome))) := by
    have hf : Computable (fun q : (List (ℕ × List ℕ × ℕ) × List (Option DAGNode)) × ℕ => q.1.1) :=
      Computable.fst.comp Computable.fst
    have he1 : Computable (fun r : ((List (ℕ × List ℕ × ℕ) × List (Option DAGNode)) × ℕ) × (ℕ × List ℕ × ℕ) =>
        (r.2.2.2 == r.1.2)) :=
      Computable.of_eq (computable_eq (Computable.snd.comp (Computable.snd.comp Computable.snd))
        (Computable.snd.comp Computable.fst)) (fun r => by by_cases h : r.2.2.2 = r.1.2 <;> simp [h])
    have he2 : Computable (fun r : ((List (ℕ × List ℕ × ℕ) × List (Option DAGNode)) × ℕ) × (ℕ × List ℕ × ℕ) =>
        r.2.2.1.all (fun a => (r.1.1.2.getD a none).isSome)) := by
      have hlist : Computable (fun r : ((List (ℕ × List ℕ × ℕ) × List (Option DAGNode)) × ℕ) × (ℕ × List ℕ × ℕ) =>
          r.2.2.1) :=
        Computable.fst.comp (Computable.snd.comp Computable.snd)
      have hpred : Computable (fun s : (((List (ℕ × List ℕ × ℕ) × List (Option DAGNode)) × ℕ) × (ℕ × List ℕ × ℕ)) × ℕ =>
          (s.1.1.1.2.getD s.2 none).isSome) :=
        Computable.of_eq (Primrec.option_isSome.to_comp.comp
          (computable_list_getD
            (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
            Computable.snd (.const (none : Option DAGNode)))) (fun _ => rfl)
      exact Computable.of_eq (computable_list_all hlist hpred) (fun _ => rfl)
    exact Computable.of_eq (computable_list_find? hf (computable_and_bool he1 he2)) (fun _ => rfl)
  have hnone : Computable (fun q : (List (ℕ × List ℕ × ℕ) × List (Option DAGNode)) × ℕ =>
      match q.1.1.find? (fun e => (e.2.2 == q.2) && e.2.1.all (fun a => (q.1.2.getD a none).isSome)) with
      | none => (none : Option DAGNode)
      | some e => some (Sum.inr (e.1, e.2.1) : DAGNode)) :=
    Computable.of_eq (computable_option_match hfind (.const (none : Option DAGNode))
      (Computable.option_some.comp ((Primrec.sumInr (α := ℕ) (β := ℕ × List ℕ)).to_comp.comp
        ((Computable.fst.comp Computable.snd).pair
          (Computable.fst.comp (Computable.snd.comp Computable.snd)))))) (fun q => by cases q.1.1.find? _ <;> rfl)
  have hbody : Computable (fun q : (List (ℕ × List ℕ × ℕ) × List (Option DAGNode)) × ℕ =>
      match q.1.2.getD q.2 none with
      | none =>
        match q.1.1.find? (fun (e : ℕ × List ℕ × ℕ) => (e.2.2 == q.2) && e.2.1.all (fun a => (q.1.2.getD a none).isSome)) with
        | none => (none : Option DAGNode)
        | some e => some (Sum.inr (e.1, e.2.1) : DAGNode)
      | some nd => some nd) :=
    Computable.of_eq (computable_option_match hget hnone (Computable.option_some.comp Computable.snd))
      (fun q => by cases q.1.2.getD q.2 none <;> rfl)
  apply Computable.of_eq (computable_list_map hlen hbody)
  intro q
  unfold stepAssign
  congr 1; funext k; cases q.2.getD k none <;> cases q.1.find? _ <;> rfl

theorem resolvePat_computable (ar : List ℕ) : Computable (resolvePat ar) := by
  have hfinal : Computable (fun p : FnPat => (stepAssign p.2.2)^[p.1] (initAssign p)) :=
    Computable.of_eq (computable_iterate Computable.fst initAssign_computable
      (stepAssign_computable.comp ((Computable.snd.comp (Computable.snd.comp Computable.fst)).pair Computable.snd)))
      (fun _ => rfl)
  have hall : Computable (fun p : FnPat => ((stepAssign p.2.2)^[p.1] (initAssign p)).all Option.isSome) :=
    Computable.of_eq (computable_list_all hfinal (Primrec.option_isSome.to_comp.comp Computable.snd))
      (fun _ => rfl)
  have hcond : Computable (fun p : FnPat => wfPat ar p && ((stepAssign p.2.2)^[p.1] (initAssign p)).all Option.isSome) :=
    Computable.of_eq (computable_and_bool (wfPat_computable ar) hall) (fun _ => rfl)
  have hgetD : Computable (fun q : FnPat × Option DAGNode => q.2.getD (Sum.inl 0)) := by
    apply Computable.of_eq (computable_option_match Computable.snd (.const (Sum.inl 0 : DAGNode)) Computable.snd)
    intro q; cases q.2 <;> rfl
  have hnodes : Computable (fun p : FnPat => ((stepAssign p.2.2)^[p.1] (initAssign p)).map (fun o => o.getD (Sum.inl 0))) :=
    Computable.of_eq (computable_list_map hfinal hgetD) (fun _ => rfl)
  have hsome : Computable (fun p : FnPat =>
      some (ptRank p.2.1 p.1, ((stepAssign p.2.2)^[p.1] (initAssign p)).map (fun o => o.getD (Sum.inl 0)))) :=
    Computable.of_eq (Computable.option_some.comp ((ptRank_computable.comp ((Computable.fst.comp Computable.snd).pair Computable.fst)).pair hnodes))
      (fun _ => rfl)
  exact Computable.of_eq (computable_ite hcond hsome (.const none)) (fun _ => rfl)

end DAGSemantics

/-! ### Section 5b: Closed Pattern Calculus (`closedFnLevel`, `Least`, `Recover`, `Passes`) -/

section ClosedLevel

/-- All variable indices occurring in `t : FTerm ar ℕ` are strictly below `r`. -/
def FTerm.varsLt {ar : List ℕ} (r : ℕ) : FTerm ar ℕ → Prop
  | .var v => v < r
  | .app _ args => ∀ k, (args k).varsLt r

/-- Cast a term with variables `< r` to `FTerm ar (Fin r)`. -/
def FTerm.toFin {ar : List ℕ} {r : ℕ} : (t : FTerm ar ℕ) → t.varsLt r → FTerm ar (Fin r)
  | .var v, hv => .var ⟨v, hv⟩
  | .app op args, h => .app op (fun k => (args k).toFin (h k))

theorem FTerm.toFin_map_val {ar : List ℕ} {r : ℕ} :
    ∀ (t : FTerm ar ℕ) (ht : t.varsLt r), (t.toFin ht).map Fin.val = t
  | .var _, _ => rfl
  | .app _ args, h => by
    simp only [FTerm.toFin, FTerm.map]
    congr 1; funext k
    exact FTerm.toFin_map_val (args k) (h k)

theorem ptRank_succ (tags : List (Option Bool)) (k : ℕ) :
    ptRank tags (k + 1) = ptRank tags k + if tags.getD k none = some true then 1 else 0 := by
  unfold ptRank
  rw [List.range_succ, List.filter_append, List.length_append]
  simp only [List.filter_cons, List.filter_nil]
  by_cases h : tags.getD k none = some true
  · simp [h]
  · have hb : (tags.getD k none == some true) = false := by
      cases h' : tags.getD k none with
      | none => rfl
      | some b => cases b with | false => rfl | true => exact absurd h' h
    simp [h, hb]

theorem ptRank_mono (tags : List (Option Bool)) {i j : ℕ} (hij : i ≤ j) :
    ptRank tags i ≤ ptRank tags j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => rw [ptRank_succ]; omega

theorem ptRank_strictMono {tags : List (Option Bool)} {i j : ℕ} (hij : i < j)
    (hi : tags.getD i none = some true) : ptRank tags i < ptRank tags j := by
  have h1 : ptRank tags i + 1 = ptRank tags (i + 1) := by rw [ptRank_succ, if_pos hi]
  have h2 := ptRank_mono tags (Nat.succ_le_of_lt hij)
  omega

theorem ptRank_inj {tags : List (Option Bool)} {i j : ℕ}
    (hi : tags.getD i none = some true) (hj : tags.getD j none = some true)
    (heq : ptRank tags i = ptRank tags j) : i = j := by
  rcases lt_trichotomy i j with h | rfl | h
  · exact absurd heq (ne_of_lt (ptRank_strictMono h hi))
  · rfl
  · exact absurd heq.symm (ne_of_lt (ptRank_strictMono h hj))

theorem ptRank_surj {tags : List (Option Bool)} :
    ∀ {n v : ℕ}, v < ptRank tags n → ∃ k < n, tags.getD k none = some true ∧ ptRank tags k = v
  | 0, _, hv => by simp [ptRank] at hv
  | n + 1, v, hv => by
    rw [ptRank_succ] at hv
    by_cases hlt : v < ptRank tags n
    · obtain ⟨k, hkn, ht, hr⟩ := ptRank_surj hlt
      exact ⟨k, Nat.lt_succ_of_lt hkn, ht, hr⟩
    · by_cases ht : tags.getD n none = some true
      · rw [if_pos ht] at hv
        exact ⟨n, Nat.lt_succ_self n, ht, by omega⟩
      · rw [if_neg ht] at hv; omega

theorem initAssign_length (p : FnPat) : (initAssign p).length = p.1 := by
  simp [initAssign]

theorem stepAssign_length (eqs : List (ℕ × List ℕ × ℕ)) (a : List (Option DAGNode)) :
    (stepAssign eqs a).length = a.length := by
  simp [stepAssign]

theorem iter_stepAssign_length (p : FnPat) (t : ℕ) :
    ((stepAssign p.2.2)^[t] (initAssign p)).length = p.1 := by
  induction t with
  | zero => exact initAssign_length p
  | succ t ih => rw [Function.iterate_succ_apply', stepAssign_length, ih]

theorem stepAssign_getD_of_some {eqs : List (ℕ × List ℕ × ℕ)} {a : List (Option DAGNode)}
    {k : ℕ} {nd : DAGNode} (hk : k < a.length) (h : a.getD k none = some nd) :
    (stepAssign eqs a).getD k none = some nd := by
  unfold stepAssign
  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk]
  simp [h]

theorem iter_stepAssign_mono (p : FnPat) {s t k : ℕ} {nd : DAGNode} (hst : s ≤ t) (hk : k < p.1)
    (h : ((stepAssign p.2.2)^[s] (initAssign p)).getD k none = some nd) :
    ((stepAssign p.2.2)^[t] (initAssign p)).getD k none = some nd := by
  induction hst with
  | refl => exact h
  | @step m _ ih =>
    rw [Function.iterate_succ_apply']
    exact stepAssign_getD_of_some (by rw [iter_stepAssign_length]; exact hk) ih

theorem getD_eq_some_of_all_isSome {α : Type*} {l : List (Option α)} {k : ℕ}
    (hall : l.all Option.isSome = true) (hk : k < l.length) :
    ∃ x, l.getD k none = some x := by
  rw [List.all_eq_true] at hall
  have hmem : l[k] ∈ l := List.getElem_mem hk
  have his := hall l[k] hmem
  cases h : l[k] with
  | none => simp [h] at his
  | some x =>
    refine ⟨x, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, h]
    rfl

theorem resolvePat_eq_some_inv {ar : List ℕ} {p : FnPat} {r : ℕ} {nodes : List DAGNode}
    (hres : resolvePat ar p = some (r, nodes)) :
    wfPat ar p = true ∧ r = ptRank p.2.1 p.1 ∧ nodes.length = p.1 ∧
    ((stepAssign p.2.2)^[p.1] (initAssign p)).all Option.isSome = true ∧
    nodes = ((stepAssign p.2.2)^[p.1] (initAssign p)).map (fun o => o.getD (Sum.inl 0)) := by
  unfold resolvePat at hres
  split at hres
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    cases hres
    refine ⟨hc.1, rfl, ?_, hc.2, rfl⟩
    simp [iter_stepAssign_length]
  · cases hres

/-- Core soundness invariant for `resolvePat`: every node assigned by round `t ≤ p.1` decodes
with fuel `t + 1` to a term with variables `< ptRank p.2.1 p.1`, and in any `FnCopy` evaluates to `d k`. -/
theorem resolvePat_round_sound {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar) {p : FnPat} {r : ℕ} {nodes : List DAGNode}
    (hres : resolvePat ar p = some (r, nodes)) :
    ∀ t ≤ p.1, ∀ k (hk : k < p.1) (nd : DAGNode),
      ((stepAssign p.2.2)^[t] (initAssign p)).getD k none = some nd →
      ∃ (tm : FTerm ar ℕ) (hlt : tm.varsLt r),
        dagToFTerm ar nodes (t + 1) k = some tm ∧
        ∀ {I : Type u} [LinearOrder I] {d : Fin p.1 → KI hE H I},
          FnCopy hE H F p I d →
          ∀ (σ : Fin r → I),
            (∀ (j : Fin p.1) (hj : p.2.1.getD j.1 none = some true),
              d j = kpt hE H (σ ⟨ptRank p.2.1 j.1, by
                have ⟨_, hr, _, _, _⟩ := resolvePat_eq_some_inv hres
                rw [hr]; exact ptRank_strictMono j.2 hj⟩)) →
            d ⟨k, hk⟩ = evalF hE H F I ((tm.toFin hlt).map σ) := by
  obtain ⟨hwf, rfl, hlen, hall, hnodes⟩ := resolvePat_eq_some_inv hres
  have hnode_eq : ∀ {k : ℕ} {nd : DAGNode}, k < p.1 →
      ((stepAssign p.2.2)^[p.1] (initAssign p)).getD k none = some nd →
      nodes[k]? = some nd := by
    intro k nd hk hget
    rw [hnodes, List.getElem?_map]
    rw [List.getD_eq_getElem?_getD] at hget
    have hlt : k < ((stepAssign p.2.2)^[p.1] (initAssign p)).length := by
      rw [iter_stepAssign_length]; exact hk
    rw [List.getElem?_eq_getElem hlt] at hget ⊢
    simp only [Option.getD_some] at hget
    simp [hget]
  intro t
  induction t with
  | zero =>
    intro ht k hk nd hget
    have hfin := iter_stepAssign_mono p ht hk hget
    have hnk := hnode_eq hk hfin
    simp only [Function.iterate_zero, id_eq, initAssign, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_range hk] at hget
    simp only [Option.map_some, Option.getD_some] at hget
    split at hget
    · rename_i htag
      have htag' : p.2.1.getD k none = some true := by
        cases h' : p.2.1.getD k none with
        | none => simp [h'] at htag
        | some b => cases b with | false => simp [h'] at htag | true => rfl
      cases hget
      have hlt : ptRank p.2.1 k < ptRank p.2.1 p.1 := ptRank_strictMono hk htag'
      refine ⟨.var (ptRank p.2.1 k), hlt, ?_, ?_⟩
      · simp [dagToFTerm, hnk]
      · intro I _ d _ σ hσ
        exact hσ ⟨k, hk⟩ htag'
    · cases hget
  | succ t ih =>
    intro ht k hk nd hget
    have hprev_len : ((stepAssign p.2.2)^[t] (initAssign p)).length = p.1 := iter_stepAssign_length p t
    have hfin := iter_stepAssign_mono p ht hk hget
    have hnk := hnode_eq hk hfin
    rw [Function.iterate_succ_apply'] at hget
    unfold stepAssign at hget
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by rw [hprev_len]; exact hk)] at hget
    simp only [Option.map_some, Option.getD_some] at hget
    cases hprev : ((stepAssign p.2.2)^[t] (initAssign p)).getD k none with
    | some nd0 =>
      rw [hprev] at hget
      cases hget
      obtain ⟨tm, hlt, hdec, hev⟩ := ih (Nat.le_of_succ_le ht) k hk nd0 hprev
      exact ⟨tm, hlt, dagToFTerm_mono (Nat.le_succ _) hdec, hev⟩
    | none =>
      rw [hprev] at hget
      cases hfind : p.2.2.find? (fun e => (e.2.2 == k) && e.2.1.all (fun a => (((stepAssign p.2.2)^[t] (initAssign p)).getD a none).isSome)) with
      | none => rw [hfind] at hget; cases hget
      | some e =>
        rw [hfind] at hget
        cases hget
        have he_mem : e ∈ p.2.2 := List.mem_of_find?_eq_some hfind
        have he_prop := List.find?_some hfind
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at he_prop
        have he_wf : wfEq ar p.1 e = true := by
          unfold wfPat at hwf
          rw [List.all_eq_true] at hwf
          exact hwf e he_mem
        unfold wfEq at he_wf
        simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he_wf
        obtain ⟨⟨⟨hr, hlen_e⟩, hargs_lt⟩, _⟩ := he_wf
        have hlen_get : e.2.1.length = ar.get ⟨e.1, hr⟩ := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hr] at hlen_e
          simpa using hlen_e
        have hchild : ∀ j : Fin (ar.get ⟨e.1, hr⟩),
            ∃ (tm : FTerm ar ℕ) (hlt : tm.varsLt (ptRank p.2.1 p.1)),
              dagToFTerm ar nodes (t + 1) (e.2.1.getD j.1 0) = some tm ∧
              ∀ {I : Type u} [LinearOrder I] {d : Fin p.1 → KI hE H I},
                FnCopy hE H F p I d →
                ∀ (σ : Fin (ptRank p.2.1 p.1) → I),
                  (∀ (j' : Fin p.1) (hj' : p.2.1.getD j'.1 none = some true),
                    d j' = kpt hE H (σ ⟨ptRank p.2.1 j'.1, ptRank_strictMono j'.2 hj'⟩)) →
                  d ⟨e.2.1.getD j.1 0, by
                    have hjm : e.2.1.getD j.1 0 ∈ e.2.1 := by
                      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
                      exact List.getElem_mem (by omega)
                    exact hargs_lt _ hjm⟩ = evalF hE H F I ((tm.toFin hlt).map σ) := by
          intro j
          have hj_lt : j.1 < e.2.1.length := by omega
          have hjm : e.2.1.getD j.1 0 ∈ e.2.1 := by
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj_lt]
            exact List.getElem_mem hj_lt
          have ha_lt : e.2.1.getD j.1 0 < p.1 := hargs_lt _ hjm
          have his := he_prop.2 _ hjm
          cases hga : ((stepAssign p.2.2)^[t] (initAssign p)).getD (e.2.1.getD j.1 0) none with
          | none => simp [hga] at his
          | some nd_a =>
            exact ih (Nat.le_of_succ_le ht) (e.2.1.getD j.1 0) ha_lt nd_a hga
        choose tm_c hlt_c hdec_c hev_c using hchild
        refine ⟨.app ⟨e.1, hr⟩ tm_c, hlt_c, ?_, ?_⟩
        · simp only [dagToFTerm, hnk, hr, ↓reduceDIte, hlen_get, ↓reduceIte]
          have hseq : seqFin (fun j : Fin (ar.get ⟨e.1, hr⟩) => dagToFTerm ar nodes (t + 1) (e.2.1.getD j.1 0)) = some tm_c :=
            seqFin_eq_some_iff.mpr hdec_c
          simp [hseq]
        · intro I _ d hd σ hσ
          obtain ⟨hr', hl', hargs', hres', heq⟩ := hd.2.2 e he_mem
          have hek : (⟨e.2.2, hres'⟩ : Fin p.1) = ⟨k, hk⟩ := Fin.ext he_prop.1
          rw [← hek, ← heq]
          change opF hE H F I ⟨e.1, hr'⟩ _ = opF hE H F I ⟨e.1, hr⟩ _
          congr 1; funext j
          exact hev_c j hd σ hσ

/-- Full specification of a closed pattern resolved by `resolvePat ar p = some (r, nodes)`. -/
theorem resolvePat_spec {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar) {p : FnPat} {r : ℕ} {nodes : List DAGNode}
    (hres : resolvePat ar p = some (r, nodes)) :
    ∃ (tm : Fin p.1 → FTerm ar ℕ) (hlt : ∀ k, (tm k).varsLt r),
      (∀ k : Fin p.1, dagToFTerm ar nodes (p.1 + 1) k.1 = some (tm k)) ∧
      (∀ {I : Type u} [LinearOrder I] {d : Fin p.1 → KI hE H I},
        FnCopy hE H F p I d →
        ∃ (σ : Fin r → I), StrictMono σ ∧
          ∀ k : Fin p.1, d k = evalF hE H F I (((tm k).toFin (hlt k)).map σ)) := by
  obtain ⟨hwf, rfl, hlen, hall, hnodes⟩ := resolvePat_eq_some_inv hres
  have hex : ∀ k : Fin p.1, ∃ (tm : FTerm ar ℕ) (hlt : tm.varsLt (ptRank p.2.1 p.1)),
      dagToFTerm ar nodes (p.1 + 1) k.1 = some tm ∧
      ∀ {I : Type u} [LinearOrder I] {d : Fin p.1 → KI hE H I},
        FnCopy hE H F p I d →
        ∀ (σ : Fin (ptRank p.2.1 p.1) → I),
          (∀ (j : Fin p.1) (hj : p.2.1.getD j.1 none = some true),
            d j = kpt hE H (σ ⟨ptRank p.2.1 j.1, ptRank_strictMono j.2 hj⟩)) →
          d k = evalF hE H F I ((tm.toFin hlt).map σ) := by
    intro k
    obtain ⟨nd, hnd⟩ := getD_eq_some_of_all_isSome hall (by rw [iter_stepAssign_length]; exact k.2)
    exact resolvePat_round_sound hE H F hres p.1 le_rfl k.1 k.2 nd hnd
  choose tm hlt hdec hev using hex
  refine ⟨tm, hlt, hdec, ?_⟩
  intro I _ d hd
  -- Build σ : Fin (ptRank p.2.1 p.1) → I from the point-tagged nodes of d
  have hpt : ∀ v : Fin (ptRank p.2.1 p.1), ∃ i : I,
      ∃ k : Fin p.1, p.2.1.getD k.1 none = some true ∧ ptRank p.2.1 k.1 = v.1 ∧ d k = kpt hE H i := by
    intro v
    obtain ⟨k, hkp, htag, hrk⟩ := ptRank_surj v.2
    have hdk := hd.2.1 ⟨k, hkp⟩
    rw [htag] at hdk
    obtain ⟨i, hi⟩ := hdk
    exact ⟨i, ⟨k, hkp⟩, htag, hrk, hi⟩
  choose σ hσ_k hσ_tag hσ_rank hσ_eq using hpt
  have hσ_mono : StrictMono σ := by
    intro a b hab
    have hlt_k : (hσ_k a).1 < (hσ_k b).1 := by
      rcases lt_trichotomy (hσ_k a).1 (hσ_k b).1 with h | heq | h
      · exact h
      · have := hσ_rank a; rw [heq, hσ_rank b] at this; exact absurd this (ne_of_lt hab)
      · have := ptRank_strictMono h (hσ_tag b)
        rw [hσ_rank b, hσ_rank a] at this; omega
    have hdk := hd.1 hlt_k
    rw [hσ_eq a, hσ_eq b] at hdk
    exact (kpt_mono hE H).lt_iff_lt.mp hdk
  refine ⟨σ, hσ_mono, fun k => hev k hd σ ?_⟩
  intro j hj
  let v : Fin (ptRank p.2.1 p.1) := ⟨ptRank p.2.1 j.1, ptRank_strictMono j.2 hj⟩
  have hjk : hσ_k v = j := Fin.ext (ptRank_inj (hσ_tag v) hj (hσ_rank v))
  rw [← hjk]
  exact hσ_eq v

/-- Every copy of a closed pattern lands inside `TermHull hE H F I`. -/
theorem closedPat_copy_in_hull {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar) {p : FnPat} (hcl : IsClosed ar p)
    {I : Type u} [LinearOrder I] {d : Fin p.1 → KI hE H I} (hd : FnCopy hE H F p I d) :
    ∀ k : Fin p.1, ∃ t : FTerm ar I, evalF hE H F I t = d k := by
  unfold IsClosed at hcl
  cases hres : resolvePat ar p with
  | none => simp [hres] at hcl
  | some rn =>
    obtain ⟨tm, hlt, _, hcop⟩ := resolvePat_spec hE H F hres
    obtain ⟨σ, _, hdeq⟩ := hcop hd
    intro k
    exact ⟨((tm k).toFin (hlt k)).map σ, (hdeq k).symm⟩

/-- Pointwise-least strictly increasing `Fin r → I` in any `Good` linear order `I` with `Has I r`. -/
theorem exists_least_strictMono {I : Type u} [LinearOrder I] (hG : MainBench.Good I)
    {r : ℕ} (hr : MainBench.Has I r) :
    ∃ ι : Fin r → I, StrictMono ι ∧ ∀ σ : Fin r → I, StrictMono σ → ∀ v : Fin r, ι v ≤ σ v := by
  have hnth : ∀ v : Fin r, ∃ i : I, MainBench.Nth v.1 i := by
    intro v
    apply hG v.1
    obtain ⟨σ, hσ⟩ := hr
    exact ⟨fun j : Fin (v.1 + 1) => σ ⟨j.1, by omega⟩, fun a b h => hσ h⟩
  choose ι hι using hnth
  have hι_le : ∀ (σ : Fin r → I), StrictMono σ → ∀ v : Fin r, ι v ≤ σ v := by
    intro σ hσ v
    exact (hι v).2 (fun j : Fin (v.1 + 1) => σ ⟨j.1, by omega⟩) (fun a b h => hσ h)
  have hι_mono : StrictMono ι := by
    intro a b hab
    obtain ⟨σ, hσ⟩ := hr
    -- `Nth b.1 (ι b)` gives `f : Fin (b.1 + 1) → I` strictly monotone with `f (Fin.last b.1) = ι b`
    obtain ⟨f, hf, hfl⟩ := (hι b).1
    have h1 : ι a ≤ f ⟨a.1, by omega⟩ :=
      (hι a).2 (fun j : Fin (a.1 + 1) => f ⟨j.1, by omega⟩) (fun x y h => hf h)
    have h2 : f ⟨a.1, by omega⟩ < f (Fin.last b.1) := hf (by simp [Fin.lt_def]; exact hab)
    exact lt_of_le_of_lt h1 (hfl ▸ h2)
  exact ⟨ι, hι_mono, hι_le⟩

/-- **Question 2 (Least copies for closed patterns)**: for every finite `F`, every `Good` linear order `I`,
and every closed pattern `p` that occurs in `I`, there is a pointwise-least copy `c*` of `p` in `KI hE H I`
(hence also in `TermHull hE H F I`), given by evaluating `p`'s terms at the least strictly increasing tuple `ι`. -/
theorem closedPat_leastCopy {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar) {I : Type u} [LinearOrder I] (hG : MainBench.Good I)
    {p : FnPat} (hcl : IsClosed ar p) {d0 : Fin p.1 → KI hE H I} (hd0 : FnCopy hE H F p I d0) :
    ∃ cstar : Fin p.1 → KI hE H I,
      FnCopy hE H F p I cstar ∧ ∀ d, FnCopy hE H F p I d → ∀ k, cstar k ≤ d k := by
  unfold IsClosed at hcl
  cases hres : resolvePat ar p with
  | none => simp [hres] at hcl
  | some rn =>
    rcases rn with ⟨r, nodes⟩
    obtain ⟨tm, hlt, _, hcop⟩ := resolvePat_spec hE H F hres
    obtain ⟨σ0, hσ0, hd0_eq⟩ := hcop hd0
    obtain ⟨ι, hι, hι_min⟩ := exists_least_strictMono hG ⟨σ0, hσ0⟩
    let cstar : Fin p.1 → KI hE H I := fun k => evalF hE H F I (((tm k).toFin (hlt k)).map ι)
    have hcstar_copy : FnCopy hE H F p I cstar := by
      refine ⟨?_, ?_, ?_⟩
      · intro a b hab
        have hlt0 := hd0.1 hab
        rw [hd0_eq a, hd0_eq b] at hlt0
        have hle1 : TermLE hE H F (tm a) (tm b) := by
          have := (evalF_le_iff_termLE hE H F hσ0 ((tm a).toFin (hlt a)) ((tm b).toFin (hlt b))).mp (le_of_lt hlt0)
          rwa [FTerm.toFin_map_val, FTerm.toFin_map_val] at this
        have hnle : ¬ TermLE hE H F (tm b) (tm a) := by
          intro hcontra
          have := (evalF_le_iff_termLE hE H F hσ0 ((tm b).toFin (hlt b)) ((tm a).toFin (hlt a))).mpr (by
            rwa [FTerm.toFin_map_val, FTerm.toFin_map_val])
          exact not_le_of_gt hlt0 this
        have hcle := (evalF_le_iff_termLE hE H F hι ((tm a).toFin (hlt a)) ((tm b).toFin (hlt b))).mpr (by
          rwa [FTerm.toFin_map_val, FTerm.toFin_map_val])
        have hcnle : ¬ cstar b ≤ cstar a := fun hba => hnle (by
          have := (evalF_le_iff_termLE hE H F hι ((tm b).toFin (hlt b)) ((tm a).toFin (hlt a))).mp hba
          rwa [FTerm.toFin_map_val, FTerm.toFin_map_val] at this)
        exact lt_of_le_not_ge hcle hcnle
      · intro k
        have hk0 := hd0.2.1 k
        cases htag : p.2.1.getD k.1 none with
        | none => trivial
        | some b =>
          rw [htag] at hk0
          cases b with
          | true =>
            rw [hd0_eq k] at hk0
            exact (evalF_isPt_iff hE H F hι ((tm k).toFin (hlt k))).mpr
              ((evalF_isPt_iff hE H F hσ0 ((tm k).toFin (hlt k))).mp hk0)
          | false =>
            rw [hd0_eq k] at hk0
            intro hpt
            exact hk0 ((evalF_isPt_iff hE H F hσ0 ((tm k).toFin (hlt k))).mpr
              ((evalF_isPt_iff hE H F hι ((tm k).toFin (hlt k))).mp hpt))
      · intro e he
        obtain ⟨hr, hl, hargs, hres', heq0⟩ := hd0.2.2 e he
        refine ⟨hr, hl, hargs, hres', ?_⟩
        let lhsT : FTerm ar (Fin r) := .app ⟨e.1, hr⟩ (fun j => ((tm ⟨e.2.1.getD j.1 0, hargs j⟩).toFin (hlt _)))
        let rhsT : FTerm ar (Fin r) := (tm ⟨e.2.2, hres'⟩).toFin (hlt _)
        have heq0' : evalF hE H F I (lhsT.map σ0) = evalF hE H F I (rhsT.map σ0) := by
          simpa [lhsT, rhsT, FTerm.map, evalF, ← hd0_eq] using heq0
        have hle1 := (evalF_le_iff_termLE hE H F hι lhsT rhsT).mpr
          ((evalF_le_iff_termLE hE H F hσ0 lhsT rhsT).mp (le_of_eq heq0'))
        have hle2 := (evalF_le_iff_termLE hE H F hι rhsT lhsT).mpr
          ((evalF_le_iff_termLE hE H F hσ0 rhsT lhsT).mp (le_of_eq heq0'.symm))
        exact le_antisymm hle1 hle2
    refine ⟨cstar, hcstar_copy, fun d hd k => ?_⟩
    obtain ⟨σ, hσ, hd_eq⟩ := hcop hd
    rw [hd_eq k]
    let τ1 : ULift.{u} (Fin r) → I := fun x => ι x.down
    let τ2 : ULift.{u} (Fin r) → I := fun x => σ x.down
    have hτ1 : StrictMono τ1 := fun a b h => hι h
    have hτ2 : StrictMono τ2 := fun a b h => hσ h
    have eq1 : ((tm k).toFin (hlt k)).map ι = (((tm k).toFin (hlt k)).map ULift.up).map τ1 := by
      rw [FTerm.map_comp]; rfl
    have eq2 : ((tm k).toFin (hlt k)).map σ = (((tm k).toFin (hlt k)).map ULift.up).map τ2 := by
      rw [FTerm.map_comp]; rfl
    change evalF hE H F I (((tm k).toFin (hlt k)).map ι) ≤ evalF hE H F I (((tm k).toFin (hlt k)).map σ)
    rw [eq1, eq2, ← kmap_evalF hE H F hτ1, ← kmap_evalF hE H F hτ2]
    exact kmap_shift hE H hτ1 hτ2 (fun x => hι_min σ hσ x.down) _

/-- The closed-pattern level on `TermHull hE H F w.I` over all linear orders `Ix`. -/
noncomputable def closedFnLevel {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar) : Level.{u+1, u+1} where
  Pat := FnPat
  size := Prod.fst
  size_comp := Computable.fst
  World := Ix.{u}
  Pt w := TermHull hE H F w.I
  Copy p w d := IsClosed ar p ∧ FnCopy hE H F p w.I (Subtype.val ∘ d)
  Emb w w' g := ∃ (σ : w.I → w'.I) (h : StrictMono σ), g = tmap hE H F h

/-- **Question 2 (Full recovery on `TermHull`)**: for every `F` and all worlds `w, w' : Ix`,
a map `TermHull I → TermHull J` carries closed-pattern copies iff it is `tmap hE H F hσ`. -/
theorem closedFnLevel_recover {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar) : (closedFnLevel hE H F).Recover := by
  classical
  intro w w' g
  constructor
  · rintro ⟨σ, hσ, rfl⟩ p d ⟨hcl, hd⟩
    exact ⟨hcl, kmap_fnCopy hE H F hσ hd⟩
  · intro hg
    -- Helper: every finite set of terms `S : Finset (FTerm ar w.I)` gives a closed pattern containing all subterms
    -- First, recover `σ : w.I → w'.I` from the 1-node closed point pattern `(1, [some true], [])`
    have hpt1_cl : IsClosed ar (1, [some true], []) := by decide
    have hpt2_cl : IsClosed ar (2, [some true, some true], []) := by decide
    have hpt : ∀ i : w.I, ∃ j : w'.I, (g ⟨kpt hE H i, ⟨.var i, rfl⟩⟩).1 = kpt hE H j := by
      intro i
      let d : Fin 1 → TermHull hE H F w.I := ![⟨kpt hE H i, ⟨.var i, rfl⟩⟩]
      have hd : (closedFnLevel hE H F).Copy (1, [some true], []) w d := by
        refine ⟨hpt1_cl, fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _),
          fun k => by fin_cases k; exact ⟨i, rfl⟩, fun _ h => by simp at h⟩
      exact (hg _ d hd).2.2.1 0
    choose σ hσ_eq using hpt
    have hσ_mono : StrictMono σ := by
      intro a b hab
      let d : Fin 2 → TermHull hE H F w.I := ![⟨kpt hE H a, ⟨.var a, rfl⟩⟩, ⟨kpt hE H b, ⟨.var b, rfl⟩⟩]
      have hd : (closedFnLevel hE H F).Copy (2, [some true, some true], []) w d := by
        refine ⟨hpt2_cl, ?_, fun k => by fin_cases k <;> [exact ⟨a, rfl⟩; exact ⟨b, rfl⟩], fun _ h => by simp at h⟩
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all [d, kpt_mono hE H hab]
      have hlt := (hg _ d hd).2.1 (show (0 : Fin 2) < 1 by decide)
      change (g ⟨kpt hE H a, ⟨.var a, rfl⟩⟩).1 < (g ⟨kpt hE H b, ⟨.var b, rfl⟩⟩).1 at hlt
      rw [hσ_eq a, hσ_eq b] at hlt
      exact (kpt_mono hE H).lt_iff_lt.mp hlt
    refine ⟨σ, hσ_mono, ?_⟩
    -- Prove by induction on `t : FTerm ar w.I` that `(g ⟨evalF t, _⟩).1 = evalF (t.map σ)`
    -- Collect all subterms of `t` into a Finset of `KI` values, build a closed pattern!
    -- Even simpler: prove a helper that any term `t` embeds in a closed pattern!
    have hsub : ∀ t : FTerm ar w.I, ∃ (S : Finset (KI hE H w.I)),
        evalF hE H F w.I t ∈ S ∧
        (∀ x ∈ S, ∃ u : FTerm ar w.I, evalF hE H F w.I u = x) ∧
        (∀ x ∈ S, (∃ i : w.I, x = kpt hE H i) ∨
          ∃ (r : Fin ar.length) (v : Fin (ar.get r) → KI hE H w.I),
            (∀ k, v k ∈ S) ∧ opF hE H F w.I r v = x) := by
      intro t
      induction t with
      | var i =>
        exact ⟨{kpt hE H i}, Finset.mem_singleton_self _,
          fun x hx => ⟨.var i, by simp_all [evalF]⟩,
          fun x hx => Or.inl ⟨i, by simp_all⟩⟩
      | app r args ih =>
        choose S hmem hterm hgen using ih
        let y := opF hE H F w.I r (fun k => evalF hE H F w.I (args k))
        let U : Finset (KI hE H w.I) := insert y (Finset.univ.biUnion S)
        refine ⟨U, Finset.mem_insert_self _ _, fun x hx => ?_, fun x hx => ?_⟩
        · rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact ⟨.app r args, rfl⟩
          · obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx'
            exact hterm k x hxk
        · rcases Finset.mem_insert.mp hx with rfl | hx'
          · exact Or.inr ⟨r, fun k => evalF hE H F w.I (args k),
              fun k => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hmem k⟩), rfl⟩
          · obtain ⟨k, _, hxk⟩ := Finset.mem_biUnion.mp hx'
            rcases hgen k x hxk with hpt | ⟨r', v', hv', heq'⟩
            · exact Or.inl hpt
            · exact Or.inr ⟨r', v', fun j => Finset.mem_insert_of_mem
                (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hv' j⟩), heq'⟩
    -- Actually we need an acyclic (DAG) subterm closure so `resolvePat` terminates!
    -- Build it directly by induction on `t` with an explicit depth function `depth : KI → ℕ`!
    have hdag : ∀ t : FTerm ar w.I,
        (g ⟨evalF hE H F w.I t, ⟨t, rfl⟩⟩).1 = evalF hE H F w'.I (t.map σ) := by
      -- Build a list of distinct elements in bottom-up order? No, `FnCopy` requires `StrictMono`!
      -- Instead, collect all subterms of `t` with a depth bound: `depth(var i) = 0`, `depth(app r args) = 1 + max depth(args)`.
      -- For every `x ∈ S`, tag `some true` iff `∃ i, x = kpt i`, and include equations for all `app` subterms!
      -- Then by induction on `u`'s term height, `evalF u` gets assigned by round `height(u)`!
      let rec subterms : FTerm ar w.I → Finset (FTerm ar w.I)
        | .var i => {.var i}
        | .app r args => insert (.app r args) (Finset.univ.biUnion fun k => subterms (args k))
      have hself : ∀ u : FTerm ar w.I, u ∈ subterms u := by
        intro u; cases u <;> simp [subterms]
      have hchild_mem : ∀ {r : Fin ar.length} {args : Fin (ar.get r) → FTerm ar w.I} {u : FTerm ar w.I},
          .app r args ∈ subterms u → ∀ k, args k ∈ subterms u := by
        intro r args u hu k
        induction u with
        | var i => simp [subterms] at hu
        | app r' args' ih =>
          simp only [subterms, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and] at hu ⊢
          rcases hu with heq | ⟨j, hj⟩
          · cases heq
            exact Or.inr ⟨k, hself (args k)⟩
          · exact Or.inr ⟨j, ih j hj⟩
      intro t
      let T : Finset (FTerm ar w.I) := subterms t
      let S : Finset (KI hE H w.I) := T.image (evalF hE H F w.I)
      let e := S.orderEmbOfFin rfl
      have hsurj : ∀ z ∈ S, ∃ idx : Fin S.card, e idx = z := fun z hz => by
        rw [← Finset.range_orderEmbOfFin S rfl] at hz; exact hz
      choose idx hidx using fun (u : FTerm ar w.I) (hu : u ∈ T) =>
        hsurj (evalF hE H F w.I u) (Finset.mem_image_of_mem _ hu)
      let tags : List (Option Bool) :=
        List.ofFn (fun k : Fin S.card => if ∃ i : w.I, e k = kpt hE H i then some true else none)
      let eqs : List (ℕ × List ℕ × ℕ) :=
        T.attach.toList.filterMap (fun ⟨u, hu⟩ =>
          match u with
          | .var _ => none
          | .app r args =>
            some (r.1, List.ofFn (fun k => (idx (args k) (hchild_mem hu k)).1), (idx (.app r args) hu).1))
      let p : FnPat := (S.card, tags, eqs)
      have hwf : wfPat ar p = true := by
        unfold wfPat
        rw [List.all_eq_true]
        intro eq heq
        simp only [p, eqs, List.mem_filterMap, Finset.mem_toList, Finset.mem_attach, true_and] at heq
        obtain ⟨⟨u, hu⟩, hmatch⟩ := heq
        cases u with
        | var _ => simp at hmatch
        | app r args =>
          simp only [Option.some.injEq] at hmatch
          subst hmatch
          unfold wfEq
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
          refine ⟨⟨⟨r.2, ?_⟩, ?_⟩, (idx (.app r args) hu).2⟩
          · rw [List.length_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem r.2]
            rfl
          · intro a ha
            rw [List.mem_ofFn] at ha
            obtain ⟨k, rfl⟩ := ha
            exact (idx (args k) (hchild_mem hu k)).2
      -- Prove every `u ∈ T` is assigned in `(stepAssign eqs)^[height u] (initAssign p)`
      let rec height : FTerm ar w.I → ℕ
        | .var _ => 0
        | .app _ args => 1 + Finset.univ.sup (fun k => height (args k))
      -- Actually, any `u ∈ T` is assigned within `S.card` steps!
      -- Wait: `height u` could exceed `S.card` ONLY if there is a repeated `KI` value,
      -- so instead induct on `k`? Even simpler: prove by induction on `n = (remaining unassigned)` that
      -- if `∃ u ∈ T` unassigned, take one of minimal `height`; its children are all assigned, so it gets assigned in 1 step!
      -- Since there are at most `S.card` nodes, after `S.card` steps ALL nodes are assigned!
      have hall_assigned : ((stepAssign p.2.2)^[p.1] (initAssign p)).all Option.isSome = true := by
        -- Count of `isSome` entries increases by at least 1 at each step until all are `isSome`
        have hstep_inc : ∀ a : List (Option DAGNode), a.length = S.card →
            (∀ i : Fin S.card, (∃ x : w.I, e i = kpt hE H x) → (a.getD i.1 none).isSome = true) →
            a.all Option.isSome = false →
            (a.countP Option.isSome) < ((stepAssign p.2.2 a).countP Option.isSome) := by
          intro a hal hpts hnotall
          -- Some node `k < S.card` has `a.getD k none = none`, so some `u ∈ T` has `a.getD (idx u hu) none = none`
          have hex_u : ∃ u : {u // u ∈ T}, (a.getD (idx u.1 u.2).1 none).isSome = false := by
            rw [List.all_eq_false] at hnotall
            obtain ⟨o, ho_mem, ho_f⟩ := hnotall
            obtain ⟨k, hk, hok⟩ := List.getElem_of_mem ho_mem
            have hk' : k < S.card := hal ▸ hk
            have hek_mem : e ⟨k, hk'⟩ ∈ S := by
              rw [← Finset.range_orderEmbOfFin S rfl]; exact ⟨⟨k, hk'⟩, rfl⟩
            obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp hek_mem
            have hidx_eq : idx u hu = ⟨k, hk'⟩ := e.injective (by rw [hidx u hu, heu])
            refine ⟨⟨u, hu⟩, ?_⟩
            rw [hidx_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hok]
            simpa using ho_f
          -- Pick `u0 ∈ T` of minimal `height` among unassigned elements of `T`
          let U_un := T.attach.filter (fun u => (a.getD (idx u.1 u.2).1 none).isSome = false)
          have hU_ne : U_un.Nonempty := by
            obtain ⟨u, hu⟩ := hex_u
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu⟩⟩
          obtain ⟨⟨u0, hu0⟩, hu0_mem, hu0_min⟩ := Finset.exists_min_image U_un (fun u => height u.1) hU_ne
          have hu0_none : a.getD (idx u0 hu0).1 none = none := by
            have hf := (Finset.mem_filter.mp hu0_mem).2
            cases h : a.getD (idx u0 hu0).1 none with
            | none => rfl
            | some _ => simp [h] at hf
          cases u0 with
          | var i =>
            have h1 := hpts (idx (.var i) hu0) ⟨i, hidx (.var i) hu0⟩
            simp [hu0_none] at h1
          | app r args =>
            -- Every child `args k` has strictly smaller height, so it IS assigned in `a`!
            have hch_some : ∀ k : Fin (ar.get r), (a.getD (idx (args k) (hchild_mem hu0 k)).1 none).isSome = true := by
              intro k
              by_contra hcon
              have hch_f : (a.getD (idx (args k) (hchild_mem hu0 k)).1 none).isSome = false :=
                Bool.eq_false_iff.mpr hcon
              have hch_in : (⟨args k, hchild_mem hu0 k⟩ : {u // u ∈ T}) ∈ U_un :=
                Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hch_f⟩
              have hle := hu0_min _ hch_in
              have hlt : height (args k) < height (.app r args) := by
                change height (args k) < 1 + Finset.univ.sup (fun j => height (args j))
                have : height (args k) ≤ Finset.univ.sup (fun j => height (args j)) :=
                  Finset.le_sup (f := fun j => height (args j)) (Finset.mem_univ k)
                omega
              omega
            -- The equation for `(.app r args)` is in `p.2.2` and satisfies the `find?` predicate for `idx (.app r args) hu0`
            have heq_in : (r.1, List.ofFn (fun k => (idx (args k) (hchild_mem hu0 k)).1), (idx (.app r args) hu0).1) ∈ p.2.2 := by
              simp only [p, eqs, List.mem_filterMap, Finset.mem_toList, Finset.mem_attach, true_and]
              exact ⟨⟨.app r args, hu0⟩, rfl⟩
            have hnew_some : ((stepAssign p.2.2 a).getD (idx (.app r args) hu0).1 none).isSome = true := by
              unfold stepAssign
              rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by rw [hal]; exact (idx _ _).2)]
              simp only [Option.map_some, Option.getD_some, hu0_none]
              cases hfind : p.2.2.find? (fun eq => (eq.2.2 == (idx (.app r args) hu0).1) && eq.2.1.all (fun x => (a.getD x none).isSome)) with
              | some _ => rfl
              | none =>
                exfalso
                have hnone := List.find?_eq_none.mp hfind _ heq_in
                simp only [beq_self_eq_true, Bool.true_and, List.all_eq_true, Bool.not_eq_true] at hnone
                have : ∀ x ∈ List.ofFn (fun k => (idx (args k) (hchild_mem hu0 k)).1), (a.getD x none).isSome = true := by
                  intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨k, rfl⟩ := hx; exact hch_some k
                exact Bool.false_ne_true (hnone ▸ (List.all_eq_true.mpr this))
            -- Now `countP Option.isSome` strictly increases because every `isSome` stays `isSome` and `idx (.app r args) hu0` flips!
            have hle_count : ∀ n ≤ S.card,
                ((List.range n).countP (fun j => (a.getD j none).isSome)) +
                  (if (idx (.app r args) hu0).1 < n then 1 else 0) ≤
                ((List.range n).countP (fun j => ((stepAssign p.2.2 a).getD j none).isSome)) := by
              intro n hn
              induction n with
              | zero => simp
              | succ m ihm =>
                rw [List.range_succ, List.countP_append, List.countP_append]
                simp only [List.countP_cons, List.countP_nil]
                have hm_le := ihm (Nat.le_of_succ_le hn)
                by_cases hmeq : (idx (.app r args) hu0).1 = m
                · rw [← hmeq]
                  simp only [hu0_none, Option.isSome_none, hnew_some, lt_self_iff_false, ↓reduceIte,
                    Nat.lt_succ_self] at *
                  omega
                · have hmono_m : (if (a.getD m none).isSome then 1 else 0) ≤
                      (if ((stepAssign p.2.2 a).getD m none).isSome then 1 else 0) := by
                    cases hga : a.getD m none with
                    | none => simp
                    | some nd =>
                      rw [stepAssign_getD_of_some (by omega) hga]; simp
                  have hlt_iff : (idx (.app r args) hu0).1 < m + 1 ↔ (idx (.app r args) hu0).1 < m := by omega
                  simp only [hlt_iff]
                  omega
            have hcount_eq : ∀ l : List (Option DAGNode),
                l.countP Option.isSome = (List.range l.length).countP (fun j => (l.getD j none).isSome) := by
              intro l
              have hl_eq : l = (List.range l.length).map (fun j => l.getD j none) := by
                apply List.ext_getElem (by simp)
                intro i hi1 hi2
                simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi1]
              conv_lhs => rw [hl_eq]
              rw [List.countP_map]; rfl
            have h1 := hle_count S.card le_rfl
            rw [if_pos (idx (.app r args) hu0).2] at h1
            rw [hcount_eq a, hcount_eq (stepAssign p.2.2 a), stepAssign_length, hal]
            omega
        have hpts_iter : ∀ m (i : Fin S.card), (∃ x : w.I, e i = kpt hE H x) →
            (((stepAssign p.2.2)^[m] (initAssign p)).getD i.1 none).isSome = true := by
          intro m i hxi
          have h0 : ((initAssign p).getD i.1 none).isSome = true := by
            simp only [initAssign, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2]
            have htag_i : p.2.1.getD i.1 none = some true := by
              simp [p, tags, List.getD_eq_getElem?_getD, List.getElem?_ofFn, i.2, hxi]
            simp [htag_i]
          cases h0' : (initAssign p).getD i.1 none with
          | none => simp [h0'] at h0
          | some nd =>
            rw [iter_stepAssign_mono p (Nat.zero_le m) i.2 h0']
            rfl
        have hcount_bound : ∀ m, ((stepAssign p.2.2)^[m] (initAssign p)).all Option.isSome = true ∨
            m ≤ ((stepAssign p.2.2)^[m] (initAssign p)).countP Option.isSome := by
          intro m
          induction m with
          | zero => exact Or.inr (Nat.zero_le _)
          | succ k ih =>
            cases ha : ((stepAssign p.2.2)^[k] (initAssign p)).all Option.isSome with
            | true =>
              left
              rw [List.all_eq_true] at ha ⊢
              intro o ho
              obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
              rw [Function.iterate_succ_apply', stepAssign_length, iter_stepAssign_length] at hj
              obtain ⟨nd, hnd⟩ := getD_eq_some_of_all_isSome (List.all_eq_true.mpr ha)
                (by rw [iter_stepAssign_length]; exact hj)
              have hnext := stepAssign_getD_of_some (eqs := p.2.2) (by rw [iter_stepAssign_length]; exact hj) hnd
              rw [Function.iterate_succ_apply']
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [stepAssign_length, iter_stepAssign_length]; exact hj)] at hnext
              simpa using congrArg Option.isSome hnext
            | false =>
              rcases ih with htr | hle
              · simp [ha] at htr
              · right
                rw [Function.iterate_succ_apply']
                have hinc := hstep_inc _ (iter_stepAssign_length p k) (hpts_iter k) ha
                omega
        rcases hcount_bound S.card with hok | hge
        · exact hok
        · have hle_len : ((stepAssign p.2.2)^[S.card] (initAssign p)).countP Option.isSome ≤ S.card := by
            calc _ ≤ ((stepAssign p.2.2)^[S.card] (initAssign p)).length := List.countP_le_length
              _ = S.card := iter_stepAssign_length p S.card
          have heq_len : ((stepAssign p.2.2)^[S.card] (initAssign p)).countP Option.isSome =
              ((stepAssign p.2.2)^[S.card] (initAssign p)).length := by
            rw [iter_stepAssign_length]; omega
          rw [List.countP_eq_length] at heq_len
          exact List.all_eq_true.mpr heq_len
      have hcl_p : IsClosed ar p := by
        unfold IsClosed resolvePat
        simp [hwf, hall_assigned]
      -- Build the copy `d : Fin S.card → TermHull hE H F w.I` of `p`
      have he_hull : ∀ k : Fin S.card, ∃ u : FTerm ar w.I, evalF hE H F w.I u = e k := by
        intro k
        have hmem : e k ∈ S := by rw [← Finset.range_orderEmbOfFin S rfl]; exact ⟨k, rfl⟩
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
        exact ⟨u, hu⟩
      let d : Fin S.card → TermHull hE H F w.I := fun k => ⟨e k, he_hull k⟩
      have hd : (closedFnLevel hE H F).Copy p w d := by
        refine ⟨hcl_p, e.strictMono, ?_, ?_⟩
        · intro k
          simp only [p, tags, List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.2, ↓reduceDIte, Option.getD_some]
          split_ifs with h
          · exact h
          · trivial
        · intro eq heq
          simp only [p, eqs, List.mem_filterMap, Finset.mem_toList, Finset.mem_attach, true_and] at heq
          obtain ⟨⟨u, hu⟩, hmatch⟩ := heq
          cases u with
          | var _ => simp at hmatch
          | app r args =>
            simp only [Option.some.injEq] at hmatch
            subst hmatch
            refine ⟨r.2, by rw [List.length_ofFn], fun k => by
                simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.2, ↓reduceDIte, Option.getD_some]
                exact (idx (args k) (hchild_mem hu k)).2,
              (idx (.app r args) hu).2, ?_⟩
            change opF hE H F w.I r (fun k => e ⟨(List.ofFn (fun j => (idx (args j) (hchild_mem hu j)).1)).getD k.1 0, _⟩) =
              e (idx (.app r args) hu)
            rw [hidx (.app r args) hu]
            change opF hE H F w.I r _ = opF hE H F w.I r (fun k => evalF hE H F w.I (args k))
            congr 1; funext k
            simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.2, ↓reduceDIte, Option.getD_some, Fin.eta]
            exact hidx (args k) (hchild_mem hu k)
      have hgd := (hg p d hd).2
      -- By induction on `u ∈ T`, `(g (d (idx u hu))).1 = evalF (u.map σ)`
      have hagree : ∀ u (hu : u ∈ T), (g (d (idx u hu))).1 = evalF hE H F w'.I (u.map σ) := by
        intro u
        induction u with
        | var i =>
          intro hu
          have hdeq : d (idx (.var i) hu) = ⟨kpt hE H i, ⟨.var i, rfl⟩⟩ :=
            Subtype.ext (hidx (.var i) hu)
          rw [hdeq]
          exact hσ_eq i
        | app r args ih =>
          intro hu
          have heq_in : (r.1, List.ofFn (fun k => (idx (args k) (hchild_mem hu k)).1), (idx (.app r args) hu).1) ∈ p.2.2 := by
            simp only [p, eqs, List.mem_filterMap, Finset.mem_toList, Finset.mem_attach, true_and]
            exact ⟨⟨.app r args, hu⟩, rfl⟩
          obtain ⟨_, _, _, _, heqg⟩ := hgd.2.2 _ heq_in
          rw [← heqg]
          change opF hE H F w'.I r _ = opF hE H F w'.I r (fun k => evalF hE H F w'.I ((args k).map σ))
          congr 1; funext k
          have hgetk : (List.ofFn (fun j => (idx (args j) (hchild_mem hu j)).1)).getD k.1 0 =
              (idx (args k) (hchild_mem hu k)).1 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.2]
          have hfin : (⟨(List.ofFn (fun j => (idx (args j) (hchild_mem hu j)).1)).getD k.1 0, _⟩ : Fin S.card) =
              idx (args k) (hchild_mem hu k) := Fin.ext hgetk
          change (g (d ⟨_, _⟩)).1 = _
          rw [hfin]
          exact ih k (hchild_mem hu k)
      have ht_in : t ∈ T := hself t
      have hdeq : d (idx t ht_in) = ⟨evalF hE H F w.I t, ⟨t, rfl⟩⟩ := Subtype.ext (hidx t ht_in)
      rw [← hdeq]
      exact hagree t ht_in
    funext ⟨x, t, ht⟩
    apply Subtype.ext
    have hx : (⟨x, ⟨t, ht⟩⟩ : TermHull hE H F w.I) = ⟨evalF hE H F w.I t, ⟨t, rfl⟩⟩ := Subtype.ext ht.symm
    rw [hx, hdag t]
    change evalF hE H F w'.I (t.map σ) = kmap hE H hσ (evalF hE H F w.I t)
    rw [kmap_evalF]

/-- **Question 2 (Exact characterization of `Least` for closed patterns)**:
`(closedFnLevel hE H F).Least w ↔ MainBench.Good w.I`. -/
theorem closedFnLevel_least_iff_good {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar) (w : Ix.{u}) :
    (closedFnLevel hE H F).Least w ↔ MainBench.Good w.I := by
  constructor
  · intro hL j hj
    -- Use the (j+1)-point closed pattern `(j+1, replicate (j+1) (some true), [])`
    let p : FnPat := (j + 1, List.replicate (j + 1) (some true), [])
    have hcl : IsClosed ar p := by
      unfold IsClosed resolvePat
      have hwf : wfPat ar p = true := rfl
      have hinit : initAssign p = (List.range (j + 1)).map (fun k => some (Sum.inl (ptRank p.2.1 k))) := by
        unfold initAssign
        apply List.map_congr_left
        intro k hk
        rw [List.mem_range] at hk
        have htag : p.2.1.getD k none = some true := by
          simp [p, List.getD_eq_getElem?_getD, List.getElem?_replicate, hk]
        simp [htag]
      have hiter : ∀ m, (stepAssign [] )^[m] (initAssign p) = initAssign p := by
        intro m
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [Function.iterate_succ_apply', ih, hinit]
          unfold stepAssign
          apply List.ext_getElem (by simp)
          intro k hk1 hk2
          simp only [List.length_map, List.length_range] at hk2
          simp [List.getD_eq_getElem?_getD, hk2]
      simp [hwf, hiter, hinit]
    obtain ⟨σ, hσ⟩ := hj
    let d0 : Fin (j + 1) → TermHull hE H F w.I := fun k => ⟨kpt hE H (σ k), ⟨.var (σ k), rfl⟩⟩
    have hd0 : (closedFnLevel hE H F).Copy p w d0 := by
      refine ⟨hcl, (kpt_mono hE H).comp hσ, fun k => ?_, fun _ h => by simp [p] at h⟩
      have htag : p.2.1.getD k.1 none = some true := by
        simp [p, List.getD_eq_getElem?_getD, List.getElem?_replicate, k.2]
      rw [htag]
      exact ⟨σ k, rfl⟩
    obtain ⟨cstar, hcstar, hmin⟩ := hL p ⟨d0, hd0⟩
    have hpt_c : ∀ k : Fin (j + 1), ∃ i : w.I, (cstar k).1 = kpt hE H i := by
      intro k
      have hk := hcstar.2.2.1 k
      have htag : p.2.1.getD k.1 none = some true := by
        simp [p, List.getD_eq_getElem?_getD, List.getElem?_replicate, k.2]
      rw [htag] at hk
      exact hk
    choose f hf using hpt_c
    have hf_mono : StrictMono f := by
      intro a b hab
      have := hcstar.2.1 hab
      change (cstar a).1 < (cstar b).1 at this
      rw [hf a, hf b] at this
      exact (kpt_mono hE H).lt_iff_lt.mp this
    refine ⟨f (Fin.last j), ⟨f, hf_mono, rfl⟩, ?_⟩
    intro g hg
    let dg : Fin (j + 1) → TermHull hE H F w.I := fun k => ⟨kpt hE H (g k), ⟨.var (g k), rfl⟩⟩
    have hdg : (closedFnLevel hE H F).Copy p w dg := by
      refine ⟨hcl, (kpt_mono hE H).comp hg, fun k => ?_, fun _ h => by simp [p] at h⟩
      have htag : p.2.1.getD k.1 none = some true := by
        simp [p, List.getD_eq_getElem?_getD, List.getElem?_replicate, k.2]
      rw [htag]
      exact ⟨g k, rfl⟩
    have hle := hmin dg hdg (Fin.last j)
    change (cstar (Fin.last j)).1 ≤ kpt hE H (g (Fin.last j)) at hle
    rw [hf (Fin.last j)] at hle
    exact (kpt_mono hE H).le_iff_le.mp hle
  · intro hG p ⟨d0, hcl, hd0⟩
    obtain ⟨cstar, hcstar, hmin⟩ := closedPat_leastCopy hE H F hG hcl hd0
    let cstarH : Fin p.1 → TermHull hE H F w.I :=
      fun k => ⟨cstar k, closedPat_copy_in_hull hE H F hcl hcstar k⟩
    exact ⟨cstarH, ⟨hcl, hcstar⟩, fun d ⟨_, hd⟩ k => hmin (Subtype.val ∘ d) hd k⟩

end ClosedLevel

end LogicUnity.CrossRepo.GeminiMeasFinFnCalculus
