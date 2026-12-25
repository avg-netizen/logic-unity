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

namespace LogicUnity.CrossRepo.GeminiMeasFinFnCalculusComplete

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

/-- `Sum.inl` is computable. -/
theorem computable_sum_inl {β γ : Type} [Primcodable β] [Primcodable γ] :
    Computable (Sum.inl : β → β ⊕ γ) :=
  (Primrec.encode_iff.mp (Primrec.nat_bit0.comp Primrec.encode)).to_comp

/-- `Sum.inr` is computable. -/
theorem computable_sum_inr {β γ : Type} [Primcodable β] [Primcodable γ] :
    Computable (Sum.inr : γ → β ⊕ γ) :=
  (Primrec.encode_iff.mp (Primrec.nat_bit1.comp Primrec.encode)).to_comp

/-- Case analysis on `Sum` into an `Inhabited` `Primcodable` type is computable. -/
theorem computable_sum_casesOn {α β γ δ : Type} [Primcodable α] [Primcodable β] [Primcodable γ] [Primcodable δ]
    [Inhabited δ] {f : α → β ⊕ γ} {g : α → β → δ} {h : α → γ → δ}
    (hf : Computable f) (hg : Computable₂ g) (hh : Computable₂ h) :
    Computable (fun a => Sum.casesOn (f a) (g a) (h a)) := by
  have henc : Computable (fun a => Encodable.encode (f a)) := Computable.encode.comp hf
  have hdiv : Computable (fun a => (Encodable.encode (f a)).div2) := Primrec.nat_div2.to_comp.comp henc
  have hbodd : Computable (fun a => (Encodable.encode (f a)).bodd) := Primrec.nat_bodd.to_comp.comp henc
  have hL : Computable (fun a => match Encodable.decode (α := β) (Encodable.encode (f a)).div2 with | none => (default : δ) | some b => g a b) :=
    (Computable.option_casesOn (Computable.decode.comp hdiv) (.const (default : δ)) hg).of_eq fun a => by
      cases Encodable.decode (α := β) (Encodable.encode (f a)).div2 <;> rfl
  have hR : Computable (fun a => match Encodable.decode (α := γ) (Encodable.encode (f a)).div2 with | none => (default : δ) | some c => h a c) :=
    (Computable.option_casesOn (Computable.decode.comp hdiv) (.const (default : δ)) hh).of_eq fun a => by
      cases Encodable.decode (α := γ) (Encodable.encode (f a)).div2 <;> rfl
  exact (Computable.cond hbodd hR hL).of_eq fun a => by
    cases hf_a : f a with
    | inl b =>
      have h1 : (Encodable.encode (Sum.inl b : β ⊕ γ)).bodd = false := by
        change (Nat.bit false (Encodable.encode b)).bodd = false; exact Nat.bodd_bit false _
      have h2 : (Encodable.encode (Sum.inl b : β ⊕ γ)).div2 = Encodable.encode b := by
        change (Nat.bit false (Encodable.encode b)).div2 = Encodable.encode b; exact Nat.div2_bit false _
      simp [h1, h2]
    | inr c =>
      have h1 : (Encodable.encode (Sum.inr c : β ⊕ γ)).bodd = true := by
        change (Nat.bit true (Encodable.encode c)).bodd = true; exact Nat.bodd_bit true _
      have h2 : (Encodable.encode (Sum.inr c : β ⊕ γ)).div2 = Encodable.encode c := by
        change (Nat.bit true (Encodable.encode c)).div2 = Encodable.encode c; exact Nat.div2_bit true _
      simp [h1, h2]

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
  simp only [List.filter_cons, List.filter_nil, List.getD_eq_getElem?_getD, beq_iff_eq]
  split_ifs <;> simp

theorem ptRank_mono (tags : List (Option Bool)) {i j : ℕ} (hij : i ≤ j) :
    ptRank tags i ≤ ptRank tags j := by
  induction hij with
  | refl => exact le_rfl
  | step _ ih => rw [ptRank_succ]; omega

theorem ptRank_strictMono {tags : List (Option Bool)} {i j : ℕ} (hij : i < j)
    (hi : tags.getD i none = some true) : ptRank tags i < ptRank tags j := by
  have h1 : ptRank tags i + 1 = ptRank tags (i + 1) := by rw [ptRank_succ, if_pos hi]
  have h2 := ptRank_mono tags (show i + 1 ≤ j by omega)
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
  rw [List.getD_eq_getElem?_getD] at h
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
  dsimp only [resolvePat] at hres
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
        rw [List.getD_eq_getElem?_getD]
        exact of_decide_eq_true (by simpa using htag)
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
    set prev := (stepAssign p.2.2)^[t] (initAssign p) with hprev_def
    unfold stepAssign at hget
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by rw [hprev_len]; exact hk)] at hget
    simp only [Option.map_some, Option.getD_some] at hget
    cases hprev : prev.getD k none with
    | some nd0 =>
      rw [hprev] at hget
      have hnd_eq : nd0 = nd := Option.some.inj hget
      subst hnd_eq
      obtain ⟨tm, hlt, hdec, hev⟩ := ih (Nat.le_of_succ_le ht) k hk nd0 (by simpa [hprev_def] using hprev)
      exact ⟨tm, hlt, dagToFTerm_mono ar nodes (Nat.le_succ _) hdec, hev⟩
    | none =>
      rw [hprev] at hget
      cases hfind : p.2.2.find? (fun e => (e.2.2 == k) && e.2.1.all (fun a => (prev.getD a none).isSome)) with
      | none =>
        rw [hfind] at hget; cases hget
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
          cases hga : prev.getD (e.2.1.getD j.1 0) none with
          | none => rw [hga] at his; simp at his
          | some nd_a =>
            exact ih (Nat.le_of_succ_le ht) (e.2.1.getD j.1 0) ha_lt nd_a (by simpa [hprev_def] using hga)
        choose tm_c hlt_c hdec_c hev_c using hchild
        refine ⟨.app ⟨e.1, hr⟩ tm_c, hlt_c, ?_, ?_⟩
        · rw [dagToFTerm]
          simp only [hnk, hr, ↓reduceDIte]
          rw [dif_pos hlen_get]
          have hseq : seqFin (fun j : Fin (ar.get ⟨e.1, hr⟩) => dagToFTerm ar nodes (t + 1) (e.2.1.getD j.1 0)) = some tm_c :=
            seqFin_eq_some_iff.mpr hdec_c
          exact congrArg (Option.map (FTerm.app ⟨e.1, hr⟩)) hseq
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
      · have := hσ_rank a; rw [heq, hσ_rank b] at this; exact absurd this (ne_of_gt hab)
      · have := ptRank_strictMono h (hσ_tag b)
        rw [hσ_rank b, hσ_rank a] at this; omega
    have hdk := hd.1 hlt_k
    rw [hσ_eq a, hσ_eq b] at hdk
    exact (kpt_mono hE H).lt_iff_lt.mp hdk
  refine ⟨σ, hσ_mono, fun k => hev k hd σ ?_⟩
  intro j hj
  let v : Fin (ptRank p.2.1 p.1) := ⟨ptRank p.2.1 j.1, ptRank_strictMono j.2 hj⟩
  have hjk : hσ_k v = j := Fin.ext (ptRank_inj (hσ_tag v) hj (hσ_rank v))
  exact (congrArg d hjk.symm).trans (hσ_eq v)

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
  have hι_mono : StrictMono ι := fun a b hab => (MainBench.Nth.lt_iff (hι a) (hι b)).mp hab
  have hι_le : ∀ (σ : Fin r → I), StrictMono σ → ∀ v : Fin r, ι v ≤ σ v := by
    intro σ hσ v
    obtain ⟨k, hk⟩ := v
    induction k with
    | zero => exact MainBench.Nth.zero_le (hι ⟨0, hk⟩)
    | succ k ih =>
      have h1 : ι ⟨k, by omega⟩ ≤ σ ⟨k, by omega⟩ := ih (by omega)
      have h2 : σ ⟨k, by omega⟩ < σ ⟨k + 1, hk⟩ := hσ (by simp [Fin.lt_def])
      exact MainBench.Nth.le_next (hι ⟨k, by omega⟩) (hι ⟨k + 1, hk⟩) (lt_of_le_of_lt h1 h2)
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

open Classical in
/-- Collect all subterms of an `FTerm` into a `Finset`. -/
noncomputable def FTerm.subterms {ar : List ℕ} {α : Type*} :
    FTerm ar α → Finset (FTerm ar α)
  | .var a => {.var a}
  | .app op args =>
    insert (.app op args) (Finset.univ.biUnion fun k => FTerm.subterms (args k))

theorem FTerm.mem_subterms_self {ar : List ℕ} {α : Type*} (t : FTerm ar α) :
    t ∈ t.subterms := by
  cases t <;> simp [FTerm.subterms]

theorem FTerm.subterms_child {ar : List ℕ} {α : Type*} {t : FTerm ar α}
    {op : Fin ar.length} {args : Fin (ar.get op) → FTerm ar α}
    (h : .app op args ∈ t.subterms) (k : Fin (ar.get op)) :
    args k ∈ t.subterms := by
  induction t with
  | var a => simp [FTerm.subterms] at h
  | app op' args' ih =>
    simp only [FTerm.subterms, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_univ, true_and] at h ⊢
    rcases h with heq | ⟨j, hj⟩
    · cases heq
      exact Or.inr ⟨k, FTerm.mem_subterms_self (args k)⟩
    · exact Or.inr ⟨j, ih j hj⟩

/-- Height of an `FTerm`. -/
def FTerm.height {ar : List ℕ} {α : Type*} : FTerm ar α → ℕ
  | .var _ => 0
  | .app _ args => 1 + Finset.univ.sup (fun k => FTerm.height (args k))

/-- **Question 2 (Full recovery on `TermHull`)**: for every `F` and all worlds `w, w' : Ix`,
a map `TermHull I → TermHull J` carries closed-pattern copies iff it is `tmap hE H F hσ`. -/
theorem closedFnLevel_recover {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar) : ∀ w w', (closedFnLevel hE H F).Recover w w' := by
  classical
  change ∀ (w w' : Ix.{u}) (g : TermHull hE H F w.I → TermHull hE H F w'.I), _
  intro w w' g
  constructor
  · intro hg
    have hpt1_cl : IsClosed ar (1, [some true], []) := by
      unfold IsClosed resolvePat wfPat
      simp only [List.all_nil, Bool.true_and]
      rfl
    have hpt2_cl : IsClosed ar (2, [some true, some true], []) := by
      unfold IsClosed resolvePat wfPat
      simp only [List.all_nil, Bool.true_and]
      rfl
    have hpt : ∀ i : w.I, ∃ j : w'.I, (g ⟨kpt hE H i, ⟨.var i, rfl⟩⟩).1 = kpt hE H j := by
      intro i
      let d : Fin 1 → TermHull hE H F w.I := ![⟨kpt hE H i, ⟨.var i, rfl⟩⟩]
      have hd : (closedFnLevel hE H F).Copy (1, [some true], []) w d := by
        refine ⟨hpt1_cl, fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _),
          fun k => by fin_cases k; exact ⟨i, rfl⟩, fun _ h => by simp at h⟩
      exact (hg (1, [some true], []) d hd).2.2.1 0
    choose σ hσ_eq using hpt
    have hσ_mono : StrictMono σ := by
      intro a b hab
      let d : Fin 2 → TermHull hE H F w.I := ![⟨kpt hE H a, ⟨.var a, rfl⟩⟩, ⟨kpt hE H b, ⟨.var b, rfl⟩⟩]
      have hd : (closedFnLevel hE H F).Copy (2, [some true, some true], []) w d := by
        refine ⟨hpt2_cl, ?_, fun k => by fin_cases k <;> [exact ⟨a, rfl⟩; exact ⟨b, rfl⟩], fun _ h => by simp at h⟩
        intro x y hxy
        fin_cases x <;> fin_cases y <;> simp_all [d, kpt_mono hE H hab]
      have hlt := (hg (2, [some true, some true], []) d hd).2.1 (show (0 : Fin 2) < 1 by decide)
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
      intro t
      let T : Finset (FTerm ar w.I) := t.subterms
      let S : Finset (KI hE H w.I) := T.image (evalF hE H F w.I)
      let e := S.orderEmbOfFin rfl
      have hsurj : ∀ z ∈ S, ∃ idx : Fin S.card, e idx = z := fun z hz => by
        have hz' : z ∈ (S : Set _) := hz
        rw [← Finset.range_orderEmbOfFin S rfl] at hz'; exact hz'
      choose idx hidx using fun (u : FTerm ar w.I) (hu : u ∈ T) =>
        hsurj (evalF hE H F w.I u) (Finset.mem_image_of_mem _ hu)
      let tags : List (Option Bool) :=
        List.ofFn (fun k : Fin S.card => if ∃ i : w.I, e k = kpt hE H i then some true else none)
      let eqs : List (ℕ × List ℕ × ℕ) :=
        T.attach.toList.filterMap (fun ⟨u, hu⟩ =>
          match u with
          | .var _ => none
          | .app r args =>
            some (r.1, List.ofFn (fun k => (idx (args k) (FTerm.subterms_child hu k)).1), (idx (.app r args) hu).1))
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
            exact (idx (args k) (FTerm.subterms_child hu k)).2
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
              have : e ⟨k, hk'⟩ ∈ Set.range e := ⟨⟨k, hk'⟩, rfl⟩
              rw [Finset.range_orderEmbOfFin S rfl] at this; exact this
            obtain ⟨u, hu, heu⟩ := Finset.mem_image.mp hek_mem
            have hidx_eq : idx u hu = ⟨k, hk'⟩ := e.injective (by rw [hidx u hu, heu])
            refine ⟨⟨u, hu⟩, ?_⟩
            rw [hidx_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, hok]
            simpa using ho_f
          let U_un := T.attach.filter (fun u => (a.getD (idx u.1 u.2).1 none).isSome = false)
          have hU_ne : U_un.Nonempty := by
            obtain ⟨u, hu⟩ := hex_u
            exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hu⟩⟩
          obtain ⟨⟨u0, hu0⟩, hu0_mem, hu0_min⟩ := Finset.exists_min_image U_un (fun u => FTerm.height u.1) hU_ne
          have hu0_none : a.getD (idx u0 hu0).1 none = none := by
            have hf := (Finset.mem_filter.mp hu0_mem).2
            cases h : a.getD (idx u0 hu0).1 none with
            | none => rfl
            | some _ => rw [h] at hf; simp at hf
          cases u0 with
          | var i =>
            have h1 := hpts (idx (.var i) hu0) ⟨i, hidx (.var i) hu0⟩
            rw [hu0_none] at h1; simp at h1
          | app r args =>
            have hch_some : ∀ k : Fin (ar.get r), (a.getD (idx (args k) (FTerm.subterms_child hu0 k)).1 none).isSome = true := by
              intro k
              by_contra hcon
              have hch_f : (a.getD (idx (args k) (FTerm.subterms_child hu0 k)).1 none).isSome = false :=
                Bool.eq_false_iff.mpr hcon
              have hch_in : (⟨args k, FTerm.subterms_child hu0 k⟩ : {u // u ∈ T}) ∈ U_un :=
                Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hch_f⟩
              have hle : FTerm.height (.app r args) ≤ FTerm.height (args k) := hu0_min _ hch_in
              have hlt : FTerm.height (args k) < FTerm.height (.app r args) := by
                simp only [FTerm.height]
                have : FTerm.height (args k) ≤ Finset.univ.sup (fun j => FTerm.height (args j)) :=
                  Finset.le_sup (f := fun j => FTerm.height (args j)) (Finset.mem_univ k)
                omega
              omega
            have heq_in : (r.1, List.ofFn (fun k => (idx (args k) (FTerm.subterms_child hu0 k)).1), (idx (.app r args) hu0).1) ∈ p.2.2 := by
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
                simp only [beq_self_eq_true, Bool.true_and, List.all_eq_true] at hnone
                apply hnone
                intro x hx; rw [List.mem_ofFn] at hx; obtain ⟨k, rfl⟩ := hx; exact hch_some k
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
                · rw [hmeq] at hu0_none hnew_some hm_le ⊢
                  simp only [hu0_none, Option.isSome_none, hnew_some, lt_self_iff_false, ↓reduceIte,
                    Nat.lt_succ_self, Bool.false_eq_true] at hm_le ⊢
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
            have htag_i : p.2.1.getD i.1 none = some true := by
              simp [p, tags, List.getD_eq_getElem?_getD, i.2, hxi]
            unfold initAssign
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range i.2]
            rw [List.getD_eq_getElem?_getD] at htag_i
            simp [htag_i]
          cases h0' : (initAssign p).getD i.1 none with
          | none => rw [h0'] at h0; simp at h0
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
              have hjp : j < p.1 := by
                rwa [iter_stepAssign_length] at hj
              obtain ⟨nd, hnd⟩ := getD_eq_some_of_all_isSome (List.all_eq_true.mpr ha)
                (by rw [iter_stepAssign_length]; exact hjp)
              have hnext : ((stepAssign p.2.2)^[k + 1] (initAssign p)).getD j none = some nd := by
                rw [Function.iterate_succ_apply']
                exact stepAssign_getD_of_some (eqs := p.2.2) (by rw [iter_stepAssign_length]; exact hjp) hnd
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj] at hnext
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
            rw [iter_stepAssign_length]; change _ = S.card; omega
          rw [List.countP_eq_length] at heq_len
          exact List.all_eq_true.mpr heq_len
      have hcl_p : IsClosed ar p := by
        unfold IsClosed resolvePat
        simp [hwf, hall_assigned]
      have he_hull : ∀ k : Fin S.card, ∃ u : FTerm ar w.I, evalF hE H F w.I u = e k := by
        intro k
        have hmem : e k ∈ S := by
          have : e k ∈ Set.range e := ⟨k, rfl⟩
          rw [Finset.range_orderEmbOfFin S rfl] at this; exact this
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
                exact (idx (args k) (FTerm.subterms_child hu k)).2,
              (idx (.app r args) hu).2, ?_⟩
            change opF hE H F w.I r (fun k => e ⟨(List.ofFn (fun j => (idx (args j) (FTerm.subterms_child hu j)).1)).getD k.1 0, _⟩) =
              e (idx (.app r args) hu)
            rw [hidx (.app r args) hu]
            change opF hE H F w.I r _ = opF hE H F w.I r (fun k => evalF hE H F w.I (args k))
            congr 1; funext k
            simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.2, ↓reduceDIte, Option.getD_some, Fin.eta]
            exact hidx (args k) (FTerm.subterms_child hu k)
      have hgd := (hg p d hd).2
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
          have heq_in : (r.1, List.ofFn (fun k => (idx (args k) (FTerm.subterms_child hu k)).1), (idx (.app r args) hu).1) ∈ p.2.2 := by
            simp only [p, eqs, List.mem_filterMap, Finset.mem_toList, Finset.mem_attach, true_and]
            exact ⟨⟨.app r args, hu⟩, rfl⟩
          obtain ⟨_, _, _, _, heqg⟩ := hgd.2.2 _ heq_in
          have heqg' : (g (d (idx (.app r args) hu))).1 =
              opF hE H F w'.I r (fun k => (g (d ⟨(List.ofFn (fun j => (idx (args j) (FTerm.subterms_child hu j)).1)).getD k.1 0, _⟩)).1) :=
            heqg.symm
          rw [heqg']
          change opF hE H F w'.I r _ = opF hE H F w'.I r (fun k => evalF hE H F w'.I ((args k).map σ))
          congr 1; funext k
          have hgetk : (List.ofFn (fun j => (idx (args j) (FTerm.subterms_child hu j)).1)).getD k.1 0 =
              (idx (args k) (FTerm.subterms_child hu k)).1 := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_ofFn, k.2]
          have hfin : (⟨(List.ofFn (fun j => (idx (args j) (FTerm.subterms_child hu j)).1)).getD k.1 0, _⟩ : Fin S.card) =
              idx (args k) (FTerm.subterms_child hu k) := Fin.ext hgetk
          change (g (d ⟨_, _⟩)).1 = _
          rw [hfin]
          exact ih k (FTerm.subterms_child hu k)
      have ht_in : t ∈ T := FTerm.mem_subterms_self t
      have hdeq : d (idx t ht_in) = ⟨evalF hE H F w.I t, ⟨t, rfl⟩⟩ := Subtype.ext (hidx t ht_in)
      rw [← hdeq]
      exact hagree t ht_in
    funext ⟨x, t, ht⟩
    apply Subtype.ext
    have hx : (⟨x, ⟨t, ht⟩⟩ : TermHull hE H F w.I) = ⟨evalF hE H F w.I t, ⟨t, rfl⟩⟩ := Subtype.ext ht.symm
    rw [hx, hdag t]
    change evalF hE H F w'.I (t.map σ) = kmap hE H hσ_mono (evalF hE H F w.I t)
    rw [kmap_evalF]
  · rintro ⟨σ, hσ, rfl⟩ p d ⟨hcl, hd⟩
    exact ⟨hcl, kmap_fnCopy hE H F hσ hd⟩

/-- **Question 2 (Exact characterization of `Least` for closed patterns)**:
`(closedFnLevel hE H F).Least w ↔ MainBench.Good w.I`. -/
theorem closedFnLevel_least_iff_good {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar) (w : Ix.{u}) :
    (closedFnLevel hE H F).Least w ↔ MainBench.Good w.I := by
  classical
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
        have htag : p.2.1[k]?.getD none = some true := by
          simp [p, hk]
        simp [List.getD_eq_getElem?_getD, htag]
      have hiter : ∀ m, (stepAssign p.2.2)^[m] (initAssign p) = initAssign p := by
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
      rw [hiter p.1, hwf, hinit]
      simp
    obtain ⟨σ, hσ⟩ := hj
    let d0 : Fin (j + 1) → TermHull hE H F w.I := fun k => ⟨kpt hE H (σ k), ⟨.var (σ k), rfl⟩⟩
    have hd0 : (closedFnLevel hE H F).Copy p w d0 := by
      refine ⟨hcl, (kpt_mono hE H).comp hσ, fun k => ?_, fun _ h => by simp [p] at h⟩
      have htag : p.2.1.getD k.1 none = some true := by
        simp [p, List.getD_eq_getElem?_getD, k.2]
      rw [htag]
      exact ⟨σ k, rfl⟩
    obtain ⟨cstar, hcstar, hmin⟩ := hL p ⟨d0, hd0⟩
    have hpt_c : ∀ k : Fin (j + 1), ∃ i : w.I, (cstar k).1 = kpt hE H i := by
      intro k
      have hk := hcstar.2.2.1 k
      have htag : p.2.1.getD k.1 none = some true := by
        simp [p, List.getD_eq_getElem?_getD, k.2]
      rw [htag] at hk
      exact hk
    choose f hf using hpt_c
    have hf_mono : StrictMono f := by
      intro a b hab
      have := hcstar.2.1 hab
      change (cstar a).1 < (cstar b).1 at this
      rw [hf a, hf b] at this
      exact (kpt_mono hE H).lt_iff_lt.mp this
    have hf_min : ∀ g : Fin (j + 1) → w.I, StrictMono g → f (Fin.last j) ≤ g (Fin.last j) := by
      intro g hg
      let dg : Fin (j + 1) → TermHull hE H F w.I := fun k => ⟨kpt hE H (g k), ⟨.var (g k), rfl⟩⟩
      have hdg : (closedFnLevel hE H F).Copy p w dg := by
        refine ⟨hcl, (kpt_mono hE H).comp hg, fun k => ?_, fun _ h => by simp [p] at h⟩
        have htag : p.2.1.getD k.1 none = some true := by
          simp [p, List.getD_eq_getElem?_getD, k.2]
        rw [htag]
        exact ⟨g k, rfl⟩
      have hle := hmin dg hdg (Fin.last j)
      change (cstar (Fin.last j)).1 ≤ kpt hE H (g (Fin.last j)) at hle
      rw [hf (Fin.last j)] at hle
      exact (kpt_mono hE H).le_iff_le.mp hle
    let S : Finset w.I := Finset.univ.image (fun k : Fin j => f k.castSucc)
    have hScard : S.card = j := by
      rw [Finset.card_image_of_injective _ (fun a b h => Fin.castSucc_injective j (hf_mono.injective h)),
        Finset.card_univ, Fintype.card_fin]
    have hIio : Iio (f (Fin.last j)) = (S : Set w.I) := by
      ext x
      simp only [mem_Iio, Finset.mem_coe, S, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_contra hnot
        let T : Finset w.I := insert x S
        have hxS : x ∉ S := by simpa [S] using hnot
        have hTcard : T.card = j + 1 := by rw [Finset.card_insert_of_notMem hxS, hScard]
        let g : Fin (j + 1) ↪o w.I := T.orderEmbOfFin hTcard
        have hg_lt : g (Fin.last j) < f (Fin.last j) := by
          have hmem : g (Fin.last j) ∈ T := T.orderEmbOfFin_mem hTcard (Fin.last j)
          rw [Finset.mem_insert] at hmem
          rcases hmem with h1 | h2
          · exact h1 ▸ hx
          · simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at h2
            obtain ⟨k, hk⟩ := h2
            rw [← hk]
            exact hf_mono (Fin.castSucc_lt_last k)
        exact not_lt_of_ge (hf_min g g.strictMono) hg_lt
      · rintro ⟨k, rfl⟩
        exact hf_mono (Fin.castSucc_lt_last k)
    refine ⟨f (Fin.last j), ?_, ?_⟩
    · rw [hIio]; exact S.finite_toSet
    · rw [hIio, Set.ncard_coe_finset, hScard]
  · intro hG p ⟨d0, hcl, hd0⟩
    obtain ⟨cstar, hcstar, hmin⟩ := closedPat_leastCopy hE H F hG hcl hd0
    let cstarH : Fin p.1 → TermHull hE H F w.I :=
      fun k => ⟨cstar k, closedPat_copy_in_hull hE H F hcl hcstar k⟩
    exact ⟨cstarH, ⟨hcl, hcstar⟩, fun d ⟨_, hd⟩ k => hmin (Subtype.val ∘ d) hd k⟩

end ClosedLevel

/-! ### Section 5b.2: Exact criterion for `Passes` on `Good` worlds and term realization -/

section PassesCriterion

/-- A `Good` linear order as a world for the closed-pattern calculus. -/
structure GoodIx.{w} extends Ix.{w} where
  good : MainBench.Good I

/-- The closed-pattern level restricted to `Good` linear orders. -/
noncomputable def closedFnLevelGood {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar) : Level.{u + 1, u + 1} where
  Pat := FnPat
  size p := p.1
  size_comp := Computable.fst
  World := GoodIx.{u}
  Pt w := TermHull hE H F w.I
  Copy p w d := IsClosed ar p ∧ FnCopy hE H F p w.I (Subtype.val ∘ d)
  Emb w w' g := ∃ (σ : w.I → w'.I) (h : StrictMono σ), g = tmap hE H F h

/-- The term-comparison predicate on DAG-encoded terms. -/
def DAGTermLE {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar) (q : DAGTerm × DAGTerm) : Prop :=
  ∃ t1 t2 : FTerm ar ℕ,
    dagToFTerm ar q.1.2 (q.1.2.length + 1) q.1.1 = some t1 ∧
    dagToFTerm ar q.2.2 (q.2.2.length + 1) q.2.1 = some t2 ∧
    TermLE hE H F t1 t2

/-- Appending nodes to a DAG preserves decoding of all already-valid nodes. -/
theorem dagToFTerm_append (ar : List ℕ) (nodes extra : List DAGNode) :
    ∀ {fuel idx : ℕ} {t : FTerm ar ℕ},
      dagToFTerm ar nodes fuel idx = some t →
      dagToFTerm ar (nodes ++ extra) fuel idx = some t
  | 0, _, _, h => by simp [dagToFTerm] at h
  | fuel + 1, idx, t, h => by
    unfold dagToFTerm at h ⊢
    cases hnode : nodes[idx]? with
    | none => simp [hnode] at h
    | some nd =>
      have hlt : idx < nodes.length := by
        by_contra hge
        rw [List.getElem?_eq_none (not_lt.mp hge)] at hnode
        cases hnode
      have happ : (nodes ++ extra)[idx]? = some nd := by
        rw [List.getElem?_append_left hlt, hnode]
      rw [hnode] at h
      rw [happ]
      cases nd with
      | inl v => exact h
      | inr ra =>
        rcases ra with ⟨r, args⟩
        dsimp only at h ⊢
        split_ifs at h ⊢ with hr hl
        simp only [Option.map_eq_some_iff] at h ⊢
        obtain ⟨g, hg, rfl⟩ := h
        refine ⟨g, (seqFin_eq_some_iff).mpr fun k => ?_, rfl⟩
        exact dagToFTerm_append ar nodes extra ((seqFin_eq_some_iff).mp hg k)

/-- For any fixed linear order `I`, `Has I : ℕ → Prop` is computably decidable (either always true or bounded). -/
theorem has_computable_dec (I : Type u) [LinearOrder I] :
    ∃ f : ℕ → Bool, Computable f ∧ ∀ r, f r = true ↔ MainBench.Has I r := by
  classical
  by_cases hall : ∀ r : ℕ, MainBench.Has I r
  · exact ⟨fun _ => true, .const true, fun r => by simp [hall r]⟩
  · push Not at hall
    let m : ℕ := Nat.find hall
    have hm_not : ¬ MainBench.Has I m := Nat.find_spec hall
    have hm_lt : ∀ r < m, MainBench.Has I r := fun r hr => not_not.mp (Nat.find_min hall hr)
    refine ⟨fun r => decide (r < m), computable_nat_lt Computable.id (.const m), fun r => ?_⟩
    simp only [decide_eq_true_eq]
    constructor
    · exact hm_lt r
    · intro hr
      by_contra hge
      exact hm_not (hr.mono (not_lt.mp hge))

/-- Helper: `TermLE` agrees with `evalF` comparison at any strictly increasing `σ : Fin M → I`
covering all variables of both terms. -/
theorem evalF_le_iff_termLE_varsLt {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar) {I : Type u} [LinearOrder I]
    {M : ℕ} {σ : Fin M → I} (hσ : StrictMono σ)
    {t1 t2 : FTerm ar ℕ} (h1 : t1.varsLt M) (h2 : t2.varsLt M) :
    evalF hE H F I ((t1.toFin h1).map σ) ≤ evalF hE H F I ((t2.toFin h2).map σ) ↔
      TermLE hE H F t1 t2 := by
  rw [evalF_le_iff_termLE hE H F hσ, FTerm.toFin_map_val, FTerm.toFin_map_val]

theorem FTerm.varsLt_mono {ar : List ℕ} {r1 r2 : ℕ} (h : r1 ≤ r2) :
    ∀ {t : FTerm ar ℕ}, t.varsLt r1 → t.varsLt r2
  | .var _, hv => lt_of_lt_of_le hv h
  | .app _ args, hv => fun k => FTerm.varsLt_mono h (hv k)

theorem FTerm.toFin_map_castLE {ar : List ℕ} {r1 r2 : ℕ} (h : r1 ≤ r2) {I : Type*} (σ : Fin r2 → I) :
    ∀ (t : FTerm ar ℕ) (ht : t.varsLt r1),
      (t.toFin (FTerm.varsLt_mono h ht)).map σ = (t.toFin ht).map (fun k => σ (Fin.castLE h k))
  | .var _, _ => rfl
  | .app _ args, ht => by
    simp only [FTerm.toFin, FTerm.map]
    congr 1; funext k
    exact FTerm.toFin_map_castLE h σ (args k) (ht k)

/-- **Direction (←) of Question 3**: if `DAGTermLE` is computable, then `closedFnLevelGood` passes. -/
theorem closedFnLevelGood_passes_of_dagTermLE {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar) (hdec : ComputablePred (DAGTermLE hE H F)) :
    (closedFnLevelGood hE H F).Passes := by
  classical
  obtain ⟨decLE, hdecLE_comp, hdecLE_iff⟩ := ComputablePred.computable_iff.mp hdec
  have hdecLE_spec : ∀ q, decLE q = true ↔ DAGTermLE hE H F q := fun q =>
    (eq_iff_iff.mp (congrFun hdecLE_iff q)).symm
  -- 1. `Occ w` for every `w : GoodIx`
  have hOcc : ∀ w : GoodIx.{u}, (closedFnLevelGood hE H F).Occ w := by
    intro w
    obtain ⟨hasW, hhasW_comp, hhasW_spec⟩ := has_computable_dec w.I
    let checkOcc : FnPat → Bool := fun p =>
      match resolvePat ar p with
      | none => false
      | some (r, nodes) =>
        hasW r &&
        (List.range (p.1 - 1)).all (fun k => decLE ((k, nodes), (k + 1, nodes)) && !(decLE ((k + 1, nodes), (k, nodes)))) &&
        (List.range p.1).all (fun k =>
          match p.2.1.getD k none with
          | some false => (List.range r).all (fun v => !(decLE ((k, nodes), (0, [Sum.inl v])) && decLE ((0, [Sum.inl v]), (k, nodes))))
          | _ => true) &&
        p.2.2.all (fun e =>
          let nodes' := nodes ++ [Sum.inr (e.1, e.2.1)]
          decLE ((nodes.length, nodes'), (e.2.2, nodes')) && decLE ((e.2.2, nodes'), (nodes.length, nodes')))
    have hcheck_comp : Computable checkOcc := by
      have hbody : Computable (fun q : FnPat × (ℕ × List DAGNode) =>
          hasW q.2.1 &&
          (List.range (q.1.1 - 1)).all (fun k => decLE ((k, q.2.2), (k + 1, q.2.2)) && !(decLE ((k + 1, q.2.2), (k, q.2.2)))) &&
          (List.range q.1.1).all (fun k =>
            match q.1.2.1.getD k none with
            | some false => (List.range q.2.1).all (fun v => !(decLE ((k, q.2.2), (0, [Sum.inl v])) && decLE ((0, [Sum.inl v]), (k, q.2.2))))
            | _ => true) &&
          q.1.2.2.all (fun e =>
            let nodes' := q.2.2 ++ [Sum.inr (e.1, e.2.1)]
            decLE ((q.2.2.length, nodes'), (e.2.2, nodes')) && decLE ((e.2.2, nodes'), (q.2.2.length, nodes')))) := by
        have c1 : Computable (fun q : FnPat × (ℕ × List DAGNode) => hasW q.2.1) :=
          hhasW_comp.comp (Computable.fst.comp Computable.snd)
        have c2 : Computable (fun q : FnPat × (ℕ × List DAGNode) =>
            (List.range (q.1.1 - 1)).all (fun k => decLE ((k, q.2.2), (k + 1, q.2.2)) && !(decLE ((k + 1, q.2.2), (k, q.2.2))))) := by
          have hf2 : Computable (fun q : FnPat × (ℕ × List DAGNode) => List.range (q.1.1 - 1)) :=
            computable_list_range.comp (Primrec.nat_sub.to_comp.comp (Computable.fst.comp Computable.fst) (.const 1))
          have hp2 : Computable (fun x : (FnPat × (ℕ × List DAGNode)) × ℕ =>
              decLE ((x.2, x.1.2.2), (x.2 + 1, x.1.2.2)) && !(decLE ((x.2 + 1, x.1.2.2), (x.2, x.1.2.2)))) := by
            have nodes_c : Computable (fun x : (FnPat × (ℕ × List DAGNode)) × ℕ => x.1.2.2) :=
              Computable.snd.comp (Computable.snd.comp Computable.fst)
            have k_c : Computable (fun x : (FnPat × (ℕ × List DAGNode)) × ℕ => x.2) := Computable.snd
            have kp1_c : Computable (fun x : (FnPat × (ℕ × List DAGNode)) × ℕ => x.2 + 1) :=
              Primrec.succ.to_comp.comp k_c
            have d1 := hdecLE_comp.comp ((k_c.pair nodes_c).pair (kp1_c.pair nodes_c))
            have d2 := hdecLE_comp.comp ((kp1_c.pair nodes_c).pair (k_c.pair nodes_c))
            exact computable_and_bool d1 (Primrec.not.to_comp.comp d2)
          exact (computable_list_all hf2 hp2).of_eq fun _ => rfl
        have c3 : Computable (fun q : FnPat × (ℕ × List DAGNode) =>
            (List.range q.1.1).all (fun k =>
              match q.1.2.1.getD k none with
              | some false => (List.range q.2.1).all (fun v => !(decLE ((k, q.2.2), (0, [Sum.inl v])) && decLE ((0, [Sum.inl v]), (k, q.2.2))))
              | _ => true)) := by
          have hf3 : Computable (fun q : FnPat × (ℕ × List DAGNode) => List.range q.1.1) :=
            computable_list_range.comp (Computable.fst.comp Computable.fst)
          have hp3 : Computable (fun x : (FnPat × (ℕ × List DAGNode)) × ℕ =>
              match x.1.1.2.1.getD x.2 none with
              | some false => (List.range x.1.2.1).all (fun v => !(decLE ((x.2, x.1.2.2), (0, [Sum.inl v])) && decLE ((0, [Sum.inl v]), (x.2, x.1.2.2))))
              | _ => true) := by
            have htag : Computable (fun x : (FnPat × (ℕ × List DAGNode)) × ℕ => x.1.1.2.1.getD x.2 none) :=
              computable_list_getD (Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
                Computable.snd (.const none)
            have hfalse : Computable (fun x : (FnPat × (ℕ × List DAGNode)) × ℕ =>
                (List.range x.1.2.1).all (fun v => !(decLE ((x.2, x.1.2.2), (0, [Sum.inl v])) && decLE ((0, [Sum.inl v]), (x.2, x.1.2.2))))) := by
              have hff : Computable (fun x : (FnPat × (ℕ × List DAGNode)) × ℕ => List.range x.1.2.1) :=
                computable_list_range.comp (Computable.fst.comp (Computable.snd.comp Computable.fst))
              have hpf : Computable (fun y : ((FnPat × (ℕ × List DAGNode)) × ℕ) × ℕ =>
                  !(decLE ((y.1.2, y.1.1.2.2), (0, [Sum.inl y.2])) && decLE ((0, [Sum.inl y.2]), (y.1.2, y.1.1.2.2)))) := by
                have k_c : Computable (fun y : ((FnPat × (ℕ × List DAGNode)) × ℕ) × ℕ => y.1.2) :=
                  Computable.snd.comp Computable.fst
                have nodes_c : Computable (fun y : ((FnPat × (ℕ × List DAGNode)) × ℕ) × ℕ => y.1.1.2.2) :=
                  Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
                have v_c : Computable (fun y : ((FnPat × (ℕ × List DAGNode)) × ℕ) × ℕ => y.2) := Computable.snd
                have sing_c : Computable (fun y : ((FnPat × (ℕ × List DAGNode)) × ℕ) × ℕ => ([Sum.inl y.2] : List DAGNode)) :=
                  Primrec.list_cons.to_comp.comp (computable_sum_inl.comp v_c) (.const [])
                have t1_c := k_c.pair nodes_c
                have t2_c := (Computable.const 0).pair sing_c
                have d1 := hdecLE_comp.comp (t1_c.pair t2_c)
                have d2 := hdecLE_comp.comp (t2_c.pair t1_c)
                exact Primrec.not.to_comp.comp (computable_and_bool d1 d2)
              exact (computable_list_all hff hpf).of_eq fun _ => rfl
            have hcond : Computable (fun x : (FnPat × (ℕ × List DAGNode)) × ℕ =>
                if x.1.1.2.1.getD x.2 none == some false then
                  (List.range x.1.2.1).all (fun v => !(decLE ((x.2, x.1.2.2), (0, [Sum.inl v])) && decLE ((0, [Sum.inl v]), (x.2, x.1.2.2))))
                else true) :=
              (Computable.cond (computable_eq htag (.const (some false))) hfalse (.const true)).of_eq fun x => by
                cases h : x.1.1.2.1.getD x.2 none with
                | none => simp
                | some b => cases b <;> simp
            exact hcond.of_eq fun x => by
              cases h : x.1.1.2.1.getD x.2 none with
              | none => simp
              | some b => cases b <;> simp
          exact (computable_list_all hf3 hp3).of_eq fun _ => rfl
        have c4 : Computable (fun q : FnPat × (ℕ × List DAGNode) =>
            q.1.2.2.all (fun e =>
              let nodes' := q.2.2 ++ [Sum.inr (e.1, e.2.1)]
              decLE ((q.2.2.length, nodes'), (e.2.2, nodes')) && decLE ((e.2.2, nodes'), (q.2.2.length, nodes')))) := by
          have hf4 : Computable (fun q : FnPat × (ℕ × List DAGNode) => q.1.2.2) :=
            Computable.snd.comp (Computable.snd.comp Computable.fst)
          have hp4 : Computable (fun x : (FnPat × (ℕ × List DAGNode)) × (ℕ × List ℕ × ℕ) =>
              let nodes' := x.1.2.2 ++ [Sum.inr (x.2.1, x.2.2.1)]
              decLE ((x.1.2.2.length, nodes'), (x.2.2.2, nodes')) && decLE ((x.2.2.2, nodes'), (x.1.2.2.length, nodes'))) := by
            have nodes_c : Computable (fun x : (FnPat × (ℕ × List DAGNode)) × (ℕ × List ℕ × ℕ) => x.1.2.2) :=
              Computable.snd.comp (Computable.snd.comp Computable.fst)
            have e_op : Computable (fun x : (FnPat × (ℕ × List DAGNode)) × (ℕ × List ℕ × ℕ) => x.2.1) :=
              Computable.fst.comp Computable.snd
            have e_args : Computable (fun x : (FnPat × (ℕ × List DAGNode)) × (ℕ × List ℕ × ℕ) => x.2.2.1) :=
              Computable.fst.comp (Computable.snd.comp Computable.snd)
            have e_res : Computable (fun x : (FnPat × (ℕ × List DAGNode)) × (ℕ × List ℕ × ℕ) => x.2.2.2) :=
              Computable.snd.comp (Computable.snd.comp Computable.snd)
            have nd_c : Computable (fun x : (FnPat × (ℕ × List DAGNode)) × (ℕ × List ℕ × ℕ) => (Sum.inr (x.2.1, x.2.2.1) : DAGNode)) :=
              computable_sum_inr.comp (e_op.pair e_args)
            have nodes'_c := Primrec.list_append.to_comp.comp nodes_c (Primrec.list_cons.to_comp.comp nd_c (.const []))
            have len_c := Primrec.list_length.to_comp.comp nodes_c
            have t1_c := len_c.pair nodes'_c
            have t2_c := e_res.pair nodes'_c
            exact computable_and_bool (hdecLE_comp.comp (t1_c.pair t2_c)) (hdecLE_comp.comp (t2_c.pair t1_c))
          exact (computable_list_all hf4 hp4).of_eq fun _ => rfl
        exact computable_and_bool (computable_and_bool (computable_and_bool c1 c2) c3) c4
      exact (Computable.option_casesOn (resolvePat_computable ar) (.const false) hbody.to₂).of_eq fun p => by
        cases resolvePat ar p <;> rfl
    refine computablePred_of hcheck_comp fun p => ?_
    dsimp only [checkOcc]
    cases hres : resolvePat ar p with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨d, hcl, _⟩
      unfold IsClosed at hcl
      rw [hres] at hcl; simp at hcl
    | some rn =>
      rcases rn with ⟨r, nodes⟩
      obtain ⟨tm, hlt, hdec_tm, hcop⟩ := resolvePat_spec hE H F hres
      obtain ⟨hwf, rfl, hlen, _, _⟩ := resolvePat_eq_some_inv hres
      have hcl : IsClosed ar p := by unfold IsClosed; rw [hres]; rfl
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.not_eq_true']
      constructor
      · rintro ⟨⟨⟨hhas_b, hord⟩, htags⟩, heqs⟩
        obtain ⟨σ, hσ⟩ := (hhasW_spec _).mp hhas_b
        let d : Fin p.1 → TermHull hE H F w.I :=
          fun k => ⟨evalF hE H F w.I ((tm k).toFin (hlt k) |>.map σ), ⟨_, rfl⟩⟩
        refine ⟨d, hcl, ?_, ?_, ?_⟩
        · intro a b hab
          suffices ∀ k (hk : k + 1 < p.1),
              evalF hE H F w.I ((tm ⟨k, by omega⟩).toFin (hlt _) |>.map σ) <
              evalF hE H F w.I ((tm ⟨k + 1, hk⟩).toFin (hlt _) |>.map σ) by
            have step : ∀ n (hn : a.1 + n < p.1), n > 0 →
                evalF hE H F w.I ((tm a).toFin (hlt a) |>.map σ) <
                evalF hE H F w.I ((tm ⟨a.1 + n, hn⟩).toFin (hlt _) |>.map σ) := by
              intro n
              induction n with
              | zero => intro _ h0; omega
              | succ n ih =>
                intro hn _
                by_cases h0 : n = 0
                · subst h0; exact this a.1 hn
                · exact lt_trans (ih (by omega) (by omega)) (this (a.1 + n) hn)
            have hdiff : b.1 - a.1 > 0 := by omega
            have := step (b.1 - a.1) (by omega) hdiff
            have hfin : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin p.1) = b := Fin.ext (by omega)
            simpa [hfin] using this
          intro k hk
          have hk' : k < p.1 - 1 := by omega
          obtain ⟨hle_b, hnot_b⟩ := hord k hk'
          have hle := (hdecLE_spec _).mp hle_b
          obtain ⟨t1, t2, ht1, ht2, htle⟩ := hle
          rw [hlen] at ht1 ht2
          have eq1 : t1 = tm ⟨k, by omega⟩ := Option.some.inj (ht1.symm.trans (hdec_tm ⟨k, by omega⟩))
          have eq2 : t2 = tm ⟨k + 1, hk⟩ := Option.some.inj (ht2.symm.trans (hdec_tm ⟨k + 1, hk⟩))
          subst eq1; subst eq2
          have h1 := (evalF_le_iff_termLE_varsLt hE H F hσ (hlt ⟨k, by omega⟩) (hlt ⟨k + 1, hk⟩)).mpr htle
          refine lt_of_le_of_ne h1 fun heq => ?_
          have h2 := (evalF_le_iff_termLE_varsLt hE H F hσ (hlt ⟨k + 1, hk⟩) (hlt ⟨k, by omega⟩)).mp (le_of_eq heq.symm)
          have hd2 : decLE ((k + 1, nodes), (k, nodes)) = true :=
            (hdecLE_spec _).mpr ⟨tm ⟨k + 1, hk⟩, tm ⟨k, by omega⟩, by rw [hlen]; exact hdec_tm ⟨k + 1, hk⟩, by rw [hlen]; exact hdec_tm ⟨k, by omega⟩, h2⟩
          rw [hd2] at hnot_b; cases hnot_b
        · intro k
          cases htag : p.2.1.getD k.1 none with
          | none => trivial
          | some b =>
            cases b with
            | true =>
              -- For `some true`, `resolvePat_spec` gives `tm k = .var (ptRank p.2.1 k.1)`
              have hvar : tm k = .var (ptRank p.2.1 k.1) := by
                -- `initAssign` put `some (Sum.inl (ptRank p.2.1 k.1))` at `k`, which `stepAssign` preserves
                have hinit : (initAssign p).getD k.1 none = some (Sum.inl (ptRank p.2.1 k.1)) := by
                  unfold initAssign
                  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range k.2]
                  simp only [Option.map_some, Option.getD_some, beq_iff_eq, htag, ↓reduceIte]
                have hfin := iter_stepAssign_mono p (Nat.zero_le p.1) k.2 hinit
                obtain ⟨_, _, _, hall, hnodes⟩ := resolvePat_eq_some_inv hres
                have hnk : nodes[k.1]? = some (Sum.inl (ptRank p.2.1 k.1)) := by
                  rw [hnodes, List.getElem?_map]
                  have hlt_len : k.1 < ((stepAssign p.2.2)^[p.1] (initAssign p)).length := by
                    rw [iter_stepAssign_length]; exact k.2
                  rw [List.getD_eq_getElem?_getD] at hfin
                  cases hq : ((stepAssign p.2.2)^[p.1] (initAssign p))[k.1]? with
                  | none => rw [hq] at hfin; cases hfin
                  | some o => rw [hq] at hfin; simp at hfin; subst hfin; simp
                have hdec1 := hdec_tm k
                unfold dagToFTerm at hdec1
                rw [hnk] at hdec1
                exact (Option.some.inj hdec1).symm
              refine ⟨σ ⟨ptRank p.2.1 k.1, ptRank_strictMono k.2 htag⟩, ?_⟩
              change evalF hE H F w.I ((tm k).toFin (hlt k) |>.map σ) = kpt hE H _
              have : (tm k).toFin (hlt k) = .var ⟨ptRank p.2.1 k.1, ptRank_strictMono k.2 htag⟩ := by
                have haux : ∀ (t : FTerm ar ℕ) (ht : t.varsLt (ptRank p.2.1 p.1)) (v : ℕ) (hv : v < ptRank p.2.1 p.1),
                    t = .var v → t.toFin ht = .var ⟨v, hv⟩ := by rintro _ _ _ _ rfl; rfl
                exact haux (tm k) (hlt k) (ptRank p.2.1 k.1) (ptRank_strictMono k.2 htag) hvar
              rw [this]; rfl
            | false =>
              have hnotpt := htags k.1 k.2
              rw [htag] at hnotpt
              simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true'] at hnotpt
              intro hpt
              obtain ⟨v, hv1, hv2⟩ := (evalF_isPt_iff hE H F hσ ((tm k).toFin (hlt k))).mp hpt
              rw [FTerm.toFin_map_val] at hv1 hv2
              have hv_check := hnotpt v.1 v.2
              have h1 : decLE ((k.1, nodes), (0, [Sum.inl v.1])) = true :=
                (hdecLE_spec _).mpr ⟨tm k, .var v.1, by rw [hlen]; exact hdec_tm k, by simp [dagToFTerm], hv1⟩
              have h2 : decLE ((0, [Sum.inl v.1]), (k.1, nodes)) = true :=
                (hdecLE_spec _).mpr ⟨.var v.1, tm k, by simp [dagToFTerm], by rw [hlen]; exact hdec_tm k, hv2⟩
              rw [h1, h2] at hv_check; simp at hv_check
        · intro e he
          have he_wf : wfEq ar p.1 e = true := by
            unfold wfPat at hwf; rw [List.all_eq_true] at hwf; exact hwf e he
          unfold wfEq at he_wf
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at he_wf
          obtain ⟨⟨⟨hr, hlen_e⟩, hargs_lt⟩, hres_lt⟩ := he_wf
          have hlen_get : e.2.1.length = ar.get ⟨e.1, hr⟩ := by
            simpa [List.getD_eq_getElem?_getD, hr] using hlen_e
          have hargs_lt' : ∀ j : Fin (ar.get ⟨e.1, hr⟩), e.2.1.getD j.1 0 < p.1 := fun j => by
            have hj : j.1 < e.2.1.length := by rw [hlen_get]; exact j.2
            rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
            exact hargs_lt _ (List.getElem_mem hj)
          refine ⟨hr, hlen_get, hargs_lt', hres_lt, ?_⟩
          obtain ⟨hle1_b, hle2_b⟩ := heqs e he
          let nodes' := nodes ++ [Sum.inr (e.1, e.2.1)]
          have hlen' : nodes'.length = p.1 + 1 := by simp [nodes', hlen]
          let appTm : FTerm ar ℕ := .app ⟨e.1, hr⟩ (fun j => tm ⟨e.2.1.getD j.1 0, hargs_lt' j⟩)
          have hdec_app : dagToFTerm ar nodes' (nodes'.length + 1) nodes.length = some appTm := by
            rw [hlen']
            unfold dagToFTerm
            have hget : nodes'[nodes.length]? = some (Sum.inr (e.1, e.2.1)) := by
              simp [nodes']
            rw [hget]
            simp only [hr, hlen_get, ↓reduceDIte, Option.map_eq_some_iff]
            refine ⟨fun j => tm ⟨e.2.1.getD j.1 0, hargs_lt' j⟩, (seqFin_eq_some_iff).mpr fun j => ?_, rfl⟩
            exact dagToFTerm_append ar nodes _ (hdec_tm ⟨e.2.1.getD j.1 0, hargs_lt' j⟩)
          have hdec_res : dagToFTerm ar nodes' (nodes'.length + 1) e.2.2 = some (tm ⟨e.2.2, hres_lt⟩) := by
            rw [hlen']
            exact dagToFTerm_append ar nodes _ (dagToFTerm_mono ar nodes (Nat.le_succ _) (hdec_tm ⟨e.2.2, hres_lt⟩))
          obtain ⟨t1, t2, ht1, ht2, htle1⟩ := (hdecLE_spec _).mp hle1_b
          obtain ⟨u1, u2, hu1, hu2, htle2⟩ := (hdecLE_spec _).mp hle2_b
          have eq1 : t1 = appTm := Option.some.inj (ht1.symm.trans hdec_app)
          have eq2 : t2 = tm ⟨e.2.2, hres_lt⟩ := Option.some.inj (ht2.symm.trans hdec_res)
          have eq3 : u1 = tm ⟨e.2.2, hres_lt⟩ := Option.some.inj (hu1.symm.trans hdec_res)
          have eq4 : u2 = appTm := Option.some.inj (hu2.symm.trans hdec_app)
          subst eq1; subst eq2; subst eq3; subst eq4
          have happ_lt : appTm.varsLt (ptRank p.2.1 p.1) := fun j => hlt ⟨e.2.1.getD j.1 0, hargs_lt' j⟩
          have le1 := (evalF_le_iff_termLE_varsLt hE H F hσ happ_lt (hlt ⟨e.2.2, hres_lt⟩)).mpr htle1
          have le2 := (evalF_le_iff_termLE_varsLt hE H F hσ (hlt ⟨e.2.2, hres_lt⟩) happ_lt).mpr htle2
          exact le_antisymm le1 le2
      · rintro ⟨d, _, hd⟩
        obtain ⟨σ, hσ, hdeq⟩ := hcop hd
        refine ⟨⟨⟨(hhasW_spec _).mpr ⟨σ, hσ⟩, ?_⟩, ?_⟩, ?_⟩
        · intro k hk
          have hk1 : k < p.1 := by omega
          have hk2 : k + 1 < p.1 := by omega
          have hlt_d : (d ⟨k, hk1⟩).1 < (d ⟨k + 1, hk2⟩).1 := hd.1 (show (⟨k, hk1⟩ : Fin p.1) < ⟨k + 1, hk2⟩ by exact Nat.lt_succ_self k)
          rw [hdeq ⟨k, hk1⟩, hdeq ⟨k + 1, hk2⟩] at hlt_d
          have hle1 : TermLE hE H F (tm ⟨k, hk1⟩) (tm ⟨k + 1, hk2⟩) :=
            (evalF_le_iff_termLE_varsLt hE H F hσ (hlt _) (hlt _)).mp (le_of_lt hlt_d)
          have hnot2 : ¬ TermLE hE H F (tm ⟨k + 1, hk2⟩) (tm ⟨k, hk1⟩) := fun h =>
            not_le_of_gt hlt_d ((evalF_le_iff_termLE_varsLt hE H F hσ (hlt _) (hlt _)).mpr h)
          refine ⟨(hdecLE_spec _).mpr ⟨_, _, by rw [hlen]; exact hdec_tm _, by rw [hlen]; exact hdec_tm _, hle1⟩, ?_⟩
          cases h2 : decLE ((k + 1, nodes), (k, nodes)) with
          | false => rfl
          | true =>
            obtain ⟨t1, t2, ht1, ht2, htle⟩ := (hdecLE_spec _).mp h2
            rw [hlen] at ht1 ht2
            have eq1 := Option.some.inj (ht1.symm.trans (hdec_tm ⟨k + 1, hk2⟩))
            have eq2 := Option.some.inj (ht2.symm.trans (hdec_tm ⟨k, hk1⟩))
            exact absurd (eq1 ▸ eq2 ▸ htle) hnot2
        · intro k hk
          cases htag : p.2.1.getD k none with
          | none => trivial
          | some b =>
            cases b with
            | true => trivial
            | false =>
              intro v hv
              have hnotpt := hd.2.1 ⟨k, hk⟩
              rw [htag] at hnotpt
              change ¬ ∃ j : w.I, (d ⟨k, hk⟩).1 = kpt hE H j at hnotpt
              rw [hdeq ⟨k, hk⟩] at hnotpt
              cases hb : (decLE ((k, nodes), (0, [Sum.inl v])) && decLE ((0, [Sum.inl v]), (k, nodes))) with
              | false => rfl
              | true =>
                simp only [Bool.and_eq_true] at hb
                obtain ⟨t1, t2, ht1, ht2, hle1⟩ := (hdecLE_spec _).mp hb.1
                obtain ⟨u1, u2, hu1, hu2, hle2⟩ := (hdecLE_spec _).mp hb.2
                rw [hlen] at ht1 hu2
                have eq1 := Option.some.inj (ht1.symm.trans (hdec_tm ⟨k, hk⟩))
                have eq2 : t2 = .var v := Option.some.inj (ht2.symm.trans (by simp [dagToFTerm]))
                have eq3 : u1 = .var v := Option.some.inj (hu1.symm.trans (by simp [dagToFTerm]))
                have eq4 := Option.some.inj (hu2.symm.trans (hdec_tm ⟨k, hk⟩))
                subst eq1; subst eq2; subst eq3; subst eq4
                have hpt := (evalF_isPt_iff hE H F hσ ((tm ⟨k, hk⟩).toFin (hlt ⟨k, hk⟩))).mpr
                  ⟨⟨v, hv⟩, by rwa [FTerm.toFin_map_val], by rwa [FTerm.toFin_map_val]⟩
                exact absurd hpt hnotpt
        · intro e he
          obtain ⟨hr, hlen_e, hargs_lt, hres_lt, heq⟩ := hd.2.2 e he
          let nodes' := nodes ++ [Sum.inr (e.1, e.2.1)]
          have hlen' : nodes'.length = p.1 + 1 := by simp [nodes', hlen]
          let appTm : FTerm ar ℕ := .app ⟨e.1, hr⟩ (fun j => tm ⟨e.2.1.getD j.1 0, hargs_lt j⟩)
          have hdec_app : dagToFTerm ar nodes' (nodes'.length + 1) nodes.length = some appTm := by
            rw [hlen']
            unfold dagToFTerm
            have hget : nodes'[nodes.length]? = some (Sum.inr (e.1, e.2.1)) := by simp [nodes']
            rw [hget]
            simp only [hr, hlen_e, ↓reduceDIte, Option.map_eq_some_iff]
            refine ⟨fun j => tm ⟨e.2.1.getD j.1 0, hargs_lt j⟩, (seqFin_eq_some_iff).mpr fun j => ?_, rfl⟩
            exact dagToFTerm_append ar nodes _ (hdec_tm ⟨e.2.1.getD j.1 0, hargs_lt j⟩)
          have hdec_res : dagToFTerm ar nodes' (nodes'.length + 1) e.2.2 = some (tm ⟨e.2.2, hres_lt⟩) := by
            rw [hlen']
            exact dagToFTerm_append ar nodes _ (dagToFTerm_mono ar nodes (Nat.le_succ _) (hdec_tm ⟨e.2.2, hres_lt⟩))
          have happ_lt : appTm.varsLt (ptRank p.2.1 p.1) := fun j => hlt ⟨e.2.1.getD j.1 0, hargs_lt j⟩
          have heval_eq : evalF hE H F w.I ((appTm.toFin happ_lt).map σ) = evalF hE H F w.I ((tm ⟨e.2.2, hres_lt⟩).toFin (hlt _) |>.map σ) := by
            change opF hE H F w.I ⟨e.1, hr⟩ (fun j => evalF hE H F w.I ((tm ⟨e.2.1.getD j.1 0, hargs_lt j⟩).toFin (hlt _) |>.map σ)) = _
            rw [← hdeq ⟨e.2.2, hres_lt⟩]
            convert heq using 1
            congr 1; funext j
            exact (hdeq ⟨e.2.1.getD j.1 0, hargs_lt j⟩).symm
          have hle1 := (evalF_le_iff_termLE_varsLt hE H F hσ happ_lt (hlt ⟨e.2.2, hres_lt⟩)).mp (le_of_eq heval_eq)
          have hle2 := (evalF_le_iff_termLE_varsLt hE H F hσ (hlt ⟨e.2.2, hres_lt⟩) happ_lt).mp (le_of_eq heval_eq.symm)
          exact ⟨(hdecLE_spec _).mpr ⟨_, _, hdec_app, hdec_res, hle1⟩,
            (hdecLE_spec _).mpr ⟨_, _, hdec_res, hdec_app, hle2⟩⟩
  -- 2. `Uniform`
  have hUnif : (closedFnLevelGood hE H F).Uniform := by
    let cmp : (FnPat × ℕ) × (FnPat × ℕ) → Bool := fun q =>
      match resolvePat ar q.1.1, resolvePat ar q.2.1 with
      | some (_, nodesP), some (_, nodesQ) => decLE ((q.1.2, nodesP), (q.2.2, nodesQ))
      | _, _ => false
    have hcmp_comp : Computable cmp := by
      have hinner : Computable (fun x : ((FnPat × ℕ) × (FnPat × ℕ)) × (ℕ × List DAGNode) =>
          match resolvePat ar x.1.2.1 with
          | none => false
          | some (_, nodesQ) => decLE ((x.1.1.2, x.2.2), (x.1.2.2, nodesQ))) :=
        (Computable.option_casesOn
          ((resolvePat_computable ar).comp (Computable.fst.comp (Computable.snd.comp Computable.fst)))
          (.const false)
          (hdecLE_comp.comp
            (((Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))).pair
              (Computable.snd.comp (Computable.snd.comp Computable.fst))).pair
            ((Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair
              (Computable.snd.comp Computable.snd)))).to₂).of_eq fun x => by
            cases resolvePat ar x.1.2.1 <;> rfl
      exact (Computable.option_casesOn
        ((resolvePat_computable ar).comp (Computable.fst.comp Computable.fst))
        (.const false) hinner.to₂).of_eq fun q => by
          cases resolvePat ar q.1.1 <;> rfl
    refine ⟨cmp, hcmp_comp, fun w p q ⟨dp, hclp, hdp⟩ ⟨dq, hclq, hdq⟩ => ?_⟩
    obtain ⟨cp, hcp, hminp⟩ := closedPat_leastCopy hE H F w.good hclp hdp
    obtain ⟨cq, hcq, hminq⟩ := closedPat_leastCopy hE H F w.good hclq hdq
    let cpH : Fin p.1 → TermHull hE H F w.I := fun k => ⟨cp k, closedPat_copy_in_hull hE H F hclp hcp k⟩
    let cqH : Fin q.1 → TermHull hE H F w.I := fun k => ⟨cq k, closedPat_copy_in_hull hE H F hclq hcq k⟩
    refine ⟨cpH, cqH, ⟨⟨hclp, hcp⟩, fun d ⟨_, hd⟩ k => hminp (Subtype.val ∘ d) hd k⟩,
      ⟨⟨hclq, hcq⟩, fun d ⟨_, hd⟩ k => hminq (Subtype.val ∘ d) hd k⟩, fun i j => ?_⟩
    unfold IsClosed at hclp hclq
    cases hresp : resolvePat ar p with
    | none => simp [hresp] at hclp
    | some rnp =>
      rcases rnp with ⟨rp, nodesP⟩
      cases hresq : resolvePat ar q with
      | none => simp [hresq] at hclq
      | some rnq =>
        rcases rnq with ⟨rq, nodesQ⟩
        dsimp only [cmp]
        rw [hresp, hresq]
        obtain ⟨tmp, hltp, hdecp, hcopp⟩ := resolvePat_spec hE H F hresp
        obtain ⟨tmq, hltq, hdecq, hcopq⟩ := resolvePat_spec hE H F hresq
        obtain ⟨_, hrp_eq, hlenp, _, _⟩ := resolvePat_eq_some_inv hresp
        obtain ⟨_, hrq_eq, hlenq, _, _⟩ := resolvePat_eq_some_inv hresq
        subst hrp_eq; subst hrq_eq
        obtain ⟨σp, hσp, hcp_eq⟩ := hcopp hcp
        obtain ⟨σq, hσq, hcq_eq⟩ := hcopq hcq
        -- Since `cp` and `cq` are least copies, `σp` and `σq` must equal the `Nth`-minimal tuples `ιp` and `ιq`!
        obtain ⟨ιp, hιp, hNthp⟩ := exists_least_strictMono w.good ⟨σp, hσp⟩
        obtain ⟨ιq, hιq, hNthq⟩ := exists_least_strictMono w.good ⟨σq, hσq⟩
        have hcp_eq_ι : cp i = evalF hE H F w.I ((tmp i).toFin (hltp i) |>.map ιp) := by
          let dp' : Fin p.1 → KI hE H w.I := fun k => evalF hE H F w.I ((tmp k).toFin (hltp k) |>.map ιp)
          have hdp'_copy : FnCopy hE H F p w.I dp' := by
            refine ⟨fun a b hab => ?_, fun k => ?_, fun e he => ?_⟩
            · have := hcp.1 hab
              rw [hcp_eq a, hcp_eq b] at this
              exact lt_of_le_of_ne ((evalF_le_iff_termLE hE H F hιp _ _).mpr ((evalF_le_iff_termLE hE H F hσp _ _).mp (le_of_lt this)))
                (fun heq => not_le_of_gt this ((evalF_le_iff_termLE hE H F hσp _ _).mpr ((evalF_le_iff_termLE hE H F hιp _ _).mp (le_of_eq heq.symm))))
            · have hk := hcp.2.1 k
              cases htag : p.2.1.getD k.1 none with
              | none => trivial
              | some b =>
                rw [htag] at hk
                cases b with
                | true =>
                  rw [hcp_eq k] at hk
                  exact (evalF_isPt_iff hE H F hιp _).mpr ((evalF_isPt_iff hE H F hσp _).mp hk)
                | false =>
                  rw [hcp_eq k] at hk
                  exact fun h => hk ((evalF_isPt_iff hE H F hσp _).mpr ((evalF_isPt_iff hE H F hιp _).mp h))
            · obtain ⟨hr, hlen_e, hargs_lt, hres_lt, heq⟩ := hcp.2.2 e he
              refine ⟨hr, hlen_e, hargs_lt, hres_lt, ?_⟩
              let appTm : FTerm ar (Fin (ptRank p.2.1 p.1)) := .app ⟨e.1, hr⟩ (fun l => (tmp ⟨e.2.1.getD l.1 0, hargs_lt l⟩).toFin (hltp _))
              have heq' : evalF hE H F w.I (appTm.map σp) = evalF hE H F w.I ((tmp ⟨e.2.2, hres_lt⟩).toFin (hltp _) |>.map σp) := by
                rw [← hcp_eq ⟨e.2.2, hres_lt⟩]
                convert heq using 1
                change opF _ _ _ _ _ (fun l => evalF _ _ _ _ _) = _
                congr 1; funext l; exact (hcp_eq ⟨e.2.1.getD l.1 0, hargs_lt l⟩).symm
              exact le_antisymm
                ((evalF_le_iff_termLE hE H F hιp _ _).mpr ((evalF_le_iff_termLE hE H F hσp _ _).mp (le_of_eq heq')))
                ((evalF_le_iff_termLE hE H F hιp _ _).mpr ((evalF_le_iff_termLE hE H F hσp _ _).mp (le_of_eq heq'.symm)))
          have hle1 : cp i ≤ dp' i := hminp dp' hdp'_copy i
          have hle2 : dp' i ≤ cp i := by
            rw [hcp_eq i]
            have hι_le : ∀ v, ιp v ≤ σp v := hNthp σp hσp
            let ιp' : ULift.{u} (Fin (ptRank p.2.1 p.1)) → w.I := fun v => ιp v.down
            let σp' : ULift.{u} (Fin (ptRank p.2.1 p.1)) → w.I := fun v => σp v.down
            have e1 : ((tmp i).toFin (hltp i)).map ιp = (((tmp i).toFin (hltp i)).map ULift.up).map ιp' := by rw [FTerm.map_comp]; rfl
            have e2 : ((tmp i).toFin (hltp i)).map σp = (((tmp i).toFin (hltp i)).map ULift.up).map σp' := by rw [FTerm.map_comp]; rfl
            change evalF _ _ _ _ _ ≤ evalF _ _ _ _ _
            rw [e1, e2, ← kmap_evalF hE H F (fun a b h => hιp h), ← kmap_evalF hE H F (fun a b h => hσp h)]
            exact kmap_shift hE H (fun a b h => hιp h) (fun a b h => hσp h) (fun v => hι_le v.down) _
          exact le_antisymm hle1 hle2
        have hcq_eq_ι : cq j = evalF hE H F w.I ((tmq j).toFin (hltq j) |>.map ιq) := by
          let dq' : Fin q.1 → KI hE H w.I := fun k => evalF hE H F w.I ((tmq k).toFin (hltq k) |>.map ιq)
          have hdq'_copy : FnCopy hE H F q w.I dq' := by
            refine ⟨fun a b hab => ?_, fun k => ?_, fun e he => ?_⟩
            · have := hcq.1 hab
              rw [hcq_eq a, hcq_eq b] at this
              exact lt_of_le_of_ne ((evalF_le_iff_termLE hE H F hιq _ _).mpr ((evalF_le_iff_termLE hE H F hσq _ _).mp (le_of_lt this)))
                (fun heq => not_le_of_gt this ((evalF_le_iff_termLE hE H F hσq _ _).mpr ((evalF_le_iff_termLE hE H F hιq _ _).mp (le_of_eq heq.symm))))
            · have hk := hcq.2.1 k
              cases htag : q.2.1.getD k.1 none with
              | none => trivial
              | some b =>
                rw [htag] at hk
                cases b with
                | true =>
                  rw [hcq_eq k] at hk
                  exact (evalF_isPt_iff hE H F hιq _).mpr ((evalF_isPt_iff hE H F hσq _).mp hk)
                | false =>
                  rw [hcq_eq k] at hk
                  exact fun h => hk ((evalF_isPt_iff hE H F hσq _).mpr ((evalF_isPt_iff hE H F hιq _).mp h))
            · obtain ⟨hr, hlen_e, hargs_lt, hres_lt, heq⟩ := hcq.2.2 e he
              refine ⟨hr, hlen_e, hargs_lt, hres_lt, ?_⟩
              let appTm : FTerm ar (Fin (ptRank q.2.1 q.1)) := .app ⟨e.1, hr⟩ (fun l => (tmq ⟨e.2.1.getD l.1 0, hargs_lt l⟩).toFin (hltq _))
              have heq' : evalF hE H F w.I (appTm.map σq) = evalF hE H F w.I ((tmq ⟨e.2.2, hres_lt⟩).toFin (hltq _) |>.map σq) := by
                rw [← hcq_eq ⟨e.2.2, hres_lt⟩]
                convert heq using 1
                change opF _ _ _ _ _ (fun l => evalF _ _ _ _ _) = _
                congr 1; funext l; exact (hcq_eq ⟨e.2.1.getD l.1 0, hargs_lt l⟩).symm
              exact le_antisymm
                ((evalF_le_iff_termLE hE H F hιq _ _).mpr ((evalF_le_iff_termLE hE H F hσq _ _).mp (le_of_eq heq')))
                ((evalF_le_iff_termLE hE H F hιq _ _).mpr ((evalF_le_iff_termLE hE H F hσq _ _).mp (le_of_eq heq'.symm)))
          have hle1 : cq j ≤ dq' j := hminq dq' hdq'_copy j
          have hle2 : dq' j ≤ cq j := by
            rw [hcq_eq j]
            have hι_le : ∀ v, ιq v ≤ σq v := hNthq σq hσq
            let ιq' : ULift.{u} (Fin (ptRank q.2.1 q.1)) → w.I := fun v => ιq v.down
            let σq' : ULift.{u} (Fin (ptRank q.2.1 q.1)) → w.I := fun v => σq v.down
            have e1 : ((tmq j).toFin (hltq j)).map ιq = (((tmq j).toFin (hltq j)).map ULift.up).map ιq' := by rw [FTerm.map_comp]; rfl
            have e2 : ((tmq j).toFin (hltq j)).map σq = (((tmq j).toFin (hltq j)).map ULift.up).map σq' := by rw [FTerm.map_comp]; rfl
            change evalF _ _ _ _ _ ≤ evalF _ _ _ _ _
            rw [e1, e2, ← kmap_evalF hE H F (fun a b h => hιq h), ← kmap_evalF hE H F (fun a b h => hσq h)]
            exact kmap_shift hE H (fun a b h => hιq h) (fun a b h => hσq h) (fun v => hι_le v.down) _
          exact le_antisymm hle1 hle2
        -- Combine `ιp` and `ιq` into `ιM : Fin M → w.I` for `M = max rp rq`
        let M := max (ptRank p.2.1 p.1) (ptRank q.2.1 q.1)
        have hhasM : MainBench.Has w.I M := by
          by_cases hle : ptRank p.2.1 p.1 ≤ ptRank q.2.1 q.1
          · rw [show M = ptRank q.2.1 q.1 from max_eq_right hle]; exact ⟨σq, hσq⟩
          · rw [show M = ptRank p.2.1 p.1 from max_eq_left (le_of_not_ge hle)]; exact ⟨σp, hσp⟩
        obtain ⟨ιM, hιM, hNthM⟩ := exists_least_strictMono w.good hhasM
        have hιp_eq : ∀ v : Fin (ptRank p.2.1 p.1), ιp v = ιM (Fin.castLE (le_max_left _ _) v) := fun v => by
          have h1 : ιp v ≤ ιM (Fin.castLE (le_max_left _ _) v) :=
            hNthp (fun u => ιM (Fin.castLE (le_max_left _ _) u)) (fun a b hab => hιM (Fin.castLE_lt_castLE_iff.mpr hab)) v
          let τ : Fin M → w.I := fun u =>
            if hu : u.1 < ptRank p.2.1 p.1 then ιp ⟨u.1, hu⟩ else ιM u
          have hτ : StrictMono τ := fun a b hab => by
            dsimp only [τ]
            split_ifs with ha hb hb
            · exact hιp hab
            · exact lt_of_le_of_lt (hNthp (fun u => ιM (Fin.castLE (le_max_left _ _) u))
                (fun x y hxy => hιM (Fin.castLE_lt_castLE_iff.mpr hxy)) ⟨a.1, ha⟩) (hιM hab)
            · exfalso; exact ha (lt_trans hab hb)
            · exact hιM hab
          have h2 : ιM (Fin.castLE (le_max_left _ _) v) ≤ ιp v := by
            have := hNthM τ hτ (Fin.castLE (le_max_left _ _) v)
            simpa [τ, v.2] using this
          exact le_antisymm h1 h2
        have hιq_eq : ∀ v : Fin (ptRank q.2.1 q.1), ιq v = ιM (Fin.castLE (le_max_right _ _) v) := fun v => by
          have h1 : ιq v ≤ ιM (Fin.castLE (le_max_right _ _) v) :=
            hNthq (fun u => ιM (Fin.castLE (le_max_right _ _) u)) (fun a b hab => hιM (Fin.castLE_lt_castLE_iff.mpr hab)) v
          let τ : Fin M → w.I := fun u =>
            if hu : u.1 < ptRank q.2.1 q.1 then ιq ⟨u.1, hu⟩ else ιM u
          have hτ : StrictMono τ := fun a b hab => by
            dsimp only [τ]
            split_ifs with ha hb hb
            · exact hιq hab
            · exact lt_of_le_of_lt (hNthq (fun u => ιM (Fin.castLE (le_max_right _ _) u))
                (fun x y hxy => hιM (Fin.castLE_lt_castLE_iff.mpr hxy)) ⟨a.1, ha⟩) (hιM hab)
            · exfalso; exact ha (lt_trans hab hb)
            · exact hιM hab
          have h2 : ιM (Fin.castLE (le_max_right _ _) v) ≤ ιq v := by
            have := hNthM τ hτ (Fin.castLE (le_max_right _ _) v)
            simpa [τ, v.2] using this
          exact le_antisymm h1 h2
        change decLE ((i.1, nodesP), (j.1, nodesQ)) = true ↔ cp i ≤ cq j
        rw [hdecLE_spec, hcp_eq_ι, hcq_eq_ι]
        have ep : ((tmp i).toFin (hltp i)).map ιp = ((tmp i).toFin (FTerm.varsLt_mono (le_max_left _ _) (hltp i))).map ιM := by
          rw [FTerm.toFin_map_castLE (le_max_left _ _) ιM (tmp i) (hltp i)]
          congr 1; funext v; exact hιp_eq v
        have eq_ : ((tmq j).toFin (hltq j)).map ιq = ((tmq j).toFin (FTerm.varsLt_mono (le_max_right _ _) (hltq j))).map ιM := by
          rw [FTerm.toFin_map_castLE (le_max_right _ _) ιM (tmq j) (hltq j)]
          congr 1; funext v; exact hιq_eq v
        rw [ep, eq_, evalF_le_iff_termLE_varsLt hE H F hιM]
        constructor
        · rintro ⟨t1, t2, ht1, ht2, htle⟩
          rw [hlenp] at ht1; rw [hlenq] at ht2
          have e1 := Option.some.inj (ht1.symm.trans (hdecp i))
          have e2 := Option.some.inj (ht2.symm.trans (hdecq j))
          rwa [← e1, ← e2]
        · intro htle
          exact ⟨tmp i, tmq j, by rw [hlenp]; exact hdecp i, by rw [hlenq]; exact hdecq j, htle⟩
  -- 3. `Recover`
  have hRec : ∀ w w' : GoodIx.{u}, (closedFnLevelGood hE H F).Recover w w' :=
    fun w w' => closedFnLevel_recover hE H F w.toIx w'.toIx
  exact Level.passes_of hOcc hUnif hRec

/-! #### Converse direction `(→)` of Question 3: `Occ wNat → ComputablePred (DAGTermLE)` -/

/-- One bottom-up step computing `validDAGFuel` for all indices `< nodes.length`. -/
def validDAGStep (ar : List ℕ) (nodes : List DAGNode) (prev : List Bool) : List Bool :=
  (List.range nodes.length).map fun u =>
    match nodes.getD u (Sum.inl 0) with
    | Sum.inl _ => true
    | Sum.inr (r, args) =>
      decide (r < ar.length) && decide (args.length = ar.getD r 0) &&
        args.all (fun a => prev.getD a false)

def validDAGVec (ar : List ℕ) (nodes : List DAGNode) (fuel : ℕ) : List Bool :=
  (validDAGStep ar nodes)^[fuel] (List.replicate nodes.length false)

theorem validDAGVec_length (ar : List ℕ) (nodes : List DAGNode) :
    ∀ fuel, (validDAGVec ar nodes fuel).length = nodes.length
  | 0 => by simp [validDAGVec]
  | fuel + 1 => by
    unfold validDAGVec
    rw [Function.iterate_succ_apply']
    simp [validDAGStep]

theorem validDAGVec_getD_eq (ar : List ℕ) (nodes : List DAGNode) :
    ∀ fuel u, (validDAGVec ar nodes fuel).getD u false = validDAGFuel ar nodes fuel u
  | 0, u => by
    unfold validDAGVec validDAGFuel
    simp only [Function.iterate_zero, id_eq, List.getD_eq_getElem?_getD]
    by_cases hu : u < nodes.length
    · simp [hu]
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  | fuel + 1, u => by
    unfold validDAGVec validDAGFuel
    rw [Function.iterate_succ_apply']
    unfold validDAGStep
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hu : u < nodes.length
    · rw [List.getElem?_range hu, Option.map_some, Option.getD_some]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
      cases hnd : nodes[u] with
      | inl _ => rfl
      | inr ra =>
        rcases ra with ⟨r, args⟩
        dsimp only
        rw [List.all_congr rfl fun a _ => validDAGVec_getD_eq ar nodes fuel a]
    · rw [List.getElem?_eq_none (by simp; omega), Option.map_none, Option.getD_none,
        List.getElem?_eq_none (not_lt.mp hu)]

theorem validDAGStep_computable (ar : List ℕ) :
    Computable (fun q : List DAGNode × List Bool => validDAGStep ar q.1 q.2) := by
  unfold validDAGStep
  have hrange : Computable (fun q : List DAGNode × List Bool => List.range q.1.length) :=
    computable_list_range.comp (Primrec.list_length.to_comp.comp Computable.fst)
  have hbody : Computable (fun x : (List DAGNode × List Bool) × ℕ =>
      match x.1.1.getD x.2 (Sum.inl 0) with
      | Sum.inl _ => true
      | Sum.inr (op, args) =>
        decide (op < ar.length) && decide (args.length = ar.getD op 0) &&
          args.all (fun a => x.1.2.getD a false)) := by
    have hnd : Computable (fun x : (List DAGNode × List Bool) × ℕ => x.1.1.getD x.2 (Sum.inl 0)) :=
      computable_list_getD (Computable.fst.comp Computable.fst) Computable.snd (.const (Sum.inl 0))
    have hinr : Computable₂ (fun (x : (List DAGNode × List Bool) × ℕ) (ra : ℕ × List ℕ) =>
        decide (ra.1 < ar.length) && decide (ra.2.length = ar.getD ra.1 0) &&
          ra.2.all (fun a => x.1.2.getD a false)) := by
      have c1 : Computable (fun y : ((List DAGNode × List Bool) × ℕ) × (ℕ × List ℕ) => decide (y.2.1 < ar.length)) :=
        computable_nat_lt (Computable.fst.comp Computable.snd) (.const ar.length)
      have c2 : Computable (fun y : ((List DAGNode × List Bool) × ℕ) × (ℕ × List ℕ) => decide (y.2.2.length = ar.getD y.2.1 0)) :=
        computable_eq (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))
          (computable_list_getD (.const ar) (Computable.fst.comp Computable.snd) (.const 0))
      have c3 : Computable (fun y : ((List DAGNode × List Bool) × ℕ) × (ℕ × List ℕ) => y.2.2.all (fun a => y.1.1.2.getD a false)) := by
        have hf3 : Computable (fun y : ((List DAGNode × List Bool) × ℕ) × (ℕ × List ℕ) => y.2.2) :=
          Computable.snd.comp Computable.snd
        have hp3 : Computable (fun z : (((List DAGNode × List Bool) × ℕ) × (ℕ × List ℕ)) × ℕ => z.1.1.1.2.getD z.2 false) :=
          computable_list_getD (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
            Computable.snd (.const false)
        exact (computable_list_all hf3 hp3).of_eq fun _ => rfl
      exact (computable_and_bool (computable_and_bool c1 c2) c3).to₂
    exact (computable_sum_casesOn hnd (Computable.const true).to₂ hinr).of_eq fun x => by
      cases x.1.1.getD x.2 (Sum.inl 0) <;> rfl
  exact (computable_list_map hrange hbody).of_eq fun _ => rfl

theorem validDAGFuel_computable (ar : List ℕ) :
    Computable (fun q : List DAGNode × ℕ × ℕ => validDAGFuel ar q.1 q.2.1 q.2.2) := by
  have hrep : Computable (fun q : List DAGNode × ℕ × ℕ => List.replicate q.1.length false) := by
    have h : Computable (fun n : ℕ => (List.range n).map (fun _ => false)) :=
      computable_list_map computable_list_range (.const false)
    exact (h.comp (Primrec.list_length.to_comp.comp Computable.fst)).of_eq fun q => by
      simp [List.map_const']
  have hvec : Computable (fun q : List DAGNode × ℕ × ℕ => validDAGVec ar q.1 q.2.1) := by
    unfold validDAGVec
    exact computable_iterate (Computable.fst.comp Computable.snd) hrep
      ((validDAGStep_computable ar).comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
  exact (computable_list_getD hvec (Computable.snd.comp Computable.snd) (.const false)).of_eq fun q =>
    validDAGVec_getD_eq ar q.1 q.2.1 q.2.2

/-- All lists of length `m` with entries `< k`. -/
def allMaps : ℕ → ℕ → List (List ℕ)
  | 0, _ => [[]]
  | m + 1, k => (allMaps m k).flatMap (fun l => (List.range k).map (fun x => x :: l))

theorem mem_allMaps_iff : ∀ {m k : ℕ} {l : List ℕ},
    l ∈ allMaps m k ↔ l.length = m ∧ ∀ x ∈ l, x < k
  | 0, k, l => by
    cases l <;> simp [allMaps]
  | m + 1, k, l => by
    simp only [allMaps, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro ⟨xs, hxs, x, hx, rfl⟩
      obtain ⟨hlen, hall⟩ := (mem_allMaps_iff (m := m)).mp hxs
      refine ⟨by simp [hlen], fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hx
      · exact hall y hy
    · rintro ⟨hlen, hall⟩
      cases l with
      | nil => simp at hlen
      | cons x xs =>
        refine ⟨xs, (mem_allMaps_iff (m := m)).mpr ⟨by simpa using hlen, fun y hy => hall y (List.mem_cons_of_mem _ hy)⟩,
          x, hall x List.mem_cons_self, rfl⟩

theorem allMaps_computable : Computable (fun q : ℕ × ℕ => allMaps q.1 q.2) := by
  have hstep : Computable (fun p : (ℕ × ℕ) × List (List ℕ) =>
      p.2.flatMap (fun l => (List.range p.1.2).map (fun x => x :: l))) := by
    have hinner : Computable (fun y : ((ℕ × ℕ) × List (List ℕ)) × List ℕ =>
        (List.range y.1.1.2).map (fun x => x :: y.2)) := by
      have hrange : Computable (fun y : ((ℕ × ℕ) × List (List ℕ)) × List ℕ => List.range y.1.1.2) :=
        computable_list_range.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
      have hcons : Computable (fun z : (((ℕ × ℕ) × List (List ℕ)) × List ℕ) × ℕ => z.2 :: z.1.2) :=
        Primrec.list_cons.to_comp.comp Computable.snd (Computable.snd.comp Computable.fst)
      exact (computable_list_map hrange hcons).of_eq fun _ => rfl
    exact (computable_list_flatMap Computable.snd hinner).of_eq fun _ => rfl
  have h : Computable (fun q : ℕ × ℕ => (fun acc => acc.flatMap (fun l => (List.range q.2).map (fun x => x :: l)))^[q.1] [[]]) :=
    computable_iterate Computable.fst (.const [[]]) hstep
  refine h.of_eq fun ⟨m, k⟩ => ?_
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih]; rfl

/-- Upper bound `≥ 1` strictly above every variable index appearing in `nodes`. -/
def maxVarNodes (nodes : List DAGNode) : ℕ :=
  nodes.foldl (fun acc nd => match nd with | Sum.inl v => max acc (v + 1) | Sum.inr _ => acc) 1

theorem maxVarNodes_pos (nodes : List DAGNode) : 0 < maxVarNodes nodes := by
  unfold maxVarNodes
  suffices ∀ (l : List DAGNode) (init : ℕ), init ≤ l.foldl (fun acc nd => match nd with | Sum.inl v => max acc (v + 1) | Sum.inr _ => acc) init by
    exact lt_of_lt_of_le Nat.zero_lt_one (this nodes 1)
  intro l
  induction l with
  | nil => intro init; exact le_rfl
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons]
    cases x with
    | inl v => exact le_trans (le_max_left _ _) (ih _)
    | inr _ => exact ih _

theorem maxVarNodes_gt {nodes : List DAGNode} {v : ℕ} (h : Sum.inl v ∈ nodes) : v < maxVarNodes nodes := by
  unfold maxVarNodes
  suffices ∀ (l : List DAGNode) (init : ℕ),
      init ≤ l.foldl (fun acc nd => match nd with | Sum.inl v => max acc (v + 1) | Sum.inr _ => acc) init ∧
      (Sum.inl v ∈ l → v < l.foldl (fun acc nd => match nd with | Sum.inl v => max acc (v + 1) | Sum.inr _ => acc) init) from
    (this nodes 1).2 h
  intro l
  induction l with
  | nil => intro init; exact ⟨le_rfl, fun hm => by simp at hm⟩
  | cons x xs ih =>
    intro init
    simp only [List.foldl_cons, List.mem_cons]
    cases x with
    | inl w =>
      obtain ⟨h1, h2⟩ := ih (max init (w + 1))
      refine ⟨le_trans (le_max_left _ _) h1, fun hm => ?_⟩
      rcases hm with heq | hm
      · have hw : v = w := Sum.inl.inj heq
        subst hw
        exact lt_of_lt_of_le (Nat.lt_succ_self v) (le_trans (le_max_right _ _) h1)
      · exact h2 hm
    | inr _ =>
      obtain ⟨h1, h2⟩ := ih init
      exact ⟨h1, fun hm => h2 (hm.resolve_left (by simp))⟩

theorem maxVarNodes_computable : Computable maxVarNodes := by
  unfold maxVarNodes
  have hstep : Computable (fun q : List DAGNode × ℕ × DAGNode =>
      match q.2.2 with | Sum.inl v => max q.2.1 (v + 1) | Sum.inr _ => q.2.1) := by
    have hinl : Computable₂ (fun (q : List DAGNode × ℕ × DAGNode) (v : ℕ) => max q.2.1 (v + 1)) := by
      have hmax : Computable (fun p : ℕ × ℕ => if p.1 ≤ p.2 then p.2 else p.1) :=
        (Computable.cond (computable_nat_le Computable.fst Computable.snd) Computable.snd Computable.fst).of_eq fun p => by
          by_cases h : p.1 ≤ p.2 <;> simp [h]
      exact (hmax.comp ((Computable.fst.comp (Computable.snd.comp Computable.fst)).pair
        (Primrec.succ.to_comp.comp Computable.snd))).of_eq (fun p => by
          dsimp only; split_ifs with h
          · exact (max_eq_right h).symm
          · exact (max_eq_left (le_of_not_ge h)).symm) |>.to₂
    have hinr : Computable₂ (fun (q : List DAGNode × ℕ × DAGNode) (_ : ℕ × List ℕ) => q.2.1) :=
      (Computable.fst.comp (Computable.snd.comp Computable.fst)).to₂
    exact (computable_sum_casesOn (Computable.snd.comp Computable.snd) hinl hinr).of_eq fun q => by
      cases q.2.2 <;> rfl
  exact (computable_list_foldl (Computable.id (α := List DAGNode)) (.const 1) hstep).of_eq fun _ => rfl

/-- Sanitize and shift a DAG by `shift`: invalid nodes become `Sum.inl 0`, valid `Sum.inr` child indices are shifted by `+ shift`. -/
def sanitizeShift (ar : List ℕ) (nodes : List DAGNode) (shift : ℕ) : List DAGNode :=
  (List.range nodes.length).map fun u =>
    if validDAGFuel ar nodes (nodes.length + 1) u then
      match nodes.getD u (Sum.inl 0) with
      | Sum.inl v => Sum.inl v
      | Sum.inr (op, args) => Sum.inr (op, args.map (· + shift))
    else Sum.inl 0

theorem sanitizeShift_length (ar : List ℕ) (nodes : List DAGNode) (shift : ℕ) :
    (sanitizeShift ar nodes shift).length = nodes.length := by
  simp [sanitizeShift]

theorem sanitizeShift_computable (ar : List ℕ) :
    Computable (fun q : List DAGNode × ℕ => sanitizeShift ar q.1 q.2) := by
  unfold sanitizeShift
  have hrange : Computable (fun q : List DAGNode × ℕ => List.range q.1.length) :=
    computable_list_range.comp (Primrec.list_length.to_comp.comp Computable.fst)
  have hbody : Computable (fun x : (List DAGNode × ℕ) × ℕ =>
      if validDAGFuel ar x.1.1 (x.1.1.length + 1) x.2 then
        match x.1.1.getD x.2 (Sum.inl 0) with
        | Sum.inl v => Sum.inl v
        | Sum.inr (op, args) => Sum.inr (op, args.map (· + x.1.2))
      else Sum.inl 0) := by
    have hval : Computable (fun x : (List DAGNode × ℕ) × ℕ => validDAGFuel ar x.1.1 (x.1.1.length + 1) x.2) :=
      (validDAGFuel_computable ar).comp
        ((Computable.fst.comp Computable.fst).pair
          ((Primrec.succ.to_comp.comp (Primrec.list_length.to_comp.comp (Computable.fst.comp Computable.fst))).pair Computable.snd))
    have hnd : Computable (fun x : (List DAGNode × ℕ) × ℕ => x.1.1.getD x.2 (Sum.inl 0)) :=
      computable_list_getD (Computable.fst.comp Computable.fst) Computable.snd (.const (Sum.inl 0))
    have hinl : Computable₂ (fun (_ : (List DAGNode × ℕ) × ℕ) (v : ℕ) => (Sum.inl v : DAGNode)) :=
      (computable_sum_inl.comp Computable.snd).to₂
    have hinr : Computable₂ (fun (x : (List DAGNode × ℕ) × ℕ) (ra : ℕ × List ℕ) =>
        (Sum.inr (ra.1, ra.2.map (· + x.1.2)) : DAGNode)) := by
      have hmap : Computable (fun y : ((List DAGNode × ℕ) × ℕ) × (ℕ × List ℕ) => y.2.2.map (· + y.1.1.2)) := by
        have hf : Computable (fun y : ((List DAGNode × ℕ) × ℕ) × (ℕ × List ℕ) => y.2.2) :=
          Computable.snd.comp Computable.snd
        have hg : Computable (fun z : (((List DAGNode × ℕ) × ℕ) × (ℕ × List ℕ)) × ℕ => z.2 + z.1.1.1.2) :=
          Primrec.nat_add.to_comp.comp Computable.snd (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst)))
        exact (computable_list_map hf hg).of_eq fun _ => rfl
      exact (computable_sum_inr.comp ((Computable.fst.comp Computable.snd).pair hmap)).to₂
    have hbranch : Computable (fun x : (List DAGNode × ℕ) × ℕ =>
        match x.1.1.getD x.2 (Sum.inl 0) with
        | Sum.inl v => Sum.inl v
        | Sum.inr (op, args) => Sum.inr (op, args.map (· + x.1.2))) :=
      (computable_sum_casesOn hnd hinl hinr).of_eq fun x => by
        cases x.1.1.getD x.2 (Sum.inl 0) <;> rfl
    exact (Computable.cond hval hbranch (.const (Sum.inl 0))).of_eq fun x => by
      cases validDAGFuel ar x.1.1 (x.1.1.length + 1) x.2 <;> rfl
  exact (computable_list_map hrange hbody).of_eq fun _ => rfl

/-- Check whether `π : List ℕ` (length `m`, entries `< k`) is a valid quotient-and-sort map for `(r, allNodes)`. -/
def validMap (r : ℕ) (allNodes : List DAGNode) (k : ℕ) (π : List ℕ) : Bool :=
  (List.range (r - 1)).all (fun v => decide (π.getD v 0 < π.getD (v + 1) 0)) &&
  (List.range k).all (fun j => π.any (fun x => x == j)) &&
  (List.range allNodes.length).all (fun u =>
    match allNodes.getD u (Sum.inl 0) with
    | Sum.inl v => π.getD u 0 == π.getD v 0
    | Sum.inr _ => true)

/-- Build the candidate closed pattern `p_π` from `(r, allNodes, k, π)`. -/
def patOfMap (r : ℕ) (allNodes : List DAGNode) (k : ℕ) (π : List ℕ) : FnPat :=
  (k,
   (List.range k).map (fun j => if (List.range r).any (fun v => π.getD v 0 == j) then some true else none),
   (List.range allNodes.length).flatMap (fun u =>
     match allNodes.getD u (Sum.inl 0) with
     | Sum.inl _ => []
     | Sum.inr (op, args) => [(op, args.map (fun a => π.getD a 0), π.getD u 0)]))

theorem validMap_computable :
    Computable (fun q : (ℕ × List DAGNode) × (ℕ × List ℕ) => validMap q.1.1 q.1.2 q.2.1 q.2.2) := by
  unfold validMap
  have c1 : Computable (fun q : (ℕ × List DAGNode) × (ℕ × List ℕ) =>
      (List.range (q.1.1 - 1)).all (fun v => decide (q.2.2.getD v 0 < q.2.2.getD (v + 1) 0))) := by
    have hf1 : Computable (fun q : (ℕ × List DAGNode) × (ℕ × List ℕ) => List.range (q.1.1 - 1)) :=
      computable_list_range.comp (Primrec.nat_sub.to_comp.comp (Computable.fst.comp Computable.fst) (.const 1))
    have hp1 : Computable (fun x : ((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ =>
        decide (x.1.2.2.getD x.2 0 < x.1.2.2.getD (x.2 + 1) 0)) := by
      have π_c : Computable (fun x : ((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ => x.1.2.2) :=
        Computable.snd.comp (Computable.snd.comp Computable.fst)
      have g1 := computable_list_getD π_c Computable.snd (.const 0)
      have g2 := computable_list_getD π_c (Primrec.succ.to_comp.comp Computable.snd) (.const 0)
      exact computable_nat_lt g1 g2
    exact (computable_list_all hf1 hp1).of_eq fun _ => rfl
  have c2 : Computable (fun q : (ℕ × List DAGNode) × (ℕ × List ℕ) =>
      (List.range q.2.1).all (fun j => q.2.2.any (fun x => x == j))) := by
    have hf2 : Computable (fun q : (ℕ × List DAGNode) × (ℕ × List ℕ) => List.range q.2.1) :=
      computable_list_range.comp (Computable.fst.comp Computable.snd)
    have hp2 : Computable (fun x : ((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ => x.1.2.2.any (fun y => y == x.2)) := by
      have hf2' : Computable (fun x : ((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ => x.1.2.2) :=
        Computable.snd.comp (Computable.snd.comp Computable.fst)
      have hp2' : Computable (fun y : (((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ) × ℕ => y.2 == y.1.2) :=
        (computable_eq Computable.snd (Computable.snd.comp Computable.fst)).of_eq fun y => by simp [beq_iff_eq]
      exact (computable_list_any hf2' hp2').of_eq fun _ => rfl
    exact (computable_list_all hf2 hp2).of_eq fun _ => rfl
  have c3 : Computable (fun q : (ℕ × List DAGNode) × (ℕ × List ℕ) =>
      (List.range q.1.2.length).all (fun u =>
        match q.1.2.getD u (Sum.inl 0) with
        | Sum.inl v => q.2.2.getD u 0 == q.2.2.getD v 0
        | Sum.inr _ => true)) := by
    have hf3 : Computable (fun q : (ℕ × List DAGNode) × (ℕ × List ℕ) => List.range q.1.2.length) :=
      computable_list_range.comp (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.fst))
    have hp3 : Computable (fun x : ((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ =>
        match x.1.1.2.getD x.2 (Sum.inl 0) with
        | Sum.inl v => x.1.2.2.getD x.2 0 == x.1.2.2.getD v 0
        | Sum.inr _ => true) := by
      have hnd := computable_list_getD (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd (.const (Sum.inl 0))
      have hinl : Computable₂ (fun (x : ((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ) (v : ℕ) =>
          x.1.2.2.getD x.2 0 == x.1.2.2.getD v 0) := by
        have π_c : Computable (fun y : (((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ) × ℕ => y.1.1.2.2) :=
          Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
        exact ((computable_eq
          (computable_list_getD π_c (Computable.snd.comp Computable.fst) (.const 0))
          (computable_list_getD π_c Computable.snd (.const 0))).of_eq fun y => by simp [beq_iff_eq]).to₂
      exact (computable_sum_casesOn hnd hinl (Computable.const true).to₂).of_eq fun x => by
        cases x.1.1.2.getD x.2 (Sum.inl 0) <;> rfl
    exact (computable_list_all hf3 hp3).of_eq fun _ => rfl
  exact computable_and_bool (computable_and_bool c1 c2) c3

theorem patOfMap_computable :
    Computable (fun q : (ℕ × List DAGNode) × (ℕ × List ℕ) => patOfMap q.1.1 q.1.2 q.2.1 q.2.2) := by
  unfold patOfMap
  have c_size : Computable (fun q : (ℕ × List DAGNode) × (ℕ × List ℕ) => q.2.1) :=
    Computable.fst.comp Computable.snd
  have c_tags : Computable (fun q : (ℕ × List DAGNode) × (ℕ × List ℕ) =>
      (List.range q.2.1).map (fun j => if (List.range q.1.1).any (fun v => q.2.2.getD v 0 == j) then some true else none)) := by
    have hf_t : Computable (fun q : (ℕ × List DAGNode) × (ℕ × List ℕ) => List.range q.2.1) :=
      computable_list_range.comp c_size
    have hg_t : Computable (fun x : ((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ =>
        if (List.range x.1.1.1).any (fun v => x.1.2.2.getD v 0 == x.2) then some true else none) := by
      have hany : Computable (fun x : ((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ =>
          (List.range x.1.1.1).any (fun v => x.1.2.2.getD v 0 == x.2)) := by
        have hfa : Computable (fun x : ((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ => List.range x.1.1.1) :=
          computable_list_range.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))
        have hpa : Computable (fun y : (((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ) × ℕ =>
            y.1.1.2.2.getD y.2 0 == y.1.2) :=
          (computable_eq
            (computable_list_getD (Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst)))
              Computable.snd (.const 0))
            (Computable.snd.comp Computable.fst)).of_eq fun y => by simp [beq_iff_eq]
        exact (computable_list_any hfa hpa).of_eq fun _ => rfl
      exact (Computable.cond hany (.const (some true)) (.const none)).of_eq fun x => by
        cases (List.range x.1.1.1).any (fun v => x.1.2.2.getD v 0 == x.2) <;> rfl
    exact (computable_list_map hf_t hg_t).of_eq fun _ => rfl
  have c_eqs : Computable (fun q : (ℕ × List DAGNode) × (ℕ × List ℕ) =>
      (List.range q.1.2.length).flatMap (fun u =>
        match q.1.2.getD u (Sum.inl 0) with
        | Sum.inl _ => []
        | Sum.inr (op, args) => [(op, args.map (fun a => q.2.2.getD a 0), q.2.2.getD u 0)])) := by
    have hf_e : Computable (fun q : (ℕ × List DAGNode) × (ℕ × List ℕ) => List.range q.1.2.length) :=
      computable_list_range.comp (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.fst))
    have hg_e : Computable (fun x : ((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ =>
        match x.1.1.2.getD x.2 (Sum.inl 0) with
        | Sum.inl _ => []
        | Sum.inr (op, args) => [(op, args.map (fun a => x.1.2.2.getD a 0), x.1.2.2.getD x.2 0)]) := by
      have hnd := computable_list_getD (Computable.snd.comp (Computable.fst.comp Computable.fst)) Computable.snd (.const (Sum.inl 0))
      have hinr : Computable₂ (fun (x : ((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ) (ra : ℕ × List ℕ) =>
          [(ra.1, ra.2.map (fun a => x.1.2.2.getD a 0), x.1.2.2.getD x.2 0)]) := by
        have π_c : Computable (fun y : (((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ) × (ℕ × List ℕ) => y.1.1.2.2) :=
          Computable.snd.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))
        have hargs : Computable (fun y : (((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ) × (ℕ × List ℕ) =>
            y.2.2.map (fun a => y.1.1.2.2.getD a 0)) := by
          have hfa : Computable (fun y : (((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ) × (ℕ × List ℕ) => y.2.2) :=
            Computable.snd.comp Computable.snd
          have hga : Computable (fun z : ((((ℕ × List DAGNode) × (ℕ × List ℕ)) × ℕ) × (ℕ × List ℕ)) × ℕ =>
              z.1.1.1.2.2.getD z.2 0) :=
            computable_list_getD (π_c.comp Computable.fst) Computable.snd (.const 0)
          exact (computable_list_map hfa hga).of_eq fun _ => rfl
        have hres := computable_list_getD π_c (Computable.snd.comp Computable.fst) (.const 0)
        exact (Primrec.list_cons.to_comp.comp ((Computable.fst.comp Computable.snd).pair (hargs.pair hres)) (.const [])).to₂
      exact (computable_sum_casesOn hnd (Computable.const []).to₂ hinr).of_eq fun x => by
        cases x.1.1.2.getD x.2 (Sum.inl 0) <;> rfl
    exact (computable_list_flatMap hf_e hg_e).of_eq fun _ => rfl
  exact c_size.pair (c_tags.pair c_eqs)

/-- **Direction (→) of Question 3**: `Occ` in `ULift ℕ` alone implies `ComputablePred (DAGTermLE)`. -/
theorem dagTermLE_of_occ_nat {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar)
    (hOccNat : (closedFnLevelGood hE H F).Occ ⟨⟨ULift.{u} ℕ⟩, good_wo⟩) :
    ComputablePred (DAGTermLE hE H F) := by
  classical
  obtain ⟨occNat, hocc_comp, hocc_iff⟩ := ComputablePred.computable_iff.mp hOccNat
  have hocc_spec : ∀ p, occNat p = true ↔ (closedFnLevelGood hE H F).Occurs p ⟨⟨ULift.{u} ℕ⟩, good_wo⟩ := fun p =>
    (eq_iff_iff.mp (congrFun hocc_iff p)).symm
  let mergeNodes : DAGTerm × DAGTerm → ℕ × List DAGNode := fun q =>
    let r := max (maxVarNodes q.1.2) (maxVarNodes q.2.2)
    (r, (List.range r).map Sum.inl ++ sanitizeShift ar q.1.2 r ++ sanitizeShift ar q.2.2 (r + q.1.2.length))
  let dec : DAGTerm × DAGTerm → Bool := fun q =>
    if validDAGFuel ar q.1.2 (q.1.2.length + 1) q.1.1 && validDAGFuel ar q.2.2 (q.2.2.length + 1) q.2.1 then
      let rn := mergeNodes q
      let r := rn.1
      let allNodes := rn.2
      let m := allNodes.length
      let cands := ((List.range m).map (· + 1)).flatMap (fun k => (allMaps m k).map (fun π => (k, π)))
      match cands.find? (fun kπ => validMap r allNodes kπ.1 kπ.2 && occNat (patOfMap r allNodes kπ.1 kπ.2)) with
      | none => false
      | some (_, π) => decide (π.getD (r + q.1.1) 0 ≤ π.getD (r + q.1.2.length + q.2.1) 0)
    else false
  have hmerge_comp : Computable mergeNodes := by
    have hr : Computable (fun q : DAGTerm × DAGTerm => max (maxVarNodes q.1.2) (maxVarNodes q.2.2)) := by
      have hmax : Computable (fun p : ℕ × ℕ => if p.1 ≤ p.2 then p.2 else p.1) :=
        (Computable.cond (computable_nat_le Computable.fst Computable.snd) Computable.snd Computable.fst).of_eq fun p => by
          by_cases h : p.1 ≤ p.2 <;> simp [h]
      exact (hmax.comp ((maxVarNodes_computable.comp (Computable.snd.comp Computable.fst)).pair
        (maxVarNodes_computable.comp (Computable.snd.comp Computable.snd)))).of_eq fun q => by
          dsimp only; split_ifs with h
          · exact (max_eq_right h).symm
          · exact (max_eq_left (le_of_not_ge h)).symm
    have hvars : Computable (fun q : DAGTerm × DAGTerm => ((List.range (max (maxVarNodes q.1.2) (maxVarNodes q.2.2))).map Sum.inl : List DAGNode)) :=
      (computable_list_map (computable_list_range.comp hr) (computable_sum_inl.comp Computable.snd)).of_eq fun _ => rfl
    have hs1 : Computable (fun q : DAGTerm × DAGTerm => sanitizeShift ar q.1.2 (max (maxVarNodes q.1.2) (maxVarNodes q.2.2))) :=
      (sanitizeShift_computable ar).comp ((Computable.snd.comp Computable.fst).pair hr)
    have hs2 : Computable (fun q : DAGTerm × DAGTerm => sanitizeShift ar q.2.2 (max (maxVarNodes q.1.2) (maxVarNodes q.2.2) + q.1.2.length)) :=
      (sanitizeShift_computable ar).comp ((Computable.snd.comp Computable.snd).pair
        (Primrec.nat_add.to_comp.comp hr (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.fst))))
    exact hr.pair (Primrec.list_append.to_comp.comp (Primrec.list_append.to_comp.comp hvars hs1) hs2)
  have hdec_comp : Computable dec := by
    have hval1 : Computable (fun q : DAGTerm × DAGTerm => validDAGFuel ar q.1.2 (q.1.2.length + 1) q.1.1) :=
      (validDAGFuel_computable ar).comp
        ((Computable.snd.comp Computable.fst).pair
          ((Primrec.succ.to_comp.comp (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.fst))).pair
            (Computable.fst.comp Computable.fst)))
    have hval2 : Computable (fun q : DAGTerm × DAGTerm => validDAGFuel ar q.2.2 (q.2.2.length + 1) q.2.1) :=
      (validDAGFuel_computable ar).comp
        ((Computable.snd.comp Computable.snd).pair
          ((Primrec.succ.to_comp.comp (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))).pair
            (Computable.fst.comp Computable.snd)))
    have hcands : Computable (fun q : DAGTerm × DAGTerm =>
        let m := (mergeNodes q).2.length
        ((List.range m).map (· + 1)).flatMap (fun k => (allMaps m k).map (fun π => (k, π)))) := by
      have hm : Computable (fun q : DAGTerm × DAGTerm => (mergeNodes q).2.length) :=
        Primrec.list_length.to_comp.comp (Computable.snd.comp hmerge_comp)
      have hks : Computable (fun q : DAGTerm × DAGTerm => (List.range (mergeNodes q).2.length).map (· + 1)) :=
        (computable_list_map (computable_list_range.comp hm) (Primrec.succ.to_comp.comp Computable.snd)).of_eq fun _ => rfl
      have hinner : Computable (fun x : (DAGTerm × DAGTerm) × ℕ =>
          (allMaps (mergeNodes x.1).2.length x.2).map (fun π => (x.2, π))) := by
        have hfm : Computable (fun x : (DAGTerm × DAGTerm) × ℕ => allMaps (mergeNodes x.1).2.length x.2) :=
          allMaps_computable.comp ((hm.comp Computable.fst).pair Computable.snd)
        have hgm : Computable (fun y : ((DAGTerm × DAGTerm) × ℕ) × List ℕ => (y.1.2, y.2)) :=
          (Computable.snd.comp Computable.fst).pair Computable.snd
        exact (computable_list_map hfm hgm).of_eq fun _ => rfl
      exact (computable_list_flatMap hks hinner).of_eq fun _ => rfl
    have hfind : Computable (fun q : DAGTerm × DAGTerm =>
        (((List.range (mergeNodes q).2.length).map (· + 1)).flatMap (fun k => (allMaps (mergeNodes q).2.length k).map (fun π => (k, π)))).find?
          (fun kπ => validMap (mergeNodes q).1 (mergeNodes q).2 kπ.1 kπ.2 && occNat (patOfMap (mergeNodes q).1 (mergeNodes q).2 kπ.1 kπ.2))) := by
      have hp : Computable (fun x : (DAGTerm × DAGTerm) × (ℕ × List ℕ) =>
          validMap (mergeNodes x.1).1 (mergeNodes x.1).2 x.2.1 x.2.2 &&
            occNat (patOfMap (mergeNodes x.1).1 (mergeNodes x.1).2 x.2.1 x.2.2)) := by
        have hrn : Computable (fun x : (DAGTerm × DAGTerm) × (ℕ × List ℕ) => mergeNodes x.1) :=
          hmerge_comp.comp Computable.fst
        exact computable_and_bool
          (validMap_computable.comp (hrn.pair Computable.snd))
          (hocc_comp.comp (patOfMap_computable.comp (hrn.pair Computable.snd)))
      exact (computable_list_find? hcands hp).of_eq fun _ => rfl
    have hres : Computable (fun q : DAGTerm × DAGTerm =>
        match (((List.range (mergeNodes q).2.length).map (· + 1)).flatMap (fun k => (allMaps (mergeNodes q).2.length k).map (fun π => (k, π)))).find?
          (fun kπ => validMap (mergeNodes q).1 (mergeNodes q).2 kπ.1 kπ.2 && occNat (patOfMap (mergeNodes q).1 (mergeNodes q).2 kπ.1 kπ.2)) with
        | none => false
        | some (_, π) => decide (π.getD ((mergeNodes q).1 + q.1.1) 0 ≤ π.getD ((mergeNodes q).1 + q.1.2.length + q.2.1) 0)) := by
      have hsome : Computable₂ (fun (q : DAGTerm × DAGTerm) (kπ : ℕ × List ℕ) =>
          decide (kπ.2.getD ((mergeNodes q).1 + q.1.1) 0 ≤ kπ.2.getD ((mergeNodes q).1 + q.1.2.length + q.2.1) 0)) := by
        have g1 := computable_list_getD (Computable.snd.comp Computable.snd)
          (Primrec.nat_add.to_comp.comp (Computable.fst.comp (hmerge_comp.comp Computable.fst))
            (Computable.fst.comp (Computable.fst.comp Computable.fst))) (.const 0)
        have g2 := computable_list_getD (Computable.snd.comp Computable.snd)
          (Primrec.nat_add.to_comp.comp
            (Primrec.nat_add.to_comp.comp (Computable.fst.comp (hmerge_comp.comp Computable.fst))
              (Primrec.list_length.to_comp.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))))
            (Computable.fst.comp (Computable.snd.comp Computable.fst))) (.const 0)
        exact (computable_nat_le g1 g2).to₂
      exact (Computable.option_casesOn hfind (.const false) hsome).of_eq fun q => by
        cases h : (((List.range (mergeNodes q).2.length).map (· + 1)).flatMap (fun k => (allMaps (mergeNodes q).2.length k).map (fun π => (k, π)))).find?
          (fun kπ => validMap (mergeNodes q).1 (mergeNodes q).2 kπ.1 kπ.2 && occNat (patOfMap (mergeNodes q).1 (mergeNodes q).2 kπ.1 kπ.2)) <;> rfl
    exact (Computable.cond (Primrec.and.to_comp.comp hval1 hval2) hres (.const false)).of_eq fun q => by
      dsimp only [dec]
      cases validDAGFuel ar q.1.2 (q.1.2.length + 1) q.1.1 && validDAGFuel ar q.2.2 (q.2.2.length + 1) q.2.1 <;> rfl
  refine computablePred_of hdec_comp fun q => ?_
  rcases q with ⟨d1, d2⟩
  dsimp only [dec]
  by_cases hvalid : validDAGFuel ar d1.2 (d1.2.length + 1) d1.1 && validDAGFuel ar d2.2 (d2.2.length + 1) d2.1 = true
  · rw [if_pos hvalid]
    simp only [Bool.and_eq_true, validDAGFuel_eq_isSome, Option.isSome_iff_exists] at hvalid
    obtain ⟨⟨t1, ht1⟩, ⟨t2, ht2⟩⟩ := hvalid
    set rn := mergeNodes (d1, d2)
    set r := rn.1
    set allNodes := rn.2
    set m := allNodes.length
    have hr_pos : 0 < r := lt_of_lt_of_le (maxVarNodes_pos d1.2) (le_max_left _ _)
    have hm_eq : m = r + d1.2.length + d2.2.length := by
      simp [m, allNodes, rn, mergeNodes, sanitizeShift_length, Nat.add_assoc]
    have hm_pos : 0 < m := by omega
    -- Helper: every node `u < m` in `allNodes` decodes in `m + 1` steps to a valid `FTerm ar ℕ` with `varsLt r`.
    have hshift1 : ∀ fuel u t, fuel ≤ d1.2.length + 1 → dagToFTerm ar d1.2 fuel u = some t →
        dagToFTerm ar allNodes fuel (r + u) = some t ∧ t.varsLt r := by
      intro fuel
      induction fuel with
      | zero => intro u t _ h; simp [dagToFTerm] at h
      | succ f ih =>
        intro u t hf h
        have hu_lt : u < d1.2.length := by
          unfold dagToFTerm at h
          by_contra hge
          rw [List.getElem?_eq_none (not_lt.mp hge)] at h; cases h
        have hval_u : validDAGFuel ar d1.2 (d1.2.length + 1) u = true := by
          rw [validDAGFuel_eq_isSome]
          have := dagToFTerm_mono ar d1.2 hf h
          simp [this]
        have hget_all : allNodes[r + u]? = some (match d1.2.getD u (Sum.inl 0) with
            | Sum.inl v => Sum.inl v
            | Sum.inr (op, args) => Sum.inr (op, args.map (· + r))) := by
          have h1 : r + u < ((List.range r).map Sum.inl ++ sanitizeShift ar d1.2 r).length := by
            simp [sanitizeShift_length]; omega
          have h2 : r ≤ r + u := Nat.le_add_right r u
          simp only [allNodes, rn, mergeNodes]
          rw [List.getElem?_append_left h1, List.getElem?_append_right (by simp; omega)]
          simp only [List.length_map, List.length_range, Nat.add_sub_cancel_left]
          unfold sanitizeShift
          rw [List.getElem?_map, List.getElem?_range hu_lt, Option.map_some, if_pos hval_u]
        unfold dagToFTerm at h ⊢
        rw [List.getElem?_eq_getElem hu_lt] at h
        rw [hget_all]
        have hgetD : d1.2.getD u (Sum.inl 0) = d1.2[u] := by
          simp [List.getD_eq_getElem?_getD, hu_lt]
        rw [hgetD]
        cases hnd : d1.2[u] with
        | inl v =>
          rw [hnd] at h; cases h
          refine ⟨rfl, ?_⟩
          have hv : Sum.inl v ∈ d1.2 := hnd ▸ List.getElem_mem hu_lt
          exact lt_of_lt_of_le (maxVarNodes_gt hv) (le_max_left _ _)
        | inr ra =>
          rcases ra with ⟨op, args⟩
          rw [hnd] at h
          dsimp only at h ⊢
          split_ifs at h with hop hlen_a
          simp only [hop, List.length_map, hlen_a, ↓reduceDIte, Option.map_eq_some_iff] at h ⊢
          obtain ⟨g, hg, rfl⟩ := h
          have hchild := fun k => ih (args.getD k.1 0) (g k) (by omega) ((seqFin_eq_some_iff).mp hg k)
          refine ⟨⟨g, (seqFin_eq_some_iff).mpr fun k => ?_, rfl⟩, fun k => (hchild k).2⟩
          have hk : k.1 < args.length := hlen_a.symm ▸ k.2
          have harg_eq : (args.map (· + r)).getD k.1 0 = r + args.getD k.1 0 := by
            simp [List.getD_eq_getElem?_getD, hk, Nat.add_comm]
          rw [harg_eq]
          exact (hchild k).1
    have hshift2 : ∀ fuel u t, fuel ≤ d2.2.length + 1 → dagToFTerm ar d2.2 fuel u = some t →
        dagToFTerm ar allNodes fuel (r + d1.2.length + u) = some t ∧ t.varsLt r := by
      intro fuel
      induction fuel with
      | zero => intro u t _ h; simp [dagToFTerm] at h
      | succ f ih =>
        intro u t hf h
        have hu_lt : u < d2.2.length := by
          unfold dagToFTerm at h
          by_contra hge
          rw [List.getElem?_eq_none (not_lt.mp hge)] at h; cases h
        have hval_u : validDAGFuel ar d2.2 (d2.2.length + 1) u = true := by
          rw [validDAGFuel_eq_isSome]
          have := dagToFTerm_mono ar d2.2 hf h
          simp [this]
        have hget_all : allNodes[r + d1.2.length + u]? = some (match d2.2.getD u (Sum.inl 0) with
            | Sum.inl v => Sum.inl v
            | Sum.inr (op, args) => Sum.inr (op, args.map (· + (r + d1.2.length)))) := by
          simp only [allNodes, rn, mergeNodes]
          rw [List.getElem?_append_right (by simp [sanitizeShift_length]; omega)]
          simp only [List.length_append, List.length_map, List.length_range, sanitizeShift_length, Nat.add_sub_cancel_left]
          unfold sanitizeShift
          rw [List.getElem?_map, List.getElem?_range hu_lt, Option.map_some, if_pos hval_u]
        unfold dagToFTerm at h ⊢
        rw [List.getElem?_eq_getElem hu_lt] at h
        rw [hget_all]
        have hgetD : d2.2.getD u (Sum.inl 0) = d2.2[u] := by
          simp [List.getD_eq_getElem?_getD, hu_lt]
        rw [hgetD]
        cases hnd : d2.2[u] with
        | inl v =>
          rw [hnd] at h; cases h
          refine ⟨rfl, ?_⟩
          have hv : Sum.inl v ∈ d2.2 := hnd ▸ List.getElem_mem hu_lt
          exact lt_of_lt_of_le (maxVarNodes_gt hv) (le_max_right _ _)
        | inr ra =>
          rcases ra with ⟨op, args⟩
          rw [hnd] at h
          dsimp only at h ⊢
          split_ifs at h with hop hlen_a
          simp only [hop, List.length_map, hlen_a, ↓reduceDIte, Option.map_eq_some_iff] at h ⊢
          obtain ⟨g, hg, rfl⟩ := h
          have hchild := fun k => ih (args.getD k.1 0) (g k) (by omega) ((seqFin_eq_some_iff).mp hg k)
          refine ⟨⟨g, (seqFin_eq_some_iff).mpr fun k => ?_, rfl⟩, fun k => (hchild k).2⟩
          have hk : k.1 < args.length := hlen_a.symm ▸ k.2
          have harg_eq : (args.map (· + (r + d1.2.length))).getD k.1 0 = r + d1.2.length + args.getD k.1 0 := by
            simp [List.getD_eq_getElem?_getD, hk, Nat.add_comm]
          rw [harg_eq]
          exact (hchild k).1
    have hall_valid : ∀ u < m, ∃ t : FTerm ar ℕ, t.varsLt r ∧ dagToFTerm ar allNodes (m + 1) u = some t := by
      intro u hu
      by_cases h1 : u < r
      · refine ⟨.var u, h1, ?_⟩
        unfold dagToFTerm
        have hget : allNodes[u]? = some (Sum.inl u) := by
          simp only [allNodes, rn, mergeNodes]
          rw [List.getElem?_append_left (by simp [sanitizeShift_length]; omega),
              List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range h1]
          rfl
        rw [hget]
      · by_cases h2 : u < r + d1.2.length
        · let u' := u - r
          have hu' : u' < d1.2.length := by omega
          have hu_eq : r + u' = u := by omega
          by_cases hvu : validDAGFuel ar d1.2 (d1.2.length + 1) u' = true
          · rw [validDAGFuel_eq_isSome, Option.isSome_iff_exists] at hvu
            obtain ⟨t, ht⟩ := hvu
            obtain ⟨hdec, hlt⟩ := hshift1 (d1.2.length + 1) u' t le_rfl ht
            rw [hu_eq] at hdec
            exact ⟨t, hlt, dagToFTerm_mono ar allNodes (by omega) hdec⟩
          · refine ⟨.var 0, hr_pos, ?_⟩
            unfold dagToFTerm
            have hget : allNodes[u]? = some (Sum.inl 0) := by
              simp only [allNodes, rn, mergeNodes]
              rw [List.getElem?_append_left (by simp [sanitizeShift_length]; omega),
                  List.getElem?_append_right (by simp; omega)]
              simp only [List.length_map, List.length_range]
              unfold sanitizeShift
              rw [List.getElem?_map, List.getElem?_range hu', Option.map_some, if_neg hvu]
            rw [hget]
        · let u' := u - (r + d1.2.length)
          have hu' : u' < d2.2.length := by omega
          have hu_eq : r + d1.2.length + u' = u := by omega
          by_cases hvu : validDAGFuel ar d2.2 (d2.2.length + 1) u' = true
          · rw [validDAGFuel_eq_isSome, Option.isSome_iff_exists] at hvu
            obtain ⟨t, ht⟩ := hvu
            obtain ⟨hdec, hlt⟩ := hshift2 (d2.2.length + 1) u' t le_rfl ht
            rw [hu_eq] at hdec
            exact ⟨t, hlt, dagToFTerm_mono ar allNodes (by omega) hdec⟩
          · refine ⟨.var 0, hr_pos, ?_⟩
            unfold dagToFTerm
            have hget : allNodes[u]? = some (Sum.inl 0) := by
              simp only [allNodes, rn, mergeNodes]
              rw [List.getElem?_append_right (by simp [sanitizeShift_length]; omega)]
              simp only [List.length_append, List.length_map, List.length_range, sanitizeShift_length]
              unfold sanitizeShift
              rw [List.getElem?_map, List.getElem?_range hu', Option.map_some, if_neg hvu]
            rw [hget]
    choose tmAll htmAll_lt htmAll_dec using fun u : Fin m => hall_valid u.1 u.2
    -- Key soundness: for ANY valid `(k, π)` whose pattern `patOfMap` occurs in `ULift ℕ`,
    -- `π` reflects `TermLE` on all nodes of `allNodes`!
    have hsound : ∀ k π, (k, π) ∈ ((List.range m).map (· + 1)).flatMap (fun k => (allMaps m k).map (fun π => (k, π))) →
        validMap r allNodes k π = true → occNat (patOfMap r allNodes k π) = true →
        (π.getD (r + d1.1) 0 ≤ π.getD (r + d1.2.length + d2.1) 0 ↔ TermLE hE H F t1 t2) := by
      intro k π hmem hvm hocc
      simp only [List.mem_flatMap, List.mem_map, List.mem_range] at hmem
      obtain ⟨k', hk', hk_eq, π', hπ'_mem, heq⟩ := hmem
      cases heq
      obtain ⟨hπ_len, hπ_lt⟩ := (mem_allMaps_iff (m := m)).mp hπ'_mem
      have hπ_get_lt : ∀ u < m, π.getD u 0 < k := fun u hu => by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some]
        exact hπ_lt _ (List.getElem_mem (by omega))
      obtain ⟨d, hcl, hd⟩ := (hocc_spec _).mp hocc
      unfold validMap at hvm
      simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, List.any_eq_true, beq_iff_eq] at hvm
      obtain ⟨⟨hπ_mono_v, hπ_surj⟩, hπ_var⟩ := hvm
      have hpt_v : ∀ v : Fin r, ∃ i : ULift.{u} ℕ, (d ⟨π.getD v.1 0, hπ_get_lt v.1 (by omega)⟩).1 = kpt hE H i := by
        intro v
        have htag : (patOfMap r allNodes k π).2.1.getD (π.getD v.1 0) none = some true := by
          unfold patOfMap
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (hπ_get_lt v.1 (by omega)), Option.map_some, Option.getD_some]
          rw [if_pos]
          simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
          exact ⟨v.1, v.2, rfl⟩
        have := hd.2.1 ⟨π.getD v.1 0, hπ_get_lt v.1 (by omega)⟩
        rw [htag] at this
        exact this
      choose σ hσ_eq using hpt_v
      have hσ_mono : StrictMono σ := by
        intro a b hab
        have hlt_π : π.getD a.1 0 < π.getD b.1 0 := by
          suffices ∀ n (hn : a.1 + n < r), n > 0 → π.getD a.1 0 < π.getD (a.1 + n) 0 by
            have := this (b.1 - a.1) (by omega) (by omega)
            rwa [show a.1 + (b.1 - a.1) = b.1 by omega] at this
          intro n
          induction n with
          | zero => intro _ h0; omega
          | succ n ih =>
            intro hn _
            by_cases h0 : n = 0
            · subst h0; exact hπ_mono_v a.1 (by omega)
            · exact lt_trans (ih (by omega) (by omega)) (hπ_mono_v (a.1 + n) (by omega))
        have hlt_d := hd.1 (show (⟨π.getD a.1 0, hπ_get_lt a.1 (by omega)⟩ : Fin k) < ⟨π.getD b.1 0, hπ_get_lt b.1 (by omega)⟩ from hlt_π)
        rw [hσ_eq a, hσ_eq b] at hlt_d
        exact (kpt_mono hE H).lt_iff_lt.mp hlt_d
      -- By induction on `fuel`, for every `u < m`, `d (π[u]) = evalF (tmAll u .map σ)`!
      have heval_all : ∀ fuel (u : Fin m) (t : FTerm ar ℕ) (ht : t.varsLt r),
          dagToFTerm ar allNodes fuel u.1 = some t →
          (d ⟨π.getD u.1 0, hπ_get_lt u.1 u.2⟩).1 = evalF hE H F (ULift.{u} ℕ) ((t.toFin ht).map σ) := by
        intro fuel
        induction fuel with
        | zero => intro u t _ h; simp [dagToFTerm] at h
        | succ f ih =>
          intro u t ht h
          unfold dagToFTerm at h
          rw [List.getElem?_eq_getElem u.2] at h
          have hgetD : allNodes.getD u.1 (Sum.inl 0) = allNodes[u.1] := by
            simp [List.getD_eq_getElem?_getD, u.2]
          cases hnd : allNodes[u.1] with
          | inl v =>
            rw [hnd] at h; cases h
            have hvu := hπ_var u.1 u.2
            rw [hgetD, hnd] at hvu
            have heq_idx : (⟨π.getD u.1 0, hπ_get_lt u.1 u.2⟩ : Fin k) = ⟨π.getD v 0, hπ_get_lt v (by omega)⟩ :=
              Fin.ext hvu
            rw [heq_idx]
            exact hσ_eq ⟨v, ht⟩
          | inr ra =>
            rcases ra with ⟨op, args⟩
            rw [hnd] at h
            dsimp only at h
            split_ifs at h with hop hlen_a
            simp only [Option.map_eq_some_iff] at h
            obtain ⟨g, hg, rfl⟩ := h
            have he_mem : (op, args.map (fun a => π.getD a 0), π.getD u.1 0) ∈ (patOfMap r allNodes k π).2.2 := by
              unfold patOfMap
              simp only [List.mem_flatMap, List.mem_range]
              refine ⟨u.1, u.2, ?_⟩
              rw [hgetD, hnd]; simp
            obtain ⟨_, _, hargs_lt, _, heq_op⟩ := hd.2.2 _ he_mem
            change (d ⟨π.getD u.1 0, hπ_get_lt u.1 u.2⟩).1 =
              opF hE H F (ULift.{u} ℕ) ⟨op, hop⟩ (fun j => evalF hE H F (ULift.{u} ℕ) (((g j).toFin (ht j)).map σ))
            rw [← heq_op]
            congr 1; funext j
            have hgj := (seqFin_eq_some_iff).mp hg j
            have harg_lt_m : args.getD j.1 0 < m := by
              cases f with
              | zero => simp [dagToFTerm] at hgj
              | succ f' =>
                unfold dagToFTerm at hgj
                by_contra hge
                rw [List.getElem?_eq_none (not_lt.mp hge)] at hgj; cases hgj
            have harg_map : (args.map (fun a => π.getD a 0)).getD j.1 0 = π.getD (args.getD j.1 0) 0 := by
              have hj : j.1 < args.length := hlen_a.symm ▸ j.2
              simp [List.getD_eq_getElem?_getD, hj]
            have hidx_eq : (⟨(args.map (fun a => π.getD a 0)).getD j.1 0, hargs_lt j⟩ : Fin k) =
                ⟨π.getD (args.getD j.1 0) 0, hπ_get_lt _ harg_lt_m⟩ := Fin.ext harg_map
            rw [hidx_eq]
            exact ih ⟨args.getD j.1 0, harg_lt_m⟩ (g j) (ht j) hgj
      have hd1_lt : d1.1 < d1.2.length := by
        unfold dagToFTerm at ht1
        by_contra hge
        rw [List.getElem?_eq_none (not_lt.mp hge)] at ht1; cases ht1
      have hd2_lt : d2.1 < d2.2.length := by
        unfold dagToFTerm at ht2
        by_contra hge
        rw [List.getElem?_eq_none (not_lt.mp hge)] at ht2; cases ht2
      obtain ⟨hdec1, hlt1⟩ := hshift1 (d1.2.length + 1) d1.1 t1 le_rfl ht1
      obtain ⟨hdec2, hlt2⟩ := hshift2 (d2.2.length + 1) d2.1 t2 le_rfl ht2
      have hu1 : r + d1.1 < m := by omega
      have hu2 : r + d1.2.length + d2.1 < m := by omega
      have hev1 := heval_all (d1.2.length + 1) ⟨r + d1.1, hu1⟩ t1 hlt1 hdec1
      have hev2 := heval_all (d2.2.length + 1) ⟨r + d1.2.length + d2.1, hu2⟩ t2 hlt2 hdec2
      rw [← evalF_le_iff_termLE_varsLt hE H F hσ_mono hlt1 hlt2, ← hev1, ← hev2]
      exact (hd.1.le_iff_le (a := ⟨π.getD (r + d1.1) 0, hπ_get_lt _ hu1⟩) (b := ⟨π.getD (r + d1.2.length + d2.1) 0, hπ_get_lt _ hu2⟩)).symm
    -- Existence: there ALWAYS exists a valid `(k, π)` in `cands` whose pattern `patOfMap` occurs in `ULift ℕ`!
    have hexists : ∃ kπ ∈ ((List.range m).map (· + 1)).flatMap (fun k => (allMaps m k).map (fun π => (k, π))),
        (validMap r allNodes kπ.1 kπ.2 && occNat (patOfMap r allNodes kπ.1 kπ.2)) = true := by
      let val : Fin m → KI hE H (ULift.{u} ℕ) :=
        fun u => evalF hE H F (ULift.{u} ℕ) ((tmAll u).map ULift.up)
      let S : Finset (KI hE H (ULift.{u} ℕ)) := Finset.univ.image val
      let k : ℕ := S.card
      have hk_pos : 0 < k := Finset.card_pos.mpr ⟨val ⟨0, hm_pos⟩, Finset.mem_image_of_mem val (Finset.mem_univ _)⟩
      have hk_le : k ≤ m := (Finset.card_image_le).trans (by simp)
      let e : Fin k ↪o KI hE H (ULift.{u} ℕ) := S.orderEmbOfFin rfl
      have hsurj : ∀ u : Fin m, ∃ j : Fin k, e j = val u := fun u => by
        have : val u ∈ Set.range e := by rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem val (Finset.mem_univ u)
        exact this
      choose idx hidx using hsurj
      let π : List ℕ := List.ofFn (fun u : Fin m => (idx u).1)
      have hπ_get : ∀ u : Fin m, π.getD u.1 0 = (idx u).1 := fun u => by
        simp [π, List.getD_eq_getElem?_getD, u.2]
      have hπ_mem : (k, π) ∈ ((List.range m).map (· + 1)).flatMap (fun k => (allMaps m k).map (fun π => (k, π))) := by
        simp only [List.mem_flatMap, List.mem_map, List.mem_range]
        refine ⟨k - 1, by omega, by omega, π, (mem_allMaps_iff (m := m)).mpr ⟨by simp [π], fun x hx => ?_⟩, rfl⟩
        simp only [π, List.mem_ofFn] at hx
        obtain ⟨u, rfl⟩ := hx
        exact (idx u).2
      have hval_var : ∀ v (hv : v < r), val ⟨v, by omega⟩ = kpt hE H (ULift.up v) := by
        intro v hv
        have hget : allNodes[v]? = some (Sum.inl v) := by
          simp only [allNodes, rn, mergeNodes]
          rw [List.getElem?_append_left (by simp [sanitizeShift_length]; omega),
              List.getElem?_append_left (by simp; omega), List.getElem?_map, List.getElem?_range hv]
          rfl
        have hdec := htmAll_dec ⟨v, by omega⟩
        unfold dagToFTerm at hdec
        rw [hget] at hdec
        have heq := Option.some.inj hdec
        simp [val, ← heq, evalF]
      have hvm : validMap r allNodes k π = true := by
        unfold validMap
        simp only [Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
        refine ⟨⟨fun v hv => ?_, fun j hj => ?_⟩, fun u hu => ?_⟩
        · rw [hπ_get ⟨v, by omega⟩, hπ_get ⟨v + 1, by omega⟩]
          have hlt : val ⟨v, by omega⟩ < val ⟨v + 1, by omega⟩ := by
            rw [hval_var v (by omega), hval_var (v + 1) (by omega)]
            exact kpt_mono hE H (Nat.lt_succ_self v)
          rw [← hidx ⟨v, by omega⟩, ← hidx ⟨v + 1, by omega⟩] at hlt
          exact e.strictMono.lt_iff_lt.mp hlt
        · have hj_mem : e ⟨j, hj⟩ ∈ S := S.orderEmbOfFin_mem rfl ⟨j, hj⟩
          simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hj_mem
          obtain ⟨u, hu⟩ := hj_mem
          refine ⟨j, ?_, rfl⟩
          rw [← hidx u] at hu
          have := e.injective hu
          simp only [π, List.mem_ofFn]
          exact ⟨u, congrArg Fin.val this⟩
        · have hgetD : allNodes.getD u (Sum.inl 0) = allNodes[u] := by
            simp [List.getD_eq_getElem?_getD, hu]
          rw [hgetD]
          cases hnd : allNodes[u] with
          | inr _ => trivial
          | inl v =>
            have hdec := htmAll_dec ⟨u, hu⟩
            unfold dagToFTerm at hdec
            rw [List.getElem?_eq_getElem hu, hnd] at hdec
            have heq := Option.some.inj hdec
            have hv : v < r := by
              have := htmAll_lt ⟨u, hu⟩
              rw [← heq] at this; exact this
            rw [hπ_get ⟨u, hu⟩, hπ_get ⟨v, by omega⟩]
            have hval_eq : val ⟨u, hu⟩ = val ⟨v, by omega⟩ := by
              rw [hval_var v hv]
              simp [val, ← heq, evalF]
            rw [← hidx ⟨u, hu⟩, ← hidx ⟨v, by omega⟩] at hval_eq
            exact congrArg Fin.val (e.injective hval_eq)
      -- Show `patOfMap r allNodes k π` is closed (`IsClosed ar p`) and `e` is a `Copy` in `ULift ℕ`!
      let p := patOfMap r allNodes k π
      have hcopy : FnCopy hE H F p (ULift.{u} ℕ) e := by
        refine ⟨e.strictMono, fun j => ?_, fun eq heq => ?_⟩
        · unfold p patOfMap
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2, Option.map_some, Option.getD_some]
          split_ifs with h
          · simp only [List.any_eq_true, List.mem_range, beq_iff_eq] at h
            obtain ⟨v, hv, hv_eq⟩ := h
            rw [hπ_get ⟨v, by omega⟩] at hv_eq
            have hj_eq : j = idx ⟨v, by omega⟩ := Fin.ext hv_eq.symm
            rw [hj_eq, hidx ⟨v, by omega⟩, hval_var v hv]
            exact ⟨ULift.up v, rfl⟩
          · trivial
        · simp only [p, patOfMap, List.mem_flatMap, List.mem_range] at heq
          obtain ⟨u, hu, he_u⟩ := heq
          have hgetD : allNodes.getD u (Sum.inl 0) = allNodes[u] := by
            simp [List.getD_eq_getElem?_getD, hu]
          rw [hgetD] at he_u
          cases hnd : allNodes[u] with
          | inl _ => rw [hnd] at he_u; simp at he_u
          | inr ra =>
            rcases ra with ⟨op, args⟩
            rw [hnd] at he_u
            simp only [List.mem_singleton] at he_u
            subst he_u
            have hdec := htmAll_dec ⟨u, hu⟩
            unfold dagToFTerm at hdec
            rw [List.getElem?_eq_getElem hu, hnd] at hdec
            dsimp only at hdec
            split_ifs at hdec with hop hlen_a
            simp only [Option.map_eq_some_iff] at hdec
            obtain ⟨g, hg, htm_eq⟩ := hdec
            have harg_lt_m : ∀ l : Fin (ar.get ⟨op, hop⟩), args.getD l.1 0 < m := fun l => by
              have hgl := (seqFin_eq_some_iff).mp hg l
              unfold dagToFTerm at hgl
              by_contra hge
              rw [List.getElem?_eq_none (not_lt.mp hge)] at hgl; cases hgl
            have hargs_lt_k : ∀ l : Fin (ar.get ⟨op, hop⟩), (args.map (fun a => π.getD a 0)).getD l.1 0 < k := fun l => by
              have hl : l.1 < args.length := hlen_a.symm ▸ l.2
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
              have hlt_m : args[l.1] < m := by simpa [List.getD_eq_getElem?_getD, hl] using harg_lt_m l
              rw [hπ_get ⟨args[l.1], hlt_m⟩]
              exact (idx ⟨args[l.1], hlt_m⟩).2
            refine ⟨hop, by simp [hlen_a], hargs_lt_k, by rw [hπ_get ⟨u, hu⟩]; exact (idx ⟨u, hu⟩).2, ?_⟩
            have he_res : e ⟨π.getD u 0, by rw [hπ_get ⟨u, hu⟩]; exact (idx ⟨u, hu⟩).2⟩ = val ⟨u, hu⟩ := by
              have : (⟨π.getD u 0, by rw [hπ_get ⟨u, hu⟩]; exact (idx ⟨u, hu⟩).2⟩ : Fin k) = idx ⟨u, hu⟩ := Fin.ext (hπ_get ⟨u, hu⟩)
              rw [this, hidx ⟨u, hu⟩]
            rw [he_res]
            simp only [val, ← htm_eq, FTerm.map, evalF]
            congr 1; funext l
            have hl : l.1 < args.length := hlen_a.symm ▸ l.2
            have hlt_m : args.getD l.1 0 < m := harg_lt_m l
            have harg_eq : (args.map (fun a => π.getD a 0)).getD l.1 0 = (idx ⟨args.getD l.1 0, hlt_m⟩).1 := by
              simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hl, Option.map_some, Option.getD_some]
              exact hπ_get ⟨args[l.1], by simpa [List.getD_eq_getElem?_getD, hl] using hlt_m⟩
            have hfin_eq : (⟨(args.map (fun a => π.getD a 0)).getD l.1 0, hargs_lt_k l⟩ : Fin k) = idx ⟨args.getD l.1 0, hlt_m⟩ :=
              Fin.ext harg_eq
            rw [hfin_eq, hidx ⟨args.getD l.1 0, hlt_m⟩]
            have hgl := (seqFin_eq_some_iff).mp hg l
            have hdec_arg := htmAll_dec ⟨args.getD l.1 0, hlt_m⟩
            have hgl' := dagToFTerm_mono ar allNodes (Nat.le_succ m) hgl
            have hgeq : g l = tmAll ⟨args.getD l.1 0, hlt_m⟩ := Option.some.inj (hgl'.symm.trans hdec_arg)
            simp [val, hgeq]
      have hcl : IsClosed ar p := by
        -- Pigeonhole on `stepAssign`: every `j < k` is resolved in `≤ k` steps!
        unfold IsClosed resolvePat
        have hwf : wfPat ar p = true := by
          unfold wfPat
          rw [List.all_eq_true]
          intro eq heq
          obtain ⟨hop, hlen_e, hargs_lt, hres_lt, _⟩ := hcopy.2.2 eq heq
          unfold wfEq
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
          refine ⟨⟨⟨hop, ?_⟩, fun a ha => ?_⟩, hres_lt⟩
          · rw [hlen_e]; simp [List.getD_eq_getElem?_getD, hop]
          · obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem ha
            have hl' : l < ar.get ⟨eq.1, hop⟩ := hlen_e ▸ hl
            simpa [List.getD_eq_getElem?_getD, hl] using hargs_lt ⟨l, hl'⟩
        rw [hwf, if_pos rfl]
        -- Show `((stepAssign p.2.2)^[k] (initAssign p)).all Option.isSome = true`
        -- Every `j < k` is `π[u]` for some `u < m`, and by induction on `fuel` in `dagToFTerm`, `π[u]` is resolved in `stepAssign^[t]` once fixed point is reached;
        -- by pigeonhole on `S_t ⊆ Fin k`, fixed point is reached by step `k`!
        let Sset : ℕ → Finset (Fin k) := fun t =>
          Finset.univ.filter (fun j : Fin k => (((stepAssign p.2.2)^[t] (initAssign p)).getD j.1 none).isSome)
        have hS_mono : ∀ t, Sset t ⊆ Sset (t + 1) := by
          intro t j hj
          simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hj ⊢
          obtain ⟨nd, hnd⟩ := hj
          exact ⟨nd, iter_stepAssign_mono p (Nat.le_succ t) j.2 hnd⟩
        have hfix_full : ∀ t, Sset (t + 1) = Sset t → Sset t = Finset.univ := by
          intro t hfix
          -- Every `u < m` has `idx u ∈ Sset t` by induction on `fuel`!
          have hall_in : ∀ fuel (u : Fin m) (tm : FTerm ar ℕ),
              dagToFTerm ar allNodes fuel u.1 = some tm → idx u ∈ Sset t := by
            intro fuel
            induction fuel with
            | zero => intro u tm h; simp [dagToFTerm] at h
            | succ f ih =>
              intro u tm h
              unfold dagToFTerm at h
              rw [List.getElem?_eq_getElem u.2] at h
              have hgetD : allNodes.getD u.1 (Sum.inl 0) = allNodes[u.1] := by
                simp [List.getD_eq_getElem?_getD, u.2]
              cases hnd : allNodes[u.1] with
              | inl v =>
                rw [hnd] at h; cases h
                have hv : v < r := by
                  have := htmAll_lt u
                  have h1 := Option.some.inj ((dagToFTerm_mono ar allNodes (by omega) (by unfold dagToFTerm; rw [List.getElem?_eq_getElem u.2, hnd])).symm.trans (htmAll_dec u))
                  -- Actually, `allNodes[u] = Sum.inl v` implies `v < r` from `hvm`? Wait: `tmAll u = .var v`, so `htmAll_lt u : v < r`!
                  exact (by
                    have hdec_u := htmAll_dec u
                    unfold dagToFTerm at hdec_u
                    rw [List.getElem?_eq_getElem u.2, hnd] at hdec_u
                    have : tmAll u = .var v := (Option.some.inj hdec_u).symm
                    rw [this] at this
                    have := htmAll_lt u
                    rwa [‹tmAll u = .var v›] at this)
                have hidx_eq : idx u = idx ⟨v, by omega⟩ := by
                  have hdec_u := htmAll_dec u
                  unfold dagToFTerm at hdec_u
                  rw [List.getElem?_eq_getElem u.2, hnd] at hdec_u
                  have : tmAll u = .var v := (Option.some.inj hdec_u).symm
                  apply e.injective
                  rw [hidx u, hidx ⟨v, by omega⟩, hval_var v hv]
                  simp [val, this, evalF]
                rw [hidx_eq]
                -- `idx ⟨v, _⟩` is tagged `some true` in `p`, so it is in `Sset 0 ⊆ Sset t`!
                have hin0 : idx ⟨v, by omega⟩ ∈ Sset 0 := by
                  simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, Function.iterate_zero, id_eq]
                  unfold initAssign
                  rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (idx ⟨v, by omega⟩).2, Option.map_some, Option.getD_some]
                  have htag : p.2.1.getD (idx ⟨v, by omega⟩).1 none = some true := by
                    unfold p patOfMap
                    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (idx ⟨v, by omega⟩).2, Option.map_some, Option.getD_some, if_pos]
                    simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
                    exact ⟨v, hv, hπ_get ⟨v, by omega⟩⟩
                  simp [htag]
                have h0_le : Sset 0 ⊆ Sset t := by
                  induction t with
                  | zero => exact Subset.refl _
                  | succ s ihs => exact Subset.trans ihs (hS_mono s)
                exact h0_le hin0
              | inr ra =>
                rcases ra with ⟨op, args⟩
                rw [hnd] at h
                dsimp only at h
                split_ifs at h with hop hlen_a
                simp only [Option.map_eq_some_iff] at h
                obtain ⟨g, hg, rfl⟩ := h
                -- Every child is in `Sset t`, so `idx u` is in `Sset (t + 1) = Sset t`!
                rw [← hfix]
                simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
                rw [Function.iterate_succ_apply']
                set prev := (stepAssign p.2.2)^[t] (initAssign p) with hprev_def
                have hprev_len : prev.length = k := iter_stepAssign_length p t
                unfold stepAssign
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by rw [hprev_len]; exact (idx u).2),
                  Option.map_some, Option.getD_some]
                cases hcur : prev.getD (idx u).1 none with
                | some _ => rfl
                | none =>
                  have he_mem : (op, args.map (fun a => π.getD a 0), π.getD u.1 0) ∈ p.2.2 := by
                    unfold p patOfMap
                    simp only [List.mem_flatMap, List.mem_range]
                    refine ⟨u.1, u.2, ?_⟩
                    rw [hgetD, hnd]; simp
                  have he_ok : ((op, args.map (fun a => π.getD a 0), π.getD u.1 0).2.2 == (idx u).1 &&
                      (op, args.map (fun a => π.getD a 0), π.getD u.1 0).2.1.all (fun a => (prev.getD a none).isSome)) = true := by
                    simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_map]
                    refine ⟨hπ_get u, ?_⟩
                    rintro _ ⟨a, ha, rfl⟩
                    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem ha
                    have hl' : l < ar.get ⟨op, hop⟩ := hlen_a ▸ hl
                    have hgl := (seqFin_eq_some_iff).mp hg ⟨l, hl'⟩
                    have ha_eq : args.getD l 0 = args[l] := by simp [List.getD_eq_getElem?_getD, hl]
                    rw [ha_eq] at hgl
                    have ha_lt_m : args[l] < m := by
                      cases f with
                      | zero => simp [dagToFTerm] at hgl
                      | succ f' =>
                        unfold dagToFTerm at hgl
                        by_contra hge
                        rw [List.getElem?_eq_none (not_lt.mp hge)] at hgl; cases hgl
                    have hchild_in := ih ⟨args[l], ha_lt_m⟩ (g ⟨l, hl'⟩) hgl
                    simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hchild_in
                    rwa [hπ_get ⟨args[l], ha_lt_m⟩]
                  cases hfind : p.2.2.find? (fun eq => (eq.2.2 == (idx u).1) && eq.2.1.all (fun a => (prev.getD a none).isSome)) with
                  | some _ => rfl
                  | none =>
                    exact absurd he_ok (by rw [List.find?_eq_none.mp hfind _ he_mem]; decide)
          ext j
          simp only [Finset.mem_univ, iff_true]
          have hj_mem : e j ∈ S := S.orderEmbOfFin_mem rfl j
          simp only [S, Finset.mem_image, Finset.mem_univ, true_and] at hj_mem
          obtain ⟨u, hu⟩ := hj_mem
          rw [← hidx u] at hu
          rw [← e.injective hu]
          exact hall_in (m + 1) u (tmAll u) (htmAll_dec u)
        have hSk : Sset k = Finset.univ := by
          by_cases hex : ∃ t < k, Sset (t + 1) = Sset t
          · obtain ⟨t, ht, hfix⟩ := hex
            have hfull := hfix_full t hfix
            have hle : Sset t ⊆ Sset k := by
              have : ∀ d, Sset t ⊆ Sset (t + d) := fun d => by
                induction d with
                | zero => exact Subset.refl _
                | succ d ihd => exact Subset.trans ihd (hS_mono (t + d))
              simpa [show t + (k - t) = k by omega] using this (k - t)
            exact Finset.eq_univ_of_subset hle hfull
          · push Not at hex
            have hcard : ∀ t ≤ k, t ≤ (Sset t).card := by
              intro t
              induction t with
              | zero => intro _; exact Nat.zero_le _
              | succ t ih =>
                intro ht
                have hss : Sset t ⊂ Sset (t + 1) := ssubset_iff_subset_ne.mpr ⟨hS_mono t, fun heq => hex t (by omega) heq.symm⟩
                have := Finset.card_lt_card hss
                have := ih (by omega)
                omega
            have hck : k ≤ (Sset k).card := hcard k le_rfl
            have hle_k : (Sset k).card ≤ k := by
              calc (Sset k).card ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
                _ = k := Fintype.card_fin k
            exact Finset.eq_univ_of_card _ (le_antisymm hle_k hck |>.trans (Fintype.card_fin k).symm)
        have hall_some : ((stepAssign p.2.2)^[k] (initAssign p)).all Option.isSome = true := by
          rw [List.all_eq_true]
          intro o ho
          obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
          have hlen_k : ((stepAssign p.2.2)^[k] (initAssign p)).length = k := iter_stepAssign_length p k
          have hj' : j < k := hlen_k ▸ hj
          have hmem : (⟨j, hj'⟩ : Fin k) ∈ Sset k := hSk.symm ▸ Finset.mem_univ _
          simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, List.getD_eq_getElem?_getD,
            List.getElem?_eq_getElem hj, Option.getD_some] at hmem
          exact hmem
        simp [hall_some]
      have hocc_p : occNat p = true := by
        rw [hocc_spec]
        let eH : Fin k → TermHull hE H F (ULift.{u} ℕ) :=
          fun j => ⟨e j, closedPat_copy_in_hull hE H F hcl hcopy j⟩
        exact ⟨eH, hcl, hcopy⟩
      exact ⟨(k, π), hπ_mem, by simp [hvm, hocc_p]⟩
    -- Now evaluate `List.find?`!
    cases hfind : (((List.range m).map (· + 1)).flatMap (fun k => (allMaps m k).map (fun π => (k, π)))).find?
        (fun kπ => validMap r allNodes kπ.1 kπ.2 && occNat (patOfMap r allNodes kπ.1 kπ.2)) with
    | none =>
      obtain ⟨kπ, hmem, hok⟩ := hexists
      exact absurd hok (by rw [List.find?_eq_none.mp hfind kπ hmem]; decide)
    | some kπ =>
      rcases kπ with ⟨k, π⟩
      have hmem := List.mem_of_find?_eq_some hfind
      have hok := List.find?_some hfind
      simp only [Bool.and_eq_true] at hok
      simp only [decide_eq_true_eq]
      rw [hsound k π hmem hok.1 hok.2]
      constructor
      · intro htle; exact ⟨t1, t2, ht1, ht2, htle⟩
      · rintro ⟨t1', t2', ht1', ht2', htle⟩
        have e1 := Option.some.inj (ht1'.symm.trans ht1)
        have e2 := Option.some.inj (ht2'.symm.trans ht2)
        rwa [← e1, ← e2]
  · rw [if_neg hvalid]
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨t1, t2, ht1, ht2, _⟩
    apply hvalid
    simp [validDAGFuel_eq_isSome, ht1, ht2]

/-- **Question 3 (Exact criterion for `Passes` on `Good` worlds)**:
for any finite list `F` of functions `κ^{a_r} → κ` in `L_δ[V]`, the closed-pattern calculus
`closedFnLevelGood hE H F` passes the benchmark iff term comparison `DAGTermLE hE H F` is computable. -/
theorem closedFnLevel_good_passes_iff {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar) :
    (closedFnLevelGood hE H F).Passes ↔ ComputablePred (DAGTermLE hE H F) :=
  ⟨fun hP => dagTermLE_of_occ_nat hE H F (hP.1 ⟨⟨ULift.{u} ℕ⟩, good_wo⟩),
   closedFnLevelGood_passes_of_dagTermLE hE H F⟩

/-- **Question 2 (Converse: every term is a least-copy value)**:
for any `Good` order `I` with `Has I r` and any `t : FTerm ar (Fin r)`, there is a closed pattern `p`
and index `k` whose least copy in `I` takes value `evalF hE H F I (t.map ι)` at `k`, where `ι` is the
least strictly increasing `r`-tuple in `I`. -/
theorem term_is_leastCopy_value {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {ar : List ℕ} (F : FnList hE H ar) {I : Type u} [LinearOrder I] (hG : MainBench.Good I)
    {r : ℕ} (hhas : MainBench.Has I r) (t : FTerm ar (Fin r)) :
    ∃ (p : FnPat) (k : Fin p.1) (cstar : Fin p.1 → TermHull hE H F I) (ι : Fin r → I),
      StrictMono ι ∧ (∀ σ : Fin r → I, StrictMono σ → ∀ v, ι v ≤ σ v) ∧
      (closedFnLevel hE H F).LeastCopy p ⟨I⟩ cstar ∧
      (cstar k).1 = evalF hE H F I (t.map ι) := by
  classical
  obtain ⟨ι, hι, hι_min⟩ := exists_least_strictMono hG hhas
  let T : Finset (FTerm ar (Fin r)) := t.subterms ∪ Finset.univ.image FTerm.var
  have hT_self : t ∈ T := Finset.mem_union_left _ (FTerm.mem_subterms_self t)
  have hT_var : ∀ v : Fin r, .var v ∈ T := fun v => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  have hT_child : ∀ {op} {args}, .app op args ∈ T → ∀ l, args l ∈ T := by
    intro op args h l
    rcases Finset.mem_union.mp h with h1 | h2
    · exact Finset.mem_union_left _ (FTerm.subterms_child h1 l)
    · simp at h2
  let S : Finset (KI hE H I) := T.image (fun u => evalF hE H F I (u.map ι))
  let k : ℕ := S.card
  let e : Fin k ↪o KI hE H I := S.orderEmbOfFin rfl
  have hsurj : ∀ u ∈ T, ∃ j : Fin k, e j = evalF hE H F I (u.map ι) := fun u hu => by
    have : evalF hE H F I (u.map ι) ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_image_of_mem _ hu
    exact this
  choose idx hidx using hsurj
  let eqs : List (ℕ × List ℕ × ℕ) :=
    T.toList.flatMap fun u =>
      match u with
      | .var _ => []
      | .app op args =>
        if hu : .app op args ∈ T then
          [(op.1, List.ofFn (fun l => (idx (args l) (hT_child hu l)).1), (idx (.app op args) hu).1)]
        else []
  let p : FnPat := (k, (List.range k).map (fun j => if ∃ (hj : j < k) (v : Fin r), e ⟨j, hj⟩ = kpt hE H (ι v) then some true else none), eqs)
  have hcopy : FnCopy hE H F p I e := by
    refine ⟨e.strictMono, fun j => ?_, fun eq heq => ?_⟩
    · simp only [p, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range j.2, Option.map_some, Option.getD_some]
      split_ifs with h
      · obtain ⟨_, v, hv⟩ := h
        exact ⟨ι v, hv⟩
      · trivial
    · simp only [p, eqs, List.mem_flatMap, Finset.mem_toList] at heq
      obtain ⟨u, hu, he_u⟩ := heq
      cases u with
      | var _ => simp at he_u
      | app op args =>
        simp only [dif_pos hu, List.mem_singleton] at he_u
        subst he_u
        refine ⟨op.2, by simp, fun l => by simpa [List.getD_eq_getElem?_getD] using (idx (args l) (hT_child hu l)).2, (idx (.app op args) hu).2, ?_⟩
        rw [hidx (.app op args) hu]
        simp only [FTerm.map, evalF]
        congr 1; funext l
        have : (⟨(List.ofFn fun l => (idx (args l) (hT_child hu l)).1).getD l.1 0, by simpa [List.getD_eq_getElem?_getD] using (idx (args l) (hT_child hu l)).2⟩ : Fin k) =
            idx (args l) (hT_child hu l) := by
          ext; simp [List.getD_eq_getElem?_getD]
        rw [this, hidx (args l) (hT_child hu l)]
  have hcl : IsClosed ar p := by
    unfold IsClosed resolvePat
    have hwf : wfPat ar p = true := by
      unfold wfPat; rw [List.all_eq_true]
      intro eq heq
      obtain ⟨hop, hlen_e, hargs_lt, hres_lt, _⟩ := hcopy.2.2 eq heq
      unfold wfEq; simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
      refine ⟨⟨⟨hop, by rw [hlen_e]; simp [List.getD_eq_getElem?_getD, hop]⟩, fun a ha => ?_⟩, hres_lt⟩
      obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem ha
      simpa [List.getD_eq_getElem?_getD, hl] using hargs_lt ⟨l, hlen_e ▸ hl⟩
    simp only [hwf, Bool.true_and]
    let Sset : ℕ → Finset (Fin k) := fun s =>
      Finset.univ.filter (fun j : Fin k => (((stepAssign p.2.2)^[s] (initAssign p)).getD j.1 none).isSome)
    have hS_mono : ∀ s, Sset s ⊆ Sset (s + 1) := fun s j hj => by
      simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, Option.isSome_iff_exists] at hj ⊢
      obtain ⟨nd, hnd⟩ := hj
      exact ⟨nd, iter_stepAssign_mono p (Nat.le_succ s) j.2 hnd⟩
    have hfix_full : ∀ s, Sset (s + 1) = Sset s → Sset s = Finset.univ := by
      intro s hfix
      have hall_T : ∀ u (hu : u ∈ T), idx u hu ∈ Sset s := by
        intro u
        induction u with
        | var v =>
          intro hu
          have hin0 : idx (.var v) hu ∈ Sset 0 := by
            simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, Function.iterate_zero, id_eq]
            unfold initAssign
            rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (idx (.var v) hu).2, Option.map_some, Option.getD_some]
            have htag : p.2.1.getD (idx (.var v) hu).1 none = some true := by
              simp only [p, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (idx (.var v) hu).2, Option.map_some, Option.getD_some]
              rw [if_pos ⟨(idx (.var v) hu).2, v, hidx (.var v) hu⟩]
            rw [← List.getD_eq_getElem?_getD, htag]; rfl
          have h0_le : ∀ m, Sset 0 ⊆ Sset m := fun m => by
            induction m with
            | zero => exact Subset.refl _
            | succ m' ihm => exact Subset.trans ihm (hS_mono m')
          exact h0_le s hin0
        | app op args ih =>
          intro hu
          rw [← hfix]
          simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [Function.iterate_succ_apply']
          set prev := (stepAssign p.2.2)^[s] (initAssign p)
          have hprev_len : prev.length = k := iter_stepAssign_length p s
          unfold stepAssign
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by rw [hprev_len]; exact (idx (.app op args) hu).2),
            Option.map_some, Option.getD_some]
          cases hcur : prev.getD (idx (.app op args) hu).1 none with
          | some _ => rfl
          | none =>
            let e_u := (op.1, List.ofFn (fun l => (idx (args l) (hT_child hu l)).1), (idx (.app op args) hu).1)
            have he_mem : e_u ∈ p.2.2 := by
              simp only [p, eqs, List.mem_flatMap, Finset.mem_toList]
              exact ⟨.app op args, hu, by simp [hu, e_u]⟩
            have he_ok : (e_u.2.2 == (idx (.app op args) hu).1 && e_u.2.1.all (fun a => (prev.getD a none).isSome)) = true := by
              simp only [e_u, Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_ofFn, true_and]
              rintro _ ⟨l, rfl⟩
              have hcl_l := ih l (hT_child hu l)
              simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and] at hcl_l
              exact hcl_l
            cases hfind : p.2.2.find? (fun eq => (eq.2.2 == (idx (.app op args) hu).1) && eq.2.1.all (fun a => (prev.getD a none).isSome)) with
            | some _ => rfl
            | none =>
              have hno := List.find?_eq_none.mp hfind e_u he_mem
              exact absurd he_ok hno
      ext j
      simp only [Finset.mem_univ, iff_true]
      have hj_mem : e j ∈ S := S.orderEmbOfFin_mem rfl j
      simp only [S, Finset.mem_image] at hj_mem
      obtain ⟨u, hu, heu⟩ := hj_mem
      rw [← hidx u hu] at heu
      rw [← e.injective heu]
      exact hall_T u hu
    have hSk : Sset k = Finset.univ := by
      by_cases hex : ∃ s < k, Sset (s + 1) = Sset s
      · obtain ⟨s, hs, hfix⟩ := hex
        have hle : Sset s ⊆ Sset k := by
          have : ∀ d, Sset s ⊆ Sset (s + d) := fun d => by
            induction d with
            | zero => exact Subset.refl _
            | succ d ihd => exact Subset.trans ihd (hS_mono (s + d))
          simpa [show s + (k - s) = k by omega] using this (k - s)
        exact Finset.eq_univ_iff_forall.mpr fun j => hle (hfix_full s hfix ▸ Finset.mem_univ j)
      · push Not at hex
        have hcard : ∀ s ≤ k, s ≤ (Sset s).card := fun s => by
          induction s with
          | zero => intro _; exact Nat.zero_le _
          | succ s ih =>
            intro hs
            have hss : Sset s ⊂ Sset (s + 1) := ssubset_iff_subset_ne.mpr ⟨hS_mono s, fun heq => hex s (by omega) heq.symm⟩
            have := Finset.card_lt_card hss; have := ih (by omega); omega
        exact Finset.eq_univ_of_card _ (le_antisymm ((Finset.card_le_univ _).trans (by simp)) (hcard k le_rfl) |>.trans (Fintype.card_fin k).symm)
    have hall_some : ((stepAssign p.2.2)^[k] (initAssign p)).all Option.isSome = true := by
      rw [List.all_eq_true]
      intro o ho
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ho
      have hlen_k : ((stepAssign p.2.2)^[k] (initAssign p)).length = k := iter_stepAssign_length p k
      have hmem : (⟨j, hlen_k ▸ hj⟩ : Fin k) ∈ Sset k := hSk.symm ▸ Finset.mem_univ _
      simp only [Sset, Finset.mem_filter, Finset.mem_univ, true_and, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem hj, Option.getD_some] at hmem
      exact hmem
    exact List.all_eq_true.mp hall_some
  -- Show `eH` is ITSELF the least copy of `p` in `I`!
  let eH : Fin k → TermHull hE H F I := fun j => ⟨e j, closedPat_copy_in_hull hE H F hcl hcopy j⟩
  refine ⟨p, idx t hT_self, eH, ι, hι, hι_min, ⟨⟨hcl, hcopy⟩, fun d ⟨_, hd⟩ => ?_⟩, hidx t hT_self⟩
  -- For any copy `d` of `p`, `d (idx (.var v)) = kpt (σ v)` for a `StrictMono σ : Fin r → I`, so `ι ≤ σ`, so `e ≤ d`!
  have hpt_d : ∀ v : Fin r, ∃ i : I, (d (idx (.var v) (hT_var v))).1 = kpt hE H i := by
    intro v
    have htag : p.2.1.getD (idx (.var v) (hT_var v)).1 none = some true := by
      simp only [p, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (idx (.var v) (hT_var v)).2, Option.map_some, Option.getD_some]
      rw [if_pos ⟨(idx (.var v) (hT_var v)).2, v, hidx (.var v) (hT_var v)⟩]
    have := hd.2.1 (idx (.var v) (hT_var v))
    rw [htag] at this
    exact this
  choose σ hσ_eq using hpt_d
  have hσ_mono : StrictMono σ := by
    intro a b hab
    have hlt_e : e (idx (.var a) (hT_var a)) < e (idx (.var b) (hT_var b)) := by
      rw [hidx (.var a) (hT_var a), hidx (.var b) (hT_var b)]
      exact kpt_mono hE H (hι hab)
    have hlt_d := hd.1 (e.strictMono.lt_iff_lt.mp hlt_e)
    rw [hσ_eq a, hσ_eq b] at hlt_d
    exact (kpt_mono hE H).lt_iff_lt.mp hlt_d
  have hι_le : ∀ v : Fin r, ι v ≤ σ v := hι_min σ hσ_mono
  have hd_eval : ∀ u (hu : u ∈ T), (d (idx u hu)).1 = evalF hE H F I (u.map σ) := by
    intro u
    induction u with
    | var v => intro hu; exact hσ_eq v
    | app op args ih =>
      intro hu
      let e_u := (op.1, List.ofFn (fun l => (idx (args l) (hT_child hu l)).1), (idx (.app op args) hu).1)
      have he_mem : e_u ∈ p.2.2 := by
        simp only [p, eqs, List.mem_flatMap, Finset.mem_toList]
        exact ⟨.app op args, hu, by simp [hu, e_u]⟩
      obtain ⟨_, _, hargs_lt, _, heq⟩ := hd.2.2 e_u he_mem
      change (d (idx (.app op args) hu)).1 = opF hE H F I op (fun l => evalF hE H F I ((args l).map σ))
      rw [← heq]
      congr 1; funext l
      have hfin_eq : (⟨(List.ofFn fun l => (idx (args l) (hT_child hu l)).1).getD l.1 0, hargs_lt l⟩ : Fin k) =
          idx (args l) (hT_child hu l) := by
        ext; simp [List.getD_eq_getElem?_getD, l.2]
      rw [hfin_eq]
      exact ih l (hT_child hu l)
  intro j
  have hj_mem : e j ∈ S := S.orderEmbOfFin_mem rfl j
  simp only [S, Finset.mem_image] at hj_mem
  obtain ⟨u, hu, heu⟩ := hj_mem
  rw [← hidx u hu] at heu
  have hj_eq : j = idx u hu := (e.injective heu).symm
  change e j ≤ (d j).1
  rw [hj_eq, hidx u hu, hd_eval u hu]
  let ι' : ULift.{u} (Fin r) → I := fun v => ι v.down
  let σ' : ULift.{u} (Fin r) → I := fun v => σ v.down
  have e1 : u.map ι = (u.map ULift.up).map ι' := by rw [FTerm.map_comp]; rfl
  have e2 : u.map σ = (u.map ULift.up).map σ' := by rw [FTerm.map_comp]; rfl
  rw [e1, e2, ← kmap_evalF hE H F (fun a b h => hι h), ← kmap_evalF hE H F (fun a b h => hσ_mono h)]
  exact kmap_shift hE H (fun a b h => hι h) (fun a b h => hσ_mono h) (fun v => hι_le v.down) _

end PassesCriterion

/-! ### Section 5b.3: Positive examples (`F_empty`, `F_succ`) and negative example (`F_halt`) -/

section Examples

/-- Empty function list (`ar = []`): pure order + points calculus. -/
noncomputable def F_empty {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) : FnList hE H [] where
  fn r := r.elim0
  mem r := r.elim0

/-- **Positive Example 1**: with no functions (`F_empty`), `closedFnLevelGood` passes. -/
theorem closedFnLevelGood_empty_passes {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) :
    (closedFnLevelGood hE H (F_empty hE H)).Passes := by
  rw [closedFnLevel_good_passes_iff]
  let getVar : DAGTerm → Option ℕ := fun d =>
    match d.2[d.1]? with
    | some (Sum.inl v) => some v
    | _ => none
  let dec : DAGTerm × DAGTerm → Bool := fun q =>
    match getVar q.1, getVar q.2 with
    | some v1, some v2 => decide (v1 ≤ v2)
    | _, _ => false
  have hgetVar_comp : Computable getVar := by
    have hget : Computable (fun d : DAGTerm => d.2[d.1]?) :=
      Computable.list_getElem?.comp Computable.snd Computable.fst
    have hsome : Computable₂ (fun (_ : DAGTerm) (nd : DAGNode) =>
        match nd with | Sum.inl v => some v | Sum.inr _ => none) :=
      (computable_sum_casesOn (Computable.snd (α := DAGTerm) (β := DAGNode))
        (Computable.option_some.comp Computable.snd).to₂
        (Computable.const none).to₂).of_eq (fun x => by cases x.2 <;> rfl) |>.to₂
    exact (Computable.option_casesOn hget (.const none) hsome).of_eq fun d => by
      dsimp only [getVar]
      cases h : d.2[d.1]? with
      | none => rfl
      | some nd => cases nd <;> rfl
  have hdec_comp : Computable dec := by
    have hle : Computable (fun x : ((DAGTerm × DAGTerm) × ℕ) × ℕ => decide (x.1.2 ≤ x.2)) :=
      computable_nat_le (Computable.snd.comp Computable.fst) Computable.snd
    have hinner : Computable₂ (fun (q : DAGTerm × DAGTerm) (v1 : ℕ) =>
        match getVar q.2 with
        | none => false
        | some v2 => decide (v1 ≤ v2)) :=
      (Computable.option_casesOn (hgetVar_comp.comp (Computable.snd.comp Computable.fst)) (.const false)
        hle.to₂).of_eq (fun x => by
          cases getVar x.1.2 <;> rfl) |>.to₂
    exact (Computable.option_casesOn (hgetVar_comp.comp Computable.fst) (.const false) hinner).of_eq fun q => by
      dsimp only [dec]
      cases getVar q.1 <;> rfl
  refine computablePred_of hdec_comp fun ⟨d1, d2⟩ => ?_
  have hdec_iff : ∀ (d : DAGTerm) (t : FTerm [] ℕ),
      dagToFTerm [] d.2 (d.2.length + 1) d.1 = some t ↔ ∃ v, getVar d = some v ∧ t = .var v := by
    intro d t
    unfold dagToFTerm getVar
    cases hnd : d.2[d.1]? with
    | none => simp
    | some nd =>
      cases nd with
      | inl v => simp [eq_comm]
      | inr ra => simp
  dsimp only [dec]
  cases hv1 : getVar d1 with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨t1, _, ht1, _, _⟩
    obtain ⟨v, hv, _⟩ := (hdec_iff d1 t1).mp ht1
    rw [hv1] at hv; cases hv
  | some v1 =>
    cases hv2 : getVar d2 with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨_, t2, _, ht2, _⟩
      obtain ⟨v, hv, _⟩ := (hdec_iff d2 t2).mp ht2
      rw [hv2] at hv; cases hv
    | some v2 =>
      simp only [decide_eq_true_eq]
      constructor
      · intro hle
        refine ⟨.var v1, .var v2, (hdec_iff d1 _).mpr ⟨v1, hv1, rfl⟩, (hdec_iff d2 _).mpr ⟨v2, hv2, rfl⟩, ?_⟩
        exact (kpt_mono hE H).le_iff_le.mpr hle
      · rintro ⟨t1, t2, ht1, ht2, htle⟩
        obtain ⟨v1', hv1', rfl⟩ := (hdec_iff d1 t1).mp ht1
        obtain ⟨v2', hv2', rfl⟩ := (hdec_iff d2 t2).mp ht2
        rw [hv1] at hv1'; cases hv1'
        rw [hv2] at hv2'; cases hv2'
        exact (kpt_mono hE H).le_iff_le.mp htle

/-- Decode a DAG over `[1]` into `(var, succ_depth)`. -/
def decodeSuccDAG (nodes : List DAGNode) : ℕ → ℕ → Option (ℕ × ℕ)
  | 0, _ => none
  | fuel + 1, idx =>
    match nodes[idx]? with
    | none => none
    | some (Sum.inl v) => some (v, 0)
    | some (Sum.inr (r, args)) =>
      if r == 0 && args.length == 1 then
        (decodeSuccDAG nodes fuel (args.getD 0 0)).map (fun vk => (vk.1, vk.2 + 1))
      else none

def decodeSuccStep (nodes : List DAGNode) (prev : List (Option (ℕ × ℕ))) : List (Option (ℕ × ℕ)) :=
  (List.range nodes.length).map fun u =>
    match nodes.getD u (Sum.inl 0) with
    | Sum.inl v => some (v, 0)
    | Sum.inr (r, args) =>
      if r == 0 && args.length == 1 then
        (prev.getD (args.getD 0 0) none).map (fun vk => (vk.1, vk.2 + 1))
      else none

def decodeSuccVec (nodes : List DAGNode) (fuel : ℕ) : List (Option (ℕ × ℕ)) :=
  (decodeSuccStep nodes)^[fuel] (List.replicate nodes.length none)

theorem decodeSuccVec_getD_eq (nodes : List DAGNode) :
    ∀ fuel u, (decodeSuccVec nodes fuel).getD u none = decodeSuccDAG nodes fuel u
  | 0, u => by
    unfold decodeSuccVec decodeSuccDAG
    simp only [Function.iterate_zero, id_eq, List.getD_eq_getElem?_getD]
    by_cases hu : u < nodes.length
    · simp [hu]
    · rw [List.getElem?_eq_none (by simp; omega)]; rfl
  | fuel + 1, u => by
    unfold decodeSuccVec decodeSuccDAG
    rw [Function.iterate_succ_apply']
    unfold decodeSuccStep
    rw [List.getD_eq_getElem?_getD, List.getElem?_map]
    by_cases hu : u < nodes.length
    · rw [List.getElem?_range hu, Option.map_some, Option.getD_some]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hu, Option.getD_some]
      cases hnd : nodes[u] with
      | inl v => rfl
      | inr ra =>
        rcases ra with ⟨r, args⟩
        dsimp only
        split_ifs with h
        · exact congrArg (Option.map fun vk : ℕ × ℕ => (vk.1, vk.2 + 1)) (decodeSuccVec_getD_eq nodes fuel (args.getD 0 0))
        · rfl
    · rw [List.getElem?_eq_none (by simp; omega), Option.map_none, Option.getD_none,
        List.getElem?_eq_none (not_lt.mp hu)]
      rfl

theorem decodeSuccDAG_computable :
    Computable (fun q : List DAGNode × ℕ × ℕ => decodeSuccDAG q.1 q.2.1 q.2.2) := by
  have hstep : Computable (fun q : List DAGNode × List (Option (ℕ × ℕ)) => decodeSuccStep q.1 q.2) := by
    unfold decodeSuccStep
    have hrange : Computable (fun q : List DAGNode × List (Option (ℕ × ℕ)) => List.range q.1.length) :=
      computable_list_range.comp (Primrec.list_length.to_comp.comp Computable.fst)
    have hbody : Computable (fun x : (List DAGNode × List (Option (ℕ × ℕ))) × ℕ =>
        match x.1.1.getD x.2 (Sum.inl 0) with
        | Sum.inl v => some (v, 0)
        | Sum.inr (r, args) =>
          if r == 0 && args.length == 1 then
            (x.1.2.getD (args.getD 0 0) none).map (fun vk : ℕ × ℕ => (vk.1, vk.2 + 1))
          else none) := by
      have hnd := computable_list_getD (Computable.fst.comp Computable.fst) Computable.snd (.const (Sum.inl 0))
      have hinl : Computable₂ (fun (_ : (List DAGNode × List (Option (ℕ × ℕ))) × ℕ) (v : ℕ) => some (v, 0)) :=
        (Computable.option_some.comp (Computable.snd.pair (.const 0))).to₂
      have hinr : Computable₂ (fun (x : (List DAGNode × List (Option (ℕ × ℕ))) × ℕ) (ra : ℕ × List ℕ) =>
          if ra.1 == 0 && ra.2.length == 1 then
            (x.1.2.getD (ra.2.getD 0 0) none).map (fun vk => (vk.1, vk.2 + 1))
          else none) := by
        have hc : Computable (fun y : ((List DAGNode × List (Option (ℕ × ℕ))) × ℕ) × (ℕ × List ℕ) =>
            y.2.1 == 0 && y.2.2.length == 1) :=
          computable_and_bool
            ((computable_eq (Computable.fst.comp Computable.snd) (.const 0)).of_eq fun y => by simp [beq_iff_eq])
            ((computable_eq (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd)) (.const 1)).of_eq fun y => by simp [beq_iff_eq])
        have harg0 := computable_list_getD (Computable.snd.comp Computable.snd) (.const 0) (.const 0)
        have hprev := computable_list_getD
          (Computable.snd.comp (Computable.fst.comp (Computable.fst.comp Computable.fst))) harg0 (.const none)
        have hmap : Computable (fun y : ((List DAGNode × List (Option (ℕ × ℕ))) × ℕ) × (ℕ × List ℕ) =>
            (y.1.1.2.getD (y.2.2.getD 0 0) none).map (fun vk => (vk.1, vk.2 + 1))) :=
          (Computable.option_casesOn hprev (.const none)
            (Computable.option_some.comp ((Computable.fst.comp Computable.snd).pair
              (Primrec.succ.to_comp.comp (Computable.snd.comp Computable.snd)))).to₂).of_eq fun y => by
            cases y.1.1.2.getD (y.2.2.getD 0 0) none <;> rfl
        exact (Computable.cond hc hmap (.const none)).of_eq (fun y => by
          cases (y.2.1 == 0 && y.2.2.length == 1) <;> rfl) |>.to₂
      exact (computable_sum_casesOn hnd hinl hinr).of_eq fun x => by
        cases x.1.1.getD x.2 (Sum.inl 0) <;> rfl
    exact (computable_list_map hrange hbody).of_eq fun _ => rfl
  have hrep : Computable (fun q : List DAGNode × ℕ × ℕ => List.replicate q.1.length (none : Option (ℕ × ℕ))) := by
    have h : Computable (fun n : ℕ => (List.range n).map (fun _ => (none : Option (ℕ × ℕ)))) :=
      computable_list_map computable_list_range (.const none)
    exact (h.comp (Primrec.list_length.to_comp.comp Computable.fst)).of_eq fun q => by simp [List.map_const']
  have hvec : Computable (fun q : List DAGNode × ℕ × ℕ => decodeSuccVec q.1 q.2.1) := by
    unfold decodeSuccVec
    exact computable_iterate (Computable.fst.comp Computable.snd) hrep
      (hstep.comp ((Computable.fst.comp Computable.fst).pair Computable.snd))
  exact (computable_list_getD hvec (Computable.snd.comp Computable.snd) (.const none)).of_eq fun q =>
    decodeSuccVec_getD_eq q.1 q.2.1 q.2.2

/-- Build the `[1]`-term `succ^k (var v)`. -/
def succTerm (v : ℕ) : ℕ → FTerm [1] ℕ
  | 0 => .var v
  | k + 1 => .app ⟨0, by decide⟩ (fun _ => succTerm v k)

theorem decodeSuccDAG_iff (nodes : List DAGNode) :
    ∀ fuel idx t,
      dagToFTerm [1] nodes fuel idx = some t ↔ ∃ v k, decodeSuccDAG nodes fuel idx = some (v, k) ∧ t = succTerm v k
  | 0, _, _ => by simp [dagToFTerm, decodeSuccDAG]
  | fuel + 1, idx, t => by
    unfold dagToFTerm decodeSuccDAG
    cases hnd : nodes[idx]? with
    | none => simp
    | some nd =>
      cases nd with
      | inl v =>
        dsimp only
        simp only [Option.some.injEq, Prod.mk.injEq]
        constructor
        · rintro rfl; exact ⟨v, 0, ⟨rfl, rfl⟩, rfl⟩
        · rintro ⟨v', k, ⟨rfl, rfl⟩, rfl⟩; rfl
      | inr ra =>
        rcases ra with ⟨r, args⟩
        dsimp only
        by_cases hcond : r = 0 ∧ args.length = 1
        · obtain ⟨rfl, hlen⟩ := hcond
          have hget0 : ([1] : List ℕ).get ⟨0, by decide⟩ = 1 := rfl
          have hlt0 : 0 < ([1] : List ℕ).length := by decide
          have htrue : ((0 == 0 && args.length == 1) = true) := by simp [hlen]
          rw [dif_pos hlt0, dif_pos (by rw [hget0]; exact hlen), if_pos htrue]
          simp only [Option.map_eq_some_iff]
          constructor
          · rintro ⟨g, hg, rfl⟩
            have h0 := (seqFin_eq_some_iff).mp hg ⟨0, by decide⟩
            obtain ⟨v, k, hdec, hgeq⟩ := (decodeSuccDAG_iff nodes fuel (args.getD 0 0) (g ⟨0, by decide⟩)).mp h0
            refine ⟨v, k + 1, ⟨(v, k), hdec, rfl⟩, ?_⟩
            unfold succTerm
            congr 1; funext j; fin_cases j; exact hgeq
          · rintro ⟨v, k', ⟨⟨v', k⟩, hdec, hvk⟩, rfl⟩
            have hv' : v' = v := congrArg Prod.fst hvk
            have hk' : k + 1 = k' := congrArg Prod.snd hvk
            subst hv'; subst hk'
            refine ⟨fun _ => succTerm v k, (seqFin_eq_some_iff).mpr fun j => ?_, rfl⟩
            fin_cases j
            exact (decodeSuccDAG_iff nodes fuel (args.getD 0 0) (succTerm v k)).mpr ⟨v, k, hdec, rfl⟩
        · have hfalse1 : (r == 0 && args.length == 1) = false := by
            cases hr : r == 0 <;> cases hl : args.length == 1 <;> simp_all
          rw [hfalse1, if_neg Bool.false_ne_true]
          simp only [reduceCtorEq, false_and, exists_false, iff_false]
          intro h
          split_ifs at h with hr hl
          · have hr0 : r = 0 := by simp at hr; omega
            subst hr0
            exact hcond ⟨rfl, hl⟩
          · simp at h
          · simp at h

/-- **Positive Example 2**: with the successor function `sc : κ → κ` (`F_succ`), `closedFnLevelGood` passes. -/
theorem closedFnLevelGood_succ_passes {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) :
    ∃ F_succ : FnList hE H [1], (closedFnLevelGood hE H F_succ).Passes := by
  classical
  obtain ⟨sc, hsc_mem, hsc_prop⟩ := ex_fn_succ (inM hE H) (inM_choice hE H)
  let F_succ : FnList hE H [1] := {
    fn := fun r => match r with | ⟨0, _⟩ => fun s => sc (s ⟨0, by decide⟩)
    mem := fun r => match r with | ⟨0, _⟩ => hsc_mem
  }
  refine ⟨F_succ, ?_⟩
  rw [closedFnLevel_good_passes_iff]
  have hsc_lt : ∀ x, x < sc x := fun x => (hsc_prop x).1
  have hsc_iter_lt : ∀ {k1 k2 : ℕ} (x : Iio c), k1 < k2 → sc^[k1] x < sc^[k2] x := by
    intro k1 k2 x hlt
    induction hlt with
    | refl => exact (Function.iterate_succ_apply' sc _ x).symm ▸ hsc_lt _
    | step _ ih => exact lt_trans ih ((Function.iterate_succ_apply' sc _ x).symm ▸ hsc_lt _)
  have hsc_iter_le_iff : ∀ {k1 k2 : ℕ} (x : Iio c), sc^[k1] x ≤ sc^[k2] x ↔ k1 ≤ k2 := by
    intro k1 k2 x
    constructor
    · intro hle
      by_contra hgt
      exact not_lt_of_ge hle (hsc_iter_lt x (not_le.mp hgt))
    · intro hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · exact le_of_lt (hsc_iter_lt x hlt)
  have heval_succ : ∀ (n : ℕ) (v : Fin n) (k : ℕ) (s : Fin n → Iio c),
      evalOnKappa hE H F_succ ((succTerm v.1 k).toFin (by
        clear s; induction k with | zero => exact v.2 | succ k ih => intro _; exact ih)) s = sc^[k] (s v) := by
    intro n v k s
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact congrArg sc ih
  have hsucc_varsLt : ∀ {m v k : ℕ}, v < m → (succTerm v k).varsLt m := by
    intro m v k hv
    induction k with
    | zero => exact hv
    | succ k ih => intro _; exact ih
  have hsucc_map : ∀ {m v1 v2 k : ℕ} (h1 : v1 < m) (σ : Fin m → ULift.{u} ℕ),
      σ ⟨v1, h1⟩ = ULift.up v2 →
      ((succTerm v1 k).toFin (hsucc_varsLt h1)).map σ = (succTerm v2 k).map ULift.up := by
    intro m v1 v2 k h1 σ hσv
    induction k with
    | zero => exact congrArg FTerm.var hσv
    | succ k ih => simp [succTerm, FTerm.toFin, FTerm.map]; funext j; exact ih
  have htermLE_succ : ∀ v1 k1 v2 k2,
      TermLE hE H F_succ (succTerm v1 k1) (succTerm v2 k2) ↔ v1 < v2 ∨ (v1 = v2 ∧ k1 ≤ k2) := by
    intro v1 k1 v2 k2
    let n := max v1 v2 + 1
    have hv1 : (succTerm v1 k1).varsLt n := hsucc_varsLt (by omega)
    have hv2 : (succTerm v2 k2).varsLt n := hsucc_varsLt (by omega)
    have h1 := termLE_iff_al hE H F_succ ((succTerm v1 k1).toFin hv1) ((succTerm v2 k2).toFin hv2)
    rw [FTerm.toFin_map_val, FTerm.toFin_map_val] at h1
    rw [h1]
    have hset : {s : Fin n → Iio c | evalOnKappa hE H F_succ ((succTerm v1 k1).toFin hv1) s ≤
        evalOnKappa hE H F_succ ((succTerm v2 k2).toFin hv2) s} =
        {s : Fin n → Iio c | sc^[k1] (s ⟨v1, by omega⟩) ≤ sc^[k2] (s ⟨v2, by omega⟩)} := by
      ext s
      simp only [mem_setOf_eq]
      rw [heval_succ n ⟨v1, by omega⟩ k1 s, heval_succ n ⟨v2, by omega⟩ k2 s]
    rw [hset]
    by_cases hlt : v1 < v2
    · simp only [hlt, true_or, iff_true]
      have h2 : (inM hE H).Al 2 {s : Fin 2 → Iio c | sc^[k1] (s 0) ≤ sc^[k2] (s 1)} := by
        change (inM hE H).Al 1 {t : Fin 1 → Iio c | {y : Iio c | sc^[k1] (sn t y 0) ≤ sc^[k2] (sn t y 1)} ∈ (inM hE H).D}
        refine Measured.al_all fun t => ?_
        exact Filter.mem_of_superset ((inM hE H).tail (sc^[k1] (t 0))) fun y hy => by
          have hy' : sc^[k1] (t 0) < y := hy
          have hle_y : y ≤ sc^[k2] y := (hsc_iter_le_iff (k1 := 0) (k2 := k2) y).mpr (Nat.zero_le k2)
          simpa [sn, Fin.snoc] using le_trans (le_of_lt hy') hle_y
      let σ : Fin 2 → ULift.{u} ℕ := ![ULift.up v1, ULift.up v2]
      have hσ : StrictMono σ := fun a b hab => by
        fin_cases a <;> fin_cases b
        · exact absurd hab (lt_irrefl _)
        · simpa [σ] using hlt
        · exact absurd hab (by decide)
        · exact absurd hab (lt_irrefl _)
      have hsub1 := hsucc_map (m := 2) (v1 := 0) (v2 := v1) (k := k1) (by decide) σ rfl
      have hsub2 := hsucc_map (m := 2) (v1 := 1) (v2 := v2) (k := k2) (by decide) σ rfl
      have htle2 : TermLE hE H F_succ (succTerm 0 k1) (succTerm 1 k2) := by
        have h2_iff := termLE_iff_al hE H F_succ
          ((succTerm 0 k1).toFin (hsucc_varsLt (m := 2) (by decide)))
          ((succTerm 1 k2).toFin (hsucc_varsLt (m := 2) (by decide)))
        rw [FTerm.toFin_map_val, FTerm.toFin_map_val] at h2_iff
        rw [h2_iff]
        have hset2 : {s : Fin 2 → Iio c |
            evalOnKappa hE H F_succ ((succTerm 0 k1).toFin (hsucc_varsLt (m := 2) (by decide))) s ≤
            evalOnKappa hE H F_succ ((succTerm 1 k2).toFin (hsucc_varsLt (m := 2) (by decide))) s} =
            {s : Fin 2 → Iio c | sc^[k1] (s 0) ≤ sc^[k2] (s 1)} := by
          ext s; simp only [mem_setOf_eq]
          have h0 := heval_succ 2 ⟨0, by decide⟩ k1 s
          have h1 := heval_succ 2 ⟨1, by decide⟩ k2 s
          exact by rw [h0, h1]
        rw [hset2]; exact h2
      have hev := (evalF_le_iff_termLE hE H F_succ hσ
        ((succTerm 0 k1).toFin (hsucc_varsLt (m := 2) (by decide)))
        ((succTerm 1 k2).toFin (hsucc_varsLt (m := 2) (by decide)))).mpr
        (by rwa [FTerm.toFin_map_val, FTerm.toFin_map_val])
      rw [hsub1, hsub2] at hev
      have hback := (termLE_iff_al hE H F_succ ((succTerm v1 k1).toFin hv1) ((succTerm v2 k2).toFin hv2)).mp
        (by rwa [FTerm.toFin_map_val, FTerm.toFin_map_val])
      rwa [hset] at hback
    · by_cases heq : v1 = v2
      · subst heq
        simp only [lt_irrefl, true_and, false_or]
        constructor
        · intro hal
          obtain ⟨s, hs⟩ := hal.nonempty
          exact (hsc_iter_le_iff (s ⟨v1, by omega⟩)).mp hs
        · intro hle
          exact Measured.al_all fun s => (hsc_iter_le_iff (s ⟨v1, by omega⟩)).mpr hle
      · have hgt : v2 < v1 := by omega
        simp only [hlt, heq, false_and, or_self, iff_false]
        intro hal
        have hgt_al : (inM hE H).Al n {s : Fin n → Iio c | sc^[k2] (s ⟨v2, by omega⟩) < sc^[k1] (s ⟨v1, by omega⟩)} := by
          have h2 : (inM hE H).Al 2 {s : Fin 2 → Iio c | sc^[k2 + 1] (s 0) ≤ sc^[k1] (s 1)} := by
            change (inM hE H).Al 1 {t : Fin 1 → Iio c | {y : Iio c | sc^[k2 + 1] (sn t y 0) ≤ sc^[k1] (sn t y 1)} ∈ (inM hE H).D}
            refine Measured.al_all fun t => ?_
            exact Filter.mem_of_superset ((inM hE H).tail (sc^[k2 + 1] (t 0))) fun y hy => by
              have hle_y : y ≤ sc^[k1] y := (hsc_iter_le_iff (k1 := 0) (k2 := k1) y).mpr (Nat.zero_le k1)
              simpa [sn, Fin.snoc] using le_trans (le_of_lt hy) hle_y
          let σ : Fin 2 → ULift.{u} ℕ := ![ULift.up v2, ULift.up v1]
          have hσ : StrictMono σ := fun a b hab => by
            fin_cases a <;> fin_cases b
            · exact absurd hab (lt_irrefl _)
            · simpa [σ] using hgt
            · exact absurd hab (by decide)
            · exact absurd hab (lt_irrefl _)
          have hsub1 := hsucc_map (m := 2) (v1 := 0) (v2 := v2) (k := k2 + 1) (by decide) σ rfl
          have hsub2 := hsucc_map (m := 2) (v1 := 1) (v2 := v1) (k := k1) (by decide) σ rfl
          have htle2 : TermLE hE H F_succ (succTerm 0 (k2 + 1)) (succTerm 1 k1) := by
            have h2_iff := termLE_iff_al hE H F_succ
              ((succTerm 0 (k2 + 1)).toFin (hsucc_varsLt (m := 2) (by decide)))
              ((succTerm 1 k1).toFin (hsucc_varsLt (m := 2) (by decide)))
            rw [FTerm.toFin_map_val, FTerm.toFin_map_val] at h2_iff
            rw [h2_iff]
            have hset2 : {s : Fin 2 → Iio c |
                evalOnKappa hE H F_succ ((succTerm 0 (k2 + 1)).toFin (hsucc_varsLt (m := 2) (by decide))) s ≤
                evalOnKappa hE H F_succ ((succTerm 1 k1).toFin (hsucc_varsLt (m := 2) (by decide))) s} =
                {s : Fin 2 → Iio c | sc^[k2 + 1] (s 0) ≤ sc^[k1] (s 1)} := by
              ext s; simp only [mem_setOf_eq]
              have h0 := heval_succ 2 ⟨0, by decide⟩ (k2 + 1) s
              have h1 := heval_succ 2 ⟨1, by decide⟩ k1 s
              exact by rw [h0, h1]
            rw [hset2]; exact h2
          have hev := (evalF_le_iff_termLE hE H F_succ hσ
            ((succTerm 0 (k2 + 1)).toFin (hsucc_varsLt (m := 2) (by decide)))
            ((succTerm 1 k1).toFin (hsucc_varsLt (m := 2) (by decide)))).mpr
            (by rwa [FTerm.toFin_map_val, FTerm.toFin_map_val])
          rw [hsub1, hsub2] at hev
          have hv2' : (succTerm v2 (k2 + 1)).varsLt n := hsucc_varsLt (by omega)
          have hal' := (termLE_iff_al hE H F_succ ((succTerm v2 (k2 + 1)).toFin hv2') ((succTerm v1 k1).toFin hv1)).mp
            (by rwa [FTerm.toFin_map_val, FTerm.toFin_map_val])
          refine hal'.mono fun s hs => ?_
          simp only [mem_setOf_eq] at hs ⊢
          rw [heval_succ n ⟨v2, by omega⟩ (k2 + 1) s, heval_succ n ⟨v1, by omega⟩ k1 s] at hs
          exact lt_of_lt_of_le (hsc_iter_lt (s ⟨v2, by omega⟩) (Nat.lt_succ_self k2)) hs
        obtain ⟨s, hs1, hs2⟩ := (hal.inter hgt_al).nonempty
        exact not_lt_of_ge hs1 hs2
  let dec : DAGTerm × DAGTerm → Bool := fun q =>
    match decodeSuccDAG q.1.2 (q.1.2.length + 1) q.1.1, decodeSuccDAG q.2.2 (q.2.2.length + 1) q.2.1 with
    | some (v1, k1), some (v2, k2) => decide (v1 < v2) || (decide (v1 = v2) && decide (k1 ≤ k2))
    | _, _ => false
  have hdec_comp : Computable dec := by
    have hd1 : Computable (fun q : DAGTerm × DAGTerm => decodeSuccDAG q.1.2 (q.1.2.length + 1) q.1.1) :=
      decodeSuccDAG_computable.comp
        ((Computable.snd.comp Computable.fst).pair
          ((Primrec.succ.to_comp.comp (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.fst))).pair
            (Computable.fst.comp Computable.fst)))
    have hd2 : Computable (fun q : DAGTerm × DAGTerm => decodeSuccDAG q.2.2 (q.2.2.length + 1) q.2.1) :=
      decodeSuccDAG_computable.comp
        ((Computable.snd.comp Computable.snd).pair
          ((Primrec.succ.to_comp.comp (Primrec.list_length.to_comp.comp (Computable.snd.comp Computable.snd))).pair
            (Computable.fst.comp Computable.snd)))
    have hinner : Computable₂ (fun (q : DAGTerm × DAGTerm) (vk1 : ℕ × ℕ) =>
        match decodeSuccDAG q.2.2 (q.2.2.length + 1) q.2.1 with
        | none => false
        | some vk2 => decide (vk1.1 < vk2.1) || (decide (vk1.1 = vk2.1) && decide (vk1.2 ≤ vk2.2))) := by
      have hcmp : Computable₂ (fun (x : (DAGTerm × DAGTerm) × (ℕ × ℕ)) (vk2 : ℕ × ℕ) =>
          decide (x.2.1 < vk2.1) || (decide (x.2.1 = vk2.1) && decide (x.2.2 ≤ vk2.2))) :=
        (computable_or_bool
          (computable_nat_lt (Computable.fst.comp (Computable.snd.comp Computable.fst)) (Computable.fst.comp Computable.snd))
          (computable_and_bool
            (computable_eq (Computable.fst.comp (Computable.snd.comp Computable.fst)) (Computable.fst.comp Computable.snd))
            (computable_nat_le (Computable.snd.comp (Computable.snd.comp Computable.fst)) (Computable.snd.comp Computable.snd)))).to₂
      exact (Computable.option_casesOn (hd2.comp Computable.fst) (.const false) hcmp).of_eq (fun x => by
        cases decodeSuccDAG x.1.2.2 (x.1.2.2.length + 1) x.1.2.1 <;> rfl) |>.to₂
    exact (Computable.option_casesOn hd1 (.const false) hinner).of_eq fun q => by
      dsimp only [dec]
      cases decodeSuccDAG q.1.2 (q.1.2.length + 1) q.1.1 <;> rfl
  refine computablePred_of hdec_comp fun ⟨d1, d2⟩ => ?_
  dsimp only [dec]
  cases h1 : decodeSuccDAG d1.2 (d1.2.length + 1) d1.1 with
  | none =>
    simp only [Bool.false_eq_true, false_iff]
    rintro ⟨t1, _, ht1, _, _⟩
    obtain ⟨v, k, hv, _⟩ := (decodeSuccDAG_iff d1.2 _ _ t1).mp ht1
    rw [h1] at hv; cases hv
  | some vk1 =>
    rcases vk1 with ⟨v1, k1⟩
    cases h2 : decodeSuccDAG d2.2 (d2.2.length + 1) d2.1 with
    | none =>
      simp only [Bool.false_eq_true, false_iff]
      rintro ⟨_, t2, _, ht2, _⟩
      obtain ⟨v, k, hv, _⟩ := (decodeSuccDAG_iff d2.2 _ _ t2).mp ht2
      rw [h2] at hv; cases hv
    | some vk2 =>
      rcases vk2 with ⟨v2, k2⟩
      simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      rw [← htermLE_succ v1 k1 v2 k2]
      constructor
      · intro htle
        exact ⟨succTerm v1 k1, succTerm v2 k2, (decodeSuccDAG_iff d1.2 _ _ _).mpr ⟨v1, k1, h1, rfl⟩,
          (decodeSuccDAG_iff d2.2 _ _ _).mpr ⟨v2, k2, h2, rfl⟩, htle⟩
      · rintro ⟨t1, t2, ht1, ht2, htle⟩
        obtain ⟨v1', k1', hv1', rfl⟩ := (decodeSuccDAG_iff d1.2 _ _ t1).mp ht1
        obtain ⟨v2', k2', hv2', rfl⟩ := (decodeSuccDAG_iff d2.2 _ _ t2).mp ht2
        rw [h1] at hv1'; cases hv1'
        rw [h2] at hv2'; cases hv2'
        exact htle

/-- `place c` is a limit ordinal (since the normal measure on `Iio c` is nonprincipal). -/
theorem place_isSuccLimit {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) :
    Order.IsSuccLimit (place c) := by
  have hne : Nonempty (Iio c) := by
    obtain ⟨s, _⟩ := (Measured.al_all (M := inM hE H) (k := 1) (T := Set.univ) fun _ => trivial).nonempty
    exact ⟨s 0⟩
  obtain ⟨x0⟩ := hne
  refine ⟨fun h => not_lt_of_ge (h (zero_le (a := place c))) (lt_of_le_of_lt (Ordinal.zero_le _) ((Ordinal.typein_lt_typein (· < ·)).mpr x0.2)), ?_⟩
  intro a ha
  have hlt : a < place c := ha.1
  have ha_lt_type : a < Ordinal.type (· < · : A → A → Prop) := lt_trans hlt (Ordinal.typein_lt_type _ c)
  let xA : A := Ordinal.enum (· < ·) ⟨a, ha_lt_type⟩
  have hxA_eq : place xA = a := Ordinal.typein_enum (· < ·) ⟨a, ha_lt_type⟩
  have hxA_lt : xA < c := (Ordinal.typein_lt_typein (· < ·)).mp (hxA_eq.symm ▸ hlt)
  have htail : (inM hE H).Al 1 {s : Fin 1 → Iio c | (⟨xA, hxA_lt⟩ : Iio c) < s 0} :=
    (inM hE H).tail ⟨xA, hxA_lt⟩
  obtain ⟨s, hs⟩ := htail.nonempty
  have h1 : a < place (s 0).1 := hxA_eq ▸ (Ordinal.typein_lt_typein (· < ·)).mpr hs
  have h2 : place (s 0).1 < place c := (Ordinal.typein_lt_typein (· < ·)).mpr (s 0).2
  exact ha.2 h1 h2

open Rel in
/-- Hereditarily finite sets lie in `Lev V (place c)` (since `place c` is a limit ordinal). -/
theorem hf_lev_kap {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) {x : ZFSet.{u}} (h : Hf x) :
    x ∈ Lev V (place c) := by
  have l : Order.IsSuccLimit (place c) := place_isSuccLimit hE H
  induction h with
  | empty =>
    obtain ⟨s, hs, e⟩ := lev_cut (V := V) (a := (0 : Ordinal.{u})) (eq' 0 0 : F 1) Fin.elim0
    have : s = ∅ := (ZFSet.eq_empty s).mpr fun z hz => by
      obtain ⟨k, -⟩ := (e z).mp hz
      obtain ⟨b, hb, -⟩ := mem_lev.mp k
      exact absurd hb not_lt_zero
    exact lev_mono (l.succ_lt l.bot_lt).le (this ▸ hs)
  | @insert x y _ _ hx hy =>
    rw [lev_limit l] at hx hy
    simp only [mem_iUnion, mem_Iio, exists_prop] at hx hy
    obtain ⟨a, ha, hx⟩ := hx
    obtain ⟨b, hb, hy⟩ := hy
    have hx := lev_mono (V := V) (le_max_left a b) hx
    have hy := lev_mono (V := V) (le_max_right a b) hy
    obtain ⟨s, hs, e⟩ := lev_cut (V := V) (a := max a b) (or' (eq' 2 0) (mem' 2 1) : F 3) ![⟨x, hx⟩, ⟨y, hy⟩]
    have : s = insert x y := by
      ext z
      rw [e, ZFSet.mem_insert_iff]
      constructor
      · rintro ⟨h, k⟩
        rw [In', tr_or] at k
        exact k.imp (congrArg Subtype.val) id
      · intro h
        have hz : z ∈ Lev V (max a b) := h.elim (fun e => e ▸ hx) fun h => lev_transitive (V := V) _ _ hy _ h
        refine ⟨hz, ?_⟩; rw [In', tr_or]
        exact h.imp (fun e => Subtype.ext e) id
    rw [← this]
    exact lev_mono (l.succ_lt (max_lt ha hb)).le hs

open Rel in
/-- **Negative Example**: there is a 3-function list `F_halt = [0, succ, f_halt]` in `L_δ[V]`
(coding the r.e. halting predicate `Kv 0`) for which `(closedFnLevelGood hE H F_halt).Passes` fails. -/
theorem closedFnLevelGood_halt_not_passes {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) :
    ∃ F_halt : FnList hE H [0, 1, 1], ¬ (closedFnLevelGood hE H F_halt).Passes := by
  classical
  have hV := ((normalAt_iff hE).mp H).1
  have m := ((normalAt_iff hE).mp H).2
  have hlimA : Order.IsSuccLimit (typeLT A) := by
    obtain ⟨h0, h⟩ := (lim_iff' _).mp (hE.closed (pos_type c)).1
    refine ⟨fun h => absurd (h (zero_le (a := typeLT A))) (not_le_of_gt h0), fun a k => ?_⟩
    obtain ⟨z, h1, h2⟩ := h a k.1
    exact k.2 h2 h1
  have hlimK : Order.IsSuccLimit (place c) := place_isSuccLimit hE H
  -- `W := Lev V (place c)` as a set in `Lev V (typeLT A)`
  obtain ⟨W, hW_lev_succ, hW_mem⟩ := lev_cut (V := V) (a := place c) (eq' 0 0 : F 1) Fin.elim0
  have hW_lev : W ∈ Lev V (typeLT A) :=
    lev_mono (hlimA.succ_lt (typein_lt_type _ c)).le hW_lev_succ
  have hW_iff : ∀ z, z ∈ W ↔ z ∈ Lev V (place c) := fun z => by
    rw [hW_mem]
    simp [In', tr_eq]
  -- Get bounded formula `φ : Fm 2` representing `Kv 0`
  obtain ⟨φ, hφ⟩ := exists_fm.{u} (kv_re 0)
  -- Build `G : (Fin 1 → Iio c) → ZFSet` via `sfun_skolem`:
  -- `G ![x] = num 1` if `∃ d ∈ W, φ.Sat (ZV V) ![x, d]`, else `num 0`.
  have v (i : Fin 4) : Vr.{u + 1} 4 fun _ x => x i := ⟨i, fun _ _ => rfl⟩
  have hφ_bd : Bd.{u + 1} 4 fun S x => ∃ d, S.E d (x 0) ∧ φ.Sat S ![x 2, d] := by
    have hsb : Bd.{u + 1} 5 fun S y => φ.Sat S ![y 2, y 4] :=
      (Bd.sub (Q := fun S z => φ.Sat S z) ⟨φ, fun _ _ => Iff.rfl⟩
        (f := ![fun _ y => y 2, fun _ y => y 4])
        (Fin.cases ⟨2, fun _ _ => rfl⟩ (Fin.cases ⟨4, fun _ _ => rfl⟩ fun i => i.elim0))).congr
        fun S y => iff_of_eq (congrArg _ (funext (Fin.cases rfl (Fin.cases rfl fun i => i.elim0))))
    exact Bd.ex (Q := fun S x d => φ.Sat S ![x 2, d]) (v 0) (hsb.congr fun S y => by
      simp [sn, Fin.init])
  have he1_bd : Bd.{u + 1} 4 fun S x => ∃ z, S.E z (x 3) ∧ (S.Emp z ∧ S.Suc z (x 3)) :=
    Bd.ex (Q := fun S x z => S.Emp z ∧ S.Suc z (x 3)) (v 3)
      ((bd_emp .last).and (bd_suc .last (v 3).up))
  have he1_iff : ∀ y : ZFSet.{u}, (∃ z, (ZV V).E z y ∧ ((ZV V).Emp z ∧ (ZV V).Suc z y)) ↔ y = num 1 := fun y => by
    constructor
    · rintro ⟨z, -, h1, h2⟩; rw [sucZ.mp h2, empZ.mp h1]; rfl
    · rintro rfl; exact ⟨num 0, mem_num.mpr ⟨0, one_pos, rfl⟩, empZ.mpr rfl, sucZ.mpr rfl⟩
  have hR_bd : Bd.{u + 1} 4 fun S x =>
      S.E (x 3) (x 1) ∧
        (((∃ z, S.E z (x 3) ∧ (S.Emp z ∧ S.Suc z (x 3))) ∧ (∃ d, S.E d (x 0) ∧ φ.Sat S ![x 2, d])) ∨
         (S.Emp (x 3) ∧ ¬ (∃ d, S.E d (x 0) ∧ φ.Sat S ![x 2, d]))) :=
    (Bd.mem (v 3) (v 1)).and ((he1_bd.and hφ_bd).or ((bd_emp (v 3)).and hφ_bd.not))
  have hnum_lt_kap : ∀ n : ℕ, num n ∈ (place c).toZFSet := fun n => by
    have hn_eq : num n = (n : Ordinal.{u}).toZFSet := by
      induction n with
      | zero => exact Ordinal.toZFSet_zero.symm
      | succ k ih =>
        change insert (num k) (num k) = ((k : Ordinal.{u}) + 1).toZFSet
        rw [ih, ← Order.succ_eq_add_one, Ordinal.toZFSet_succ]
    rw [hn_eq, Ordinal.toZFSet_mem_toZFSet_iff]
    induction n with
    | zero => exact hlimK.bot_lt
    | succ k ih =>
      rw [Nat.cast_succ, ← Order.succ_eq_add_one]
      exact hlimK.succ_lt ih
  have hF_sf : ∀ i : Fin 3, SFun V
      ((![fun _ : Fin 1 → Iio c => W,
          fun _ : Fin 1 → Iio c => (place c).toZFSet,
          fun s : Fin 1 → Iio c => (place (s 0).1).toZFSet] : Fin 3 → (Fin 1 → Iio c) → ZFSet.{u}) i) := by
    intro i
    fin_cases i
    · exact sfun_const hV hE m hW_lev
    · exact sfun_const hV hE m (lev_kap hE)
    · exact sfun_ord hV hE ((inM hE H).coord 0)
  obtain ⟨G, hG_sf, hG_spec⟩ := sfun_skolem hV hE m hF_sf c hR_bd
  have hG_val : ∀ s : Fin 1 → Iio c,
      G s ∈ (place c).toZFSet ∧
        ((G s = num 1 ∧ ∃ d ∈ W, φ.Sat (ZV V) ![(place (s 0).1).toZFSet, d]) ∨
         (G s = num 0 ∧ ¬ ∃ d ∈ W, φ.Sat (ZV V) ![(place (s 0).1).toZFSet, d])) := by
    intro s
    have hex : ∃ y ∈ Lev V (place c),
        (y ∈ (place c).toZFSet ∧
          (((∃ z, z ∈ y ∧ ((ZV V).Emp z ∧ (ZV V).Suc z y)) ∧ (∃ d, d ∈ W ∧ φ.Sat (ZV V) ![(place (s 0).1).toZFSet, d])) ∨
           ((ZV V).Emp y ∧ ¬ (∃ d, d ∈ W ∧ φ.Sat (ZV V) ![(place (s 0).1).toZFSet, d])))) := by
      by_cases hsat : ∃ d ∈ W, φ.Sat (ZV V) ![(place (s 0).1).toZFSet, d]
      · refine ⟨num 1, hf_lev_kap hE H (hf_num 1), hnum_lt_kap 1, .inl ⟨(he1_iff _).mpr rfl, hsat⟩⟩
      · refine ⟨num 0, hf_lev_kap hE H (hf_num 0), hnum_lt_kap 0, .inr ⟨empZ.mpr rfl, hsat⟩⟩
    have hspec := hG_spec s hex
    refine ⟨hspec.1, hspec.2.imp (fun h => ⟨(he1_iff _).mp h.1, h.2⟩) (fun h => ⟨empZ.mp h.1, h.2⟩)⟩
  obtain ⟨f_halt, hf_halt_mem, hf_halt_eq⟩ := fn_of_sfun hV hE m hG_sf (fun s => (hG_val s).1)
  -- Constants `ord0 : Iio c` (representing `num 0`) and `sc` (successor on `Iio c`)
  obtain ⟨ord0, hord0_eq⟩ := mem_kap.mp (hnum_lt_kap 0)
  obtain ⟨sc, hsc_mem, hsc_prop⟩ := ex_fn_succ (inM hE H) (inM_choice hE H)
  let F_halt : FnList hE H [0, 1, 1] := {
    fn := fun r => match r with
      | ⟨0, _⟩ => fun _ => ord0
      | ⟨1, _⟩ => fun s => sc (s ⟨0, by decide⟩)
      | ⟨2, _⟩ => f_halt
    mem := fun r => match r with
      | ⟨0, _⟩ => inM_const hE H ord0
      | ⟨1, _⟩ => hsc_mem
      | ⟨2, _⟩ => hf_halt_mem
  }
  refine ⟨F_halt, fun hPass => ?_⟩
  rw [closedFnLevel_good_passes_iff] at hPass
  obtain ⟨decLE, hdec_comp, hdec_iff⟩ := ComputablePred.computable_iff.mp hPass
  have hdec_spec : ∀ q, decLE q = true ↔ DAGTermLE hE H F_halt q := fun q => by
    have := congrFun hdec_iff q
    exact by rw [this]
  -- Show `(place (sc^[n] ord0).1).toZFSet = num n` for every `n : ℕ`
  have hord_num : ∀ n : ℕ, (place (sc^[n] ord0).1).toZFSet = num n := by
    intro n
    induction n with
    | zero => exact hord0_eq.symm
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨x_k1, hx_k1⟩ := mem_kap.mp (hnum_lt_kap (k + 1))
      have hlt_k : (sc^[k] ord0) < x_k1 := by
        change (sc^[k] ord0).1 < x_k1.1
        rw [← place_lt, ← Ordinal.toZFSet_mem_toZFSet_iff, ih, ← hx_k1]
        exact mem_num.mpr ⟨k, Nat.lt_succ_self k, rfl⟩
      have hle_sc : sc (sc^[k] ord0) ≤ x_k1 := (hsc_prop (sc^[k] ord0)).2 x_k1 hlt_k
      have hgt_k : (sc^[k] ord0) < sc (sc^[k] ord0) := (hsc_prop (sc^[k] ord0)).1
      have hmem_le : (place (sc (sc^[k] ord0)).1).toZFSet = num (k + 1) := by
        rcases eq_or_lt_of_le hle_sc with heq | hlt
        · rw [heq, ← hx_k1]
        · exfalso
          have h1 : (place (sc (sc^[k] ord0)).1).toZFSet ∈ num (k + 1) := by
            rw [hx_k1, Ordinal.toZFSet_mem_toZFSet_iff]; exact place_lt.mpr hlt
          obtain ⟨j, hj, hj_eq⟩ := mem_num.mp h1
          have h2 : num k ∈ num j := by
            rw [← ih, ← hj_eq, Ordinal.toZFSet_mem_toZFSet_iff]; exact place_lt.mpr hgt_k
          obtain ⟨i, hi, hi_eq⟩ := mem_num.mp h2
          have := num_inj hi_eq
          omega
      exact hmem_le
  -- Build computable DAG terms `t_one` and `t_halt n`
  let nodesN : ℕ → List DAGNode := fun n =>
    (Sum.inr (0, [])) :: ((List.range n).map (fun k => Sum.inr (1, [k]))) ++ [Sum.inr (2, [n])]
  let tOne : DAGTerm := (1, [Sum.inr (0, []), Sum.inr (1, [0])])
  let tHalt : ℕ → DAGTerm := fun n => (n + 1, nodesN n)
  -- Ground `FTerm`s corresponding to `tOne` and `tHalt n`
  let fZero : FTerm [0, 1, 1] ℕ := .app ⟨0, by decide⟩ Fin.elim0
  let fNum : ℕ → FTerm [0, 1, 1] ℕ := fun n =>
    Nat.rec fZero (fun _ prev => .app ⟨1, by decide⟩ (fun _ => prev)) n
  let fHalt : ℕ → FTerm [0, 1, 1] ℕ := fun n => .app ⟨2, by decide⟩ (fun _ => fNum n)
  have hdec_tOne : dagToFTerm [0, 1, 1] tOne.2 (tOne.2.length + 1) tOne.1 = some (fNum 1) := by
    simp [tOne, dagToFTerm, seqFin, fNum, fZero]
    funext j; fin_cases j; rfl
  have hdec_nodesN : ∀ n k (hk : k ≤ n), dagToFTerm [0, 1, 1] (nodesN n) (k + 1) k = some (fNum k) := by
    intro n k
    induction k with
    | zero =>
      intro _
      simp [nodesN, dagToFTerm, seqFin, fNum, fZero]
    | succ k ih =>
      intro hk
      unfold dagToFTerm
      have hget : (nodesN n)[k + 1]? = some (Sum.inr (1, [k])) := by
        simp only [nodesN]
        rw [List.getElem?_append_left (by simp; omega), List.getElem?_cons_succ, List.getElem?_map, List.getElem?_range (by omega)]
        rfl
      rw [hget]
      simp only [List.length_cons, List.length_nil, Nat.one_lt_succ_succ, ↓reduceDIte, List.get_eq_getElem,
        Fin.val_one, List.getElem_cons_succ, List.getElem_cons_zero, Option.map_eq_some_iff]
      refine ⟨fun _ => fNum k, (seqFin_eq_some_iff).mpr fun j => ?_, rfl⟩
      fin_cases j
      exact ih (by omega)
  have hdec_tHalt : ∀ n, dagToFTerm [0, 1, 1] (tHalt n).2 ((tHalt n).2.length + 1) (tHalt n).1 = some (fHalt n) := by
    intro n
    have hlen : (nodesN n).length = n + 2 := by simp [nodesN]
    dsimp only [tHalt]
    rw [hlen]
    unfold dagToFTerm
    have hget : (nodesN n)[n + 1]? = some (Sum.inr (2, [n])) := by
      simp only [nodesN]
      rw [List.getElem?_append_right (by simp)]
      simp
    rw [hget]
    simp only [List.length_cons, List.length_nil, Nat.lt_succ_self, ↓reduceDIte, List.get_eq_getElem,
      Fin.val_two, List.getElem_cons_succ, List.getElem_cons_zero, Option.map_eq_some_iff]
    refine ⟨fun _ => fNum n, (seqFin_eq_some_iff).mpr fun j => ?_, rfl⟩
    fin_cases j
    exact dagToFTerm_mono [0, 1, 1] (nodesN n) (by omega) (hdec_nodesN n n le_rfl)
  -- `nodesN` is computable
  have hnodesN_comp : Computable nodesN := by
    unfold nodesN
    have hmap : Computable (fun n : ℕ => ((List.range n).map (fun k => (Sum.inr (1, [k]) : DAGNode)))) :=
      computable_list_map computable_list_range
        (computable_sum_inr.comp ((Computable.const 1).pair (Primrec.list_cons.to_comp.comp Computable.snd (.const []))))
    have hlast : Computable (fun n : ℕ => ([Sum.inr (2, [n])] : List DAGNode)) :=
      Primrec.list_cons.to_comp.comp
        (computable_sum_inr.comp ((Computable.const 2).pair (Primrec.list_cons.to_comp.comp .id (.const []))))
        (.const [])
    exact Primrec.list_cons.to_comp.comp (.const (Sum.inr (0, [])))
      (Primrec.list_append.to_comp.comp hmap hlast)
  let t : ℕ → Bool := fun n => decLE (tOne, tHalt n)
  have ht_comp : Computable t :=
    hdec_comp.comp ((Computable.const tOne).pair ((Primrec.succ.to_comp).pair hnodesN_comp))
  -- Evaluate `fNum n` and `fHalt n` on `Fin 0 → Iio c`
  have hfNum_vars : ∀ n, (fNum n).varsLt 0 := fun n => by
    induction n with
    | zero => intro k; exact k.elim0
    | succ k ih => intro _; exact ih
  have hfHalt_vars : ∀ n, (fHalt n).varsLt 0 := fun n _ => hfNum_vars n
  have heval_fNum : ∀ n s, evalOnKappa hE H F_halt ((fNum n).toFin (hfNum_vars n)) s = sc^[n] ord0 := by
    intro n s
    induction n with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact congrArg sc ih
  have heval_fHalt : ∀ n s, evalOnKappa hE H F_halt ((fHalt n).toFin (hfHalt_vars n)) s = f_halt ![sc^[n] ord0] := by
    intro n s
    change f_halt (fun _ => evalOnKappa hE H F_halt ((fNum n).toFin (hfNum_vars n)) s) = _
    congr 1; funext j; fin_cases j
    exact heval_fNum n s
  have hsep_iff : ∀ n, t n = true ↔ sc ord0 ≤ f_halt ![sc^[n] ord0] := fun n => by
    dsimp only [t]
    rw [hdec_spec]
    constructor
    · rintro ⟨t1, t2, ht1, ht2, htle⟩
      have e1 : t1 = fNum 1 := Option.some.inj (ht1.symm.trans hdec_tOne)
      have e2 : t2 = fHalt n := Option.some.inj (ht2.symm.trans (hdec_tHalt n))
      subst e1; subst e2
      have hal := (termLE_iff_al hE H F_halt ((fNum 1).toFin (hfNum_vars 1)) ((fHalt n).toFin (hfHalt_vars n))).mp
        (by rwa [FTerm.toFin_map_val, FTerm.toFin_map_val])
      change evalOnKappa hE H F_halt ((fNum 1).toFin (hfNum_vars 1)) Fin.elim0 ≤
        evalOnKappa hE H F_halt ((fHalt n).toFin (hfHalt_vars n)) Fin.elim0 at hal
      rwa [heval_fNum 1, heval_fHalt n] at hal
    · intro hle
      refine ⟨fNum 1, fHalt n, hdec_tOne, hdec_tHalt n, ?_⟩
      have hal : (inM hE H).Al 0 {s : Fin 0 → Iio c |
          evalOnKappa hE H F_halt ((fNum 1).toFin (hfNum_vars 1)) s ≤
          evalOnKappa hE H F_halt ((fHalt n).toFin (hfHalt_vars n)) s} := by
        change evalOnKappa hE H F_halt ((fNum 1).toFin (hfNum_vars 1)) Fin.elim0 ≤
          evalOnKappa hE H F_halt ((fHalt n).toFin (hfHalt_vars n)) Fin.elim0
        rwa [heval_fNum 1, heval_fHalt n]
      have := (termLE_iff_al hE H F_halt ((fNum 1).toFin (hfNum_vars 1)) ((fHalt n).toFin (hfHalt_vars n))).mpr hal
      rwa [FTerm.toFin_map_val, FTerm.toFin_map_val] at this
  -- Apply `kv_no_sep`!
  refine kv_no_sep ht_comp (fun n hn0 => ?_) (fun n hn1 => ?_)
  · rw [hsep_iff]
    obtain ⟨d, hd_hf, hd_sat⟩ := (hφ n).2 hn0
    have hsatW : ∃ d ∈ W, φ.Sat (ZV V) ![(place (sc^[n] ord0).1).toZFSet, d] :=
      ⟨d, (hW_iff d).mpr (hf_lev_kap hE H hd_hf), by rw [hord_num n]; exact hd_sat V⟩
    have hval := (hG_val ![sc^[n] ord0]).2.resolve_right (fun h => h.2 hsatW)
    have hfeq : (place (f_halt ![sc^[n] ord0]).1).toZFSet = num 1 := by
      rw [← hf_halt_eq ![sc^[n] ord0]]; exact hval.1
    have hsc1 : (place (sc ord0).1).toZFSet = num 1 := hord_num 1
    exact le_of_eq (Subtype.ext (place_inj (Ordinal.toZFSet_injective (hsc1.trans hfeq.symm))))
  · by_contra hne
    have htrue : t n = true := by cases ht : t n with | true => rfl | false => exact absurd ht hne
    have hle := (hsep_iff n).mp htrue
    rcases (hG_val ![sc^[n] ord0]).2 with ⟨_, d, hdW, hsat⟩ | ⟨hG0, _⟩
    · simp only [Matrix.cons_val_zero] at hsat
      rw [hord_num n] at hsat
      exact kv_unique ((hφ n).1 V d hsat) hn1
    · have hfeq : (place (f_halt ![sc^[n] ord0]).1).toZFSet = num 0 := by
        rw [← hf_halt_eq ![sc^[n] ord0]]; exact hG0
      have hsc1 : (place (sc ord0).1).toZFSet = num 1 := hord_num 1
      have hlt : f_halt ![sc^[n] ord0] < sc ord0 := by
        rw [← place_lt, ← Ordinal.toZFSet_mem_toZFSet_iff, hfeq, hsc1]
        exact mem_num.mpr ⟨0, one_pos, rfl⟩
      exact not_lt_of_ge hle hlt

end Examples

/-! ### Section 6: What the calculus sees of the measure `V` -/

section MeasureVisibility

/-- **Question 4 (Invariance under `TermLE`-equivalence)**:
if two normal measures `V, V'` on measurable cardinals `κ, κ'` agree on `TermLE` for `F, F'`,
then they have the exact same occurring closed patterns in every world `I`, the exact same order
between least-copy values in every `Good` world, and identical `Passes` status. -/
theorem same_termLE_same_calculus
    {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    {A' : Type u} [LinearOrder A'] [WellFoundedLT A'] {c' : A'} {V' : Set ZFSet.{u}}
    (hE' : Ample (typeLT A')) (H' : NormalAt V' (place c') (typeLT A'))
    {ar : List ℕ} (F : FnList hE H ar) (F' : FnList hE' H' ar)
    (hEq : ∀ t u : FTerm ar ℕ, TermLE hE H F t u ↔ TermLE hE' H' F' t u) :
    (∀ (w : Ix.{u}) (p : FnPat),
      (closedFnLevel hE H F).Occurs p w ↔ (closedFnLevel hE' H' F').Occurs p w) ∧
    (∀ (w : GoodIx.{u}) (p q : FnPat)
      (cp : Fin p.1 → TermHull hE H F w.I) (cq : Fin q.1 → TermHull hE H F w.I)
      (cp' : Fin p.1 → TermHull hE' H' F' w.I) (cq' : Fin q.1 → TermHull hE' H' F' w.I),
      (closedFnLevelGood hE H F).LeastCopy p w cp →
      (closedFnLevelGood hE H F).LeastCopy q w cq →
      (closedFnLevelGood hE' H' F').LeastCopy p w cp' →
      (closedFnLevelGood hE' H' F').LeastCopy q w cq' →
      ∀ i j, cp i ≤ cq j ↔ cp' i ≤ cq' j) ∧
    ((closedFnLevelGood hE H F).Passes ↔ (closedFnLevelGood hE' H' F').Passes) := by
  classical
  have hOcc : ∀ (w : Ix.{u}) (p : FnPat),
      (closedFnLevel hE H F).Occurs p w ↔ (closedFnLevel hE' H' F').Occurs p w := by
    intro w p
    -- Helper: one direction transfers any copy of a closed pattern via `resolvePat_spec` and `hEq`
    have dir : ∀ {B : Type u} [LinearOrder B] [WellFoundedLT B] {b : B} {U : Set ZFSet.{u}}
        (hEB : Ample (typeLT B)) (HB : NormalAt U (place b) (typeLT B))
        {B' : Type u} [LinearOrder B'] [WellFoundedLT B'] {b' : B'} {U' : Set ZFSet.{u}}
        (hEB' : Ample (typeLT B')) (HB' : NormalAt U' (place b') (typeLT B'))
        (FB : FnList hEB HB ar) (FB' : FnList hEB' HB' ar),
        (∀ t u, TermLE hEB HB FB t u ↔ TermLE hEB' HB' FB' t u) →
        (closedFnLevel hEB HB FB).Occurs p w → (closedFnLevel hEB' HB' FB').Occurs p w := by
      intro B _ _ b U hEB HB B' _ _ b' U' hEB' HB' FB FB' hE_lr ⟨d, hcl, hd⟩
      unfold IsClosed at hcl
      cases hres : resolvePat ar p with
      | none => simp [hres] at hcl
      | some rn =>
        obtain ⟨tm, hlt, _, hcop⟩ := resolvePat_spec hEB HB FB hres
        obtain ⟨σ, hσ, hdeq⟩ := hcop hd
        let d' : Fin p.1 → TermHull hEB' HB' FB' w.I :=
          fun k => ⟨evalF hEB' HB' FB' w.I ((tm k).toFin (hlt k) |>.map σ), ⟨_, rfl⟩⟩
        refine ⟨d', by unfold IsClosed; rw [hres]; rfl, ?_, ?_, ?_⟩
        · intro x y hxy
          have hlt_d := hd.1 hxy
          rw [hdeq x, hdeq y] at hlt_d
          have h1 := (evalF_le_iff_termLE_varsLt hEB' HB' FB' hσ (hlt x) (hlt y)).mpr
            ((hE_lr _ _).mp ((evalF_le_iff_termLE_varsLt hEB HB FB hσ (hlt x) (hlt y)).mp (le_of_lt hlt_d)))
          refine lt_of_le_of_ne h1 fun heq => not_le_of_gt hlt_d ?_
          exact (evalF_le_iff_termLE_varsLt hEB HB FB hσ (hlt y) (hlt x)).mpr
            ((hE_lr _ _).mpr ((evalF_le_iff_termLE_varsLt hEB' HB' FB' hσ (hlt y) (hlt x)).mp (le_of_eq heq.symm)))
        · intro k
          have hk := hd.2.1 k
          cases htag : p.2.1.getD k.1 none with
          | none => trivial
          | some bb =>
            rw [htag] at hk
            cases bb with
            | true =>
              rw [hdeq k] at hk
              obtain ⟨v, hv1, hv2⟩ := (evalF_isPt_iff hEB HB FB hσ ((tm k).toFin (hlt k))).mp hk
              exact (evalF_isPt_iff hEB' HB' FB' hσ ((tm k).toFin (hlt k))).mpr
                ⟨v, (hE_lr _ _).mp hv1, (hE_lr _ _).mp hv2⟩
            | false =>
              rw [hdeq k] at hk
              intro hpt
              obtain ⟨v, hv1, hv2⟩ := (evalF_isPt_iff hEB' HB' FB' hσ ((tm k).toFin (hlt k))).mp hpt
              exact hk ((evalF_isPt_iff hEB HB FB hσ ((tm k).toFin (hlt k))).mpr
                ⟨v, (hE_lr _ _).mpr hv1, (hE_lr _ _).mpr hv2⟩)
        · intro e he
          obtain ⟨hr, hlen_e, hargs_lt, hres_lt, heq⟩ := hd.2.2 e he
          refine ⟨hr, hlen_e, hargs_lt, hres_lt, ?_⟩
          let appTm : FTerm ar ℕ := .app ⟨e.1, hr⟩ (fun l => tm ⟨e.2.1.getD l.1 0, hargs_lt l⟩)
          have happ_lt : appTm.varsLt rn.1 := fun l => hlt ⟨e.2.1.getD l.1 0, hargs_lt l⟩
          have heq_B : evalF hEB HB FB w.I ((appTm.toFin happ_lt).map σ) =
              evalF hEB HB FB w.I ((tm ⟨e.2.2, hres_lt⟩).toFin (hlt _) |>.map σ) := by
            rw [← hdeq ⟨e.2.2, hres_lt⟩]
            convert heq using 1
            change opF _ _ _ _ _ (fun l => evalF _ _ _ _ _) = _
            congr 1; funext l; exact (hdeq ⟨e.2.1.getD l.1 0, hargs_lt l⟩).symm
          exact le_antisymm
            ((evalF_le_iff_termLE_varsLt hEB' HB' FB' hσ happ_lt (hlt _)).mpr
              ((hE_lr _ _).mp ((evalF_le_iff_termLE_varsLt hEB HB FB hσ happ_lt (hlt _)).mp (le_of_eq heq_B))))
            ((evalF_le_iff_termLE_varsLt hEB' HB' FB' hσ (hlt _) happ_lt).mpr
              ((hE_lr _ _).mp ((evalF_le_iff_termLE_varsLt hEB HB FB hσ (hlt _) happ_lt).mp (le_of_eq heq_B.symm))))
    exact ⟨dir hE H hE' H' F F' hEq, dir hE' H' hE H F' F (fun t u => (hEq t u).symm)⟩
  have hLeast : ∀ (w : GoodIx.{u}) (p q : FnPat)
      (cp : Fin p.1 → TermHull hE H F w.I) (cq : Fin q.1 → TermHull hE H F w.I)
      (cp' : Fin p.1 → TermHull hE' H' F' w.I) (cq' : Fin q.1 → TermHull hE' H' F' w.I),
      (closedFnLevelGood hE H F).LeastCopy p w cp →
      (closedFnLevelGood hE H F).LeastCopy q w cq →
      (closedFnLevelGood hE' H' F').LeastCopy p w cp' →
      (closedFnLevelGood hE' H' F').LeastCopy q w cq' →
      ∀ i j, cp i ≤ cq j ↔ cp' i ≤ cq' j := by
    intro w p q cp cq cp' cq' hcp hcq hcp' hcq' i j
    have hclp := hcp.1.1; have hclq := hcq.1.1
    unfold IsClosed at hclp hclq
    cases hresp : resolvePat ar p with
    | none => simp [hresp] at hclp
    | some rnp =>
      cases hresq : resolvePat ar q with
      | none => simp [hresq] at hclq
      | some rnq =>
        rcases rnp with ⟨rp, nodesp⟩
        rcases rnq with ⟨rq, nodesq⟩
        obtain ⟨_, hrp_eq, _, _, _⟩ := resolvePat_eq_some_inv hresp
        obtain ⟨_, hrq_eq, _, _, _⟩ := resolvePat_eq_some_inv hresq
        subst hrp_eq; subst hrq_eq
        obtain ⟨tmp1, hltp1, hdecp1, hcopp1⟩ := resolvePat_spec hE H F hresp
        obtain ⟨tmq1, hltq1, hdecq1, hcopq1⟩ := resolvePat_spec hE H F hresq
        obtain ⟨tmp2, hltp2, hdecp2, hcopp2⟩ := resolvePat_spec hE' H' F' hresp
        obtain ⟨tmq2, hltq2, hdecq2, hcopq2⟩ := resolvePat_spec hE' H' F' hresq
        obtain ⟨σp, hσp, _⟩ := hcopp1 hcp.1.2
        obtain ⟨σq, hσq, _⟩ := hcopq1 hcq.1.2
        let M := max (ptRank p.2.1 p.1) (ptRank q.2.1 q.1)
        have hhasM : MainBench.Has w.I M := by
          by_cases hle : ptRank p.2.1 p.1 ≤ ptRank q.2.1 q.1
          · rw [show M = ptRank q.2.1 q.1 from max_eq_right hle]; exact ⟨σq, hσq⟩
          · rw [show M = ptRank p.2.1 p.1 from max_eq_left (le_of_not_ge hle)]; exact ⟨σp, hσp⟩
        obtain ⟨ιM, hιM, hιM_min⟩ := exists_least_strictMono w.good hhasM
        have heval_least : ∀ {B : Type u} [LinearOrder B] [WellFoundedLT B] {b : B} {U : Set ZFSet.{u}}
            (hEB : Ample (typeLT B)) (HB : NormalAt U (place b) (typeLT B))
            (FB : FnList hEB HB ar) {p0 : FnPat}
            (hM : ptRank p0.2.1 p0.1 ≤ M)
            {c0 : Fin p0.1 → TermHull hEB HB FB w.I}
            (hc0 : (closedFnLevelGood hEB HB FB).LeastCopy p0 w c0)
            (tm0 : Fin p0.1 → FTerm ar ℕ) (hlt0 : ∀ k, (tm0 k).varsLt (ptRank p0.2.1 p0.1))
            (hcop0 : ∀ {d : Fin p0.1 → KI hEB HB w.I}, FnCopy hEB HB FB p0 w.I d →
              ∃ (σ : Fin (ptRank p0.2.1 p0.1) → w.I), StrictMono σ ∧
                ∀ k, d k = evalF hEB HB FB w.I ((tm0 k).toFin (hlt0 k) |>.map σ))
            (k : Fin p0.1),
            (c0 k).1 = evalF hEB HB FB w.I (((tm0 k).toFin (FTerm.varsLt_mono hM (hlt0 k))).map ιM) := by
          intro B _ _ b U hEB HB FB p0 hM c0 hc0 tm0 hlt0 hcop0 k
          obtain ⟨σ0, hσ0, hc0_eq⟩ := hcop0 hc0.1.2
          let ι0 : Fin (ptRank p0.2.1 p0.1) → w.I := fun v => ιM (Fin.castLE hM v)
          have hι0 : StrictMono ι0 := fun a b hab => hιM hab
          have hι_le : ∀ v, ι0 v ≤ σ0 v := by
            obtain ⟨ιs, hιs, hιs_min⟩ := exists_least_strictMono w.good ⟨σ0, hσ0⟩
            have hle_s : ∀ v, ιs v ≤ ι0 v := hιs_min ι0 hι0
            let τ : Fin M → w.I := fun u => if hu : u.1 < ptRank p0.2.1 p0.1 then ιs ⟨u.1, hu⟩ else ιM u
            have hτ : StrictMono τ := by
              intro a b hab
              dsimp only [τ]
              split_ifs with ha hb hb
              · exact hιs hab
              · exact lt_of_le_of_lt (hle_s ⟨a.1, ha⟩) (hιM hab)
              · omega
              · exact hιM hab
            intro v
            have h1 : ι0 v ≤ ιs v := by
              have := hιM_min τ hτ (Fin.castLE hM v)
              simpa [τ, ι0, v.2] using this
            exact le_trans h1 (hιs_min σ0 hσ0 v)
          let d0 : Fin p0.1 → TermHull hEB HB FB w.I :=
            fun j => ⟨evalF hEB HB FB w.I ((tm0 j).toFin (hlt0 j) |>.map ι0), ⟨_, rfl⟩⟩
          have hd0 : (closedFnLevelGood hEB HB FB).Copy p0 w d0 := by
            refine ⟨hc0.1.1, fun a b hab => ?_, fun j => ?_, fun e he => ?_⟩
            · have := hc0.1.2.1 hab
              rw [hc0_eq a, hc0_eq b] at this
              exact lt_of_le_of_ne ((evalF_le_iff_termLE hEB HB FB hι0 _ _).mpr ((evalF_le_iff_termLE hEB HB FB hσ0 _ _).mp (le_of_lt this)))
                (fun heq => not_le_of_gt this ((evalF_le_iff_termLE hEB HB FB hσ0 _ _).mpr ((evalF_le_iff_termLE hEB HB FB hι0 _ _).mp (le_of_eq heq.symm))))
            · have hj := hc0.1.2.2.1 j
              cases htag : p0.2.1.getD j.1 none with
              | none => trivial
              | some bb =>
                rw [htag] at hj
                cases bb with
                | true =>
                  rw [hc0_eq j] at hj
                  exact (evalF_isPt_iff hEB HB FB hι0 _).mpr ((evalF_isPt_iff hEB HB FB hσ0 _).mp hj)
                | false =>
                  rw [hc0_eq j] at hj
                  exact fun h => hj ((evalF_isPt_iff hEB HB FB hσ0 _).mpr ((evalF_isPt_iff hEB HB FB hι0 _).mp h))
            · obtain ⟨hr, hlen_e, hargs_lt, hres_lt, heq⟩ := hc0.1.2.2.2 e he
              refine ⟨hr, hlen_e, hargs_lt, hres_lt, ?_⟩
              let appTm : FTerm ar (Fin (ptRank p0.2.1 p0.1)) :=
                .app ⟨e.1, hr⟩ (fun l => (tm0 ⟨e.2.1.getD l.1 0, hargs_lt l⟩).toFin (hlt0 _))
              have heq' : evalF hEB HB FB w.I (appTm.map σ0) = evalF hEB HB FB w.I ((tm0 ⟨e.2.2, hres_lt⟩).toFin (hlt0 _) |>.map σ0) := by
                rw [← hc0_eq ⟨e.2.2, hres_lt⟩]
                convert heq using 1
                change opF _ _ _ _ _ (fun l => evalF _ _ _ _ _) = _
                congr 1; funext l; exact (hc0_eq ⟨e.2.1.getD l.1 0, hargs_lt l⟩).symm
              exact le_antisymm
                ((evalF_le_iff_termLE hEB HB FB hι0 _ _).mpr ((evalF_le_iff_termLE hEB HB FB hσ0 _ _).mp (le_of_eq heq')))
                ((evalF_le_iff_termLE hEB HB FB hι0 _ _).mpr ((evalF_le_iff_termLE hEB HB FB hσ0 _ _).mp (le_of_eq heq'.symm)))
          have hle1 : (c0 k).1 ≤ (d0 k).1 := hc0.2 d0 hd0 k
          have hle2 : (d0 k).1 ≤ (c0 k).1 := by
            change evalF _ _ _ _ _ ≤ (Subtype.val ∘ c0) k
            rw [hc0_eq k]
            let ι0' : ULift.{u} (Fin (ptRank p0.2.1 p0.1)) → w.I := fun v => ι0 v.down
            let σ0' : ULift.{u} (Fin (ptRank p0.2.1 p0.1)) → w.I := fun v => σ0 v.down
            have e1 : ((tm0 k).toFin (hlt0 k)).map ι0 = (((tm0 k).toFin (hlt0 k)).map ULift.up).map ι0' := by rw [FTerm.map_comp]; rfl
            have e2 : ((tm0 k).toFin (hlt0 k)).map σ0 = (((tm0 k).toFin (hlt0 k)).map ULift.up).map σ0' := by rw [FTerm.map_comp]; rfl
            rw [e1, e2, ← kmap_evalF hEB HB FB (fun a b h => hι0 h), ← kmap_evalF hEB HB FB (fun a b h => hσ0 h)]
            exact kmap_shift hEB HB (fun a b h => hι0 h) (fun a b h => hσ0 h) (fun v => hι_le v.down) _
          have heq_ι0 : (c0 k).1 = evalF hEB HB FB w.I ((tm0 k).toFin (hlt0 k) |>.map ι0) := le_antisymm hle1 hle2
          rw [heq_ι0, FTerm.toFin_map_castLE hM ιM (tm0 k) (hlt0 k)]
        have ep_tm : tmp1 i = tmp2 i := Option.some.inj ((hdecp1 i).symm.trans (hdecp2 i))
        have eq_tm : tmq1 j = tmq2 j := Option.some.inj ((hdecq1 j).symm.trans (hdecq2 j))
        change (cp i).1 ≤ (cq j).1 ↔ (cp' i).1 ≤ (cq' j).1
        rw [heval_least hE H F (le_max_left _ _) hcp tmp1 hltp1 (fun hd => hcopp1 hd) i,
            heval_least hE H F (le_max_right _ _) hcq tmq1 hltq1 (fun hd => hcopq1 hd) j,
            heval_least hE' H' F' (le_max_left _ _) hcp' tmp2 hltp2 (fun hd => hcopp2 hd) i,
            heval_least hE' H' F' (le_max_right _ _) hcq' tmq2 hltq2 (fun hd => hcopq2 hd) j,
            evalF_le_iff_termLE_varsLt hE H F hιM, evalF_le_iff_termLE_varsLt hE' H' F' hιM,
            ep_tm, eq_tm]
        exact hEq _ _
  have hPasses : (closedFnLevelGood hE H F).Passes ↔ (closedFnLevelGood hE' H' F').Passes := by
    rw [closedFnLevel_good_passes_iff, closedFnLevel_good_passes_iff]
    have hDAG : DAGTermLE hE H F = DAGTermLE hE' H' F' := by
      funext q
      exact propext (exists_congr fun t1 => exists_congr fun t2 =>
        and_congr_right fun _ => and_congr_right fun _ => hEq t1 t2)
    rw [hDAG]
  exact ⟨hOcc, hLeast, hPasses⟩

/-- **Question 4 (Direct visibility of measure-1 sets)**:
for any set `B ⊆ κ` in `L_δ[V]` (`{s | s 0 ∈ B} ∈ (inM hE H).rel 1`), the single unary function
`f_B(x) = if x ∈ B then x else x0` lies in `L_δ[V]`, and the 1-node closed pattern
`p_id = (1, [some true], [(0, [0], 0)])` occurs in any nonempty linear order `I` iff `B ∈ (inM hE H).D`. -/
open Classical in
theorem sees_measure_set {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A))
    (B : Set (Iio c)) (hB : {s : Fin 1 → Iio c | s 0 ∈ B} ∈ (inM hE H).rel 1)
    (x0 : Iio c) :
    ∃ F_B : FnList hE H [1],
      (∀ s : Fin 1 → Iio c, F_B.fn 0 s = if s 0 ∈ B then s 0 else x0) ∧
      ∀ (I : Type u) [LinearOrder I], Nonempty I →
        ((closedFnLevel hE H F_B).Occurs (1, [some true], [(0, [0], 0)]) ⟨I⟩ ↔ B ∈ (inM hE H).D) := by
  have hf_mem : (fun s : Fin 1 → Iio c => if s 0 ∈ B then s 0 else x0) ∈ (inM hE H).fn 1 := by
    have hconst : (fun _ : Fin 1 → Iio c => x0) ∈ (inM hE H).fn 1 :=
      (inM hE H).comp (inM_const hE H x0) Fin.elim0
    exact fn_ite (inM hE H) (inM_choice hE H) hB ((inM hE H).coord 0) hconst
  let F_B : FnList hE H [1] := {
    fn := fun r => match r with | ⟨0, _⟩ => fun s => if s ⟨0, by decide⟩ ∈ B then s ⟨0, by decide⟩ else x0
    mem := fun r => match r with | ⟨0, _⟩ => hf_mem
  }
  refine ⟨F_B, fun _ => rfl, fun I _ ⟨i0⟩ => ?_⟩
  let p_id : FnPat := (1, [some true], [(0, [0], 0)])
  have hcl : IsClosed [1] p_id := by decide
  have hocc_iff : (closedFnLevel hE H F_B).Occurs p_id ⟨I⟩ ↔
      opF hE H F_B I 0 (fun _ => kpt hE H i0) = kpt hE H i0 := by
    constructor
    · rintro ⟨d, _, hd⟩
      obtain ⟨j, hj⟩ := hd.2.1 0
      obtain ⟨_, _, _, _, heq⟩ := hd.2.2 (0, [0], 0) List.mem_cons_self
      have heq_j : opF hE H F_B I 0 (fun _ => kpt hE H j) = kpt hE H j := by
        convert heq using 1
        · congr 1; funext l; fin_cases l; exact hj.symm
        · exact hj.symm
      -- Transfer from `j` to `i0` via `evalF_le_iff_termLE`!
      let tApp : FTerm [1] (Fin 1) := .app 0 (fun _ => .var 0)
      let tVar : FTerm [1] (Fin 1) := .var 0
      have hσj : StrictMono (fun _ : Fin 1 => j) := fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _)
      have hσ0 : StrictMono (fun _ : Fin 1 => i0) := fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _)
      have h1 : evalF hE H F_B I (tApp.map (fun _ => j)) = evalF hE H F_B I (tVar.map (fun _ => j)) := by
        simpa [tApp, tVar, FTerm.map, evalF] using heq_j
      have h2 := (evalF_le_iff_termLE hE H F_B hσ0 tApp tVar).mpr ((evalF_le_iff_termLE hE H F_B hσj tApp tVar).mp (le_of_eq h1))
      have h3 := (evalF_le_iff_termLE hE H F_B hσ0 tVar tApp).mpr ((evalF_le_iff_termLE hE H F_B hσj tVar tApp).mp (le_of_eq h1.symm))
      simpa [tApp, tVar, FTerm.map, evalF] using le_antisymm h2 h3
    · intro heq
      let d : Fin 1 → TermHull hE H F_B I := fun _ => ⟨kpt hE H i0, ⟨.var i0, rfl⟩⟩
      refine ⟨d, hcl, fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _),
        fun k => by fin_cases k; exact ⟨i0, rfl⟩, fun e he => ?_⟩
      simp only [p_id, List.mem_singleton] at he
      subst he
      refine ⟨by decide, rfl, fun l => by fin_cases l; decide, by decide, ?_⟩
      convert heq using 1
      congr 1; funext l; fin_cases l; rfl
  rw [hocc_iff]
  let tApp : FTerm [1] (Fin 1) := .app 0 (fun _ => .var 0)
  let tVar : FTerm [1] (Fin 1) := .var 0
  have hσ0 : StrictMono (fun _ : Fin 1 => i0) := fun a b h => by fin_cases a; fin_cases b; exact absurd h (lt_irrefl _)
  have heq_al : opF hE H F_B I 0 (fun _ => kpt hE H i0) = kpt hE H i0 ↔
      (inM hE H).Al 1 {s : Fin 1 → Iio c | (if s 0 ∈ B then s 0 else x0) = s 0} := by
    have h1 : opF hE H F_B I 0 (fun _ => kpt hE H i0) = kpt hE H i0 ↔
        evalF hE H F_B I (tApp.map (fun _ => i0)) ≤ evalF hE H F_B I (tVar.map (fun _ => i0)) ∧
        evalF hE H F_B I (tVar.map (fun _ => i0)) ≤ evalF hE H F_B I (tApp.map (fun _ => i0)) := by
      simp [tApp, tVar, FTerm.map, evalF, le_antisymm_iff]
    rw [h1, evalF_le_iff_termLE hE H F_B hσ0, evalF_le_iff_termLE hE H F_B hσ0,
      termLE_iff_al, termLE_iff_al]
    constructor
    · rintro ⟨ha, hb⟩
      exact (ha.inter hb).mono fun s ⟨hsa, hsb⟩ => le_antisymm hsa hsb
    · intro hab
      exact ⟨hab.mono fun s hs => le_of_eq hs, hab.mono fun s hs => le_of_eq hs.symm⟩
  rw [heq_al]
  change {x : Iio c | (if x ∈ B then x else x0) = x} ∈ (inM hE H).D ↔ B ∈ (inM hE H).D
  constructor
  · intro hD
    have htail : {x : Iio c | x0 < x} ∈ (inM hE H).D := (inM hE H).tail x0
    refine Filter.mem_of_superset (Filter.inter_mem hD htail) fun x ⟨hx1, hx2⟩ => ?_
    by_contra hnotB
    rw [if_neg hnotB] at hx1
    exact ne_of_lt hx2 hx1
  · intro hB_D
    refine Filter.mem_of_superset hB_D fun x hx => ?_
    simp [hx]

/-- **Question 4 (Separation of normal measures)**:
if two normal measures `V, V'` on `κ = place c` disagree on a set `B ⊆ κ` definable in both `L_δ[V]` and `L_δ[V']`,
then the single unary function `f_B(x) = if x ∈ B then x else x0` separates their closed-pattern calculi
already on the 1-node pattern `(1, [some true], [(0, [0], 0)])` in every nonempty world `I`. -/
theorem separates_measures {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {V V' : Set ZFSet.{u}}
    (hE : Ample (typeLT A)) (H : NormalAt V (place c) (typeLT A)) (H' : NormalAt V' (place c) (typeLT A))
    (B : Set (Iio c))
    (hB : {s : Fin 1 → Iio c | s 0 ∈ B} ∈ (inM hE H).rel 1)
    (hB' : {s : Fin 1 → Iio c | s 0 ∈ B} ∈ (inM hE H').rel 1)
    (hDis : B ∈ (inM hE H).D ∧ B ∉ (inM hE H').D)
    (x0 : Iio c) :
    ∃ (F_B : FnList hE H [1]) (F_B' : FnList hE H' [1]),
      (∀ s, F_B.fn 0 s = F_B'.fn 0 s) ∧
      ∀ (I : Type u) [LinearOrder I], Nonempty I →
        (closedFnLevel hE H F_B).Occurs (1, [some true], [(0, [0], 0)]) ⟨I⟩ ∧
        ¬ (closedFnLevel hE H' F_B').Occurs (1, [some true], [(0, [0], 0)]) ⟨I⟩ := by
  obtain ⟨F_B, hFB_eq, hFB_occ⟩ := sees_measure_set hE H B hB x0
  obtain ⟨F_B', hFB'_eq, hFB'_occ⟩ := sees_measure_set hE H' B hB' x0
  refine ⟨F_B, F_B', fun s => (hFB_eq s).trans (hFB'_eq s).symm, fun I _ hne => ?_⟩
  exact ⟨(hFB_occ I hne).mpr hDis.1, fun h => hDis.2 ((hFB'_occ I hne).mp h)⟩

end MeasureVisibility

end LogicUnity.CrossRepo.GeminiMeasFinFnCalculusComplete
