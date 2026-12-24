import LogicUnity.CrossRepo.RoadMixedDseCharts
import LogicUnity.CrossRepo.RealizeQiUniversality

/-!
# Charts on arbitrary points of an embedding algebra

`ptc K E j`: the patterns are the tapes with K, the points all points of the algebra E, and a copy of P is an increasing tuple on
which each row of P is realized by some word in j. On critical names these are the charts (`ptc_names`). The answers of
`RoadMixedDseCharts` carry over: `ptc_few`, `ptc_types_no`, `ptc_typesC_no`. The two negative ones use only the critical names of j and say nothing
on the other points. Whether each finite set lies in a copy (`Level.Lies`) is not treated here.
-/

namespace LogicUnity.CrossRepo.MainBench
open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed LogicUnity.CrossRepo.RealizeTapeRecognition
open RealizeAbstractTables RealizeQiSource RealizeQiComparison AppMixedSuffix

set_option autoImplicit false
universe u v

namespace Dse
section
variable {α : Type u} [LinearOrder α] [WellFoundedLT α]

/-- The points of c at the places s. -/
def at' {n : ℕ} (c : Fin n → α) (s : List ℕ) : List α := s.filterMap fun i => (List.ofFn c)[i]?

omit [LinearOrder α] [WellFoundedLT α] in
theorem at_eq {n : ℕ} (c : Fin n → α) (f : ℕ → α) (h : ∀ i : Fin n, f i = c i) {s : List ℕ} (b : ∀ a ∈ s, a < n) : at' c s = s.map f := by
  unfold at'
  induction s with
  | nil => rfl
  | cons a s ih =>
    have q := b a (by simp)
    rw [List.filterMap_cons_some (b := f a) (by rw [List.getElem?_eq_getElem (by simpa using q), List.getElem_ofFn, ← h ⟨a, q⟩]),
      ih fun a m => b a (by simp [m]), List.map_cons]

variable (K : Pat → Prop) (E : EmbeddingAlgebra.{u, v} α) (j : E.A) (Em : (α → α) → Prop)

/-- **The charts on arbitrary points.** -/
def ptc : Level.{0, u} where
  Pat := Pat
  size P := P.length + 2
  size_comp := (charts K fun _ => True).size_comp
  World := Unit
  Pt _ := α
  Copy P _ c := K P ∧ Valid P ∧ StrictMono c ∧ ∀ r ∈ P, ∃ w, RowActs E (term E j w) (at' c r.1) r.2
  Emb _ _ g := Em g

theorem ptc_cast {n : ℕ} (x : Fin n → α) {P : Pat} (e : P.length + 2 = n) : (ptc K E j Em).Copy P () (x ∘ Fin.cast e) ↔
    K P ∧ Valid P ∧ StrictMono x ∧ ∀ r ∈ P, ∃ w, RowActs E (term E j w) (at' x r.1) r.2 := by subst e; exact Iff.rfl

/-- The critical names with the numbers x. -/
def nam {n : ℕ} (x : Fin n → ℕ) : Fin n → α := fun i => gamma E j (x i)

/-- **On critical names the copies are the charts.** -/
theorem ptc_names {n : ℕ} (x : Fin n → ℕ) {P : Pat} (e : P.length + 2 = n) :
    (ptc K E j Em).Copy P () (nam E j x ∘ Fin.cast e) ↔ K P ∧ Admitted P (List.ofFn x) := by
  rw [ptc_cast, named E j]
  refine and_congr_right fun _ => and_congr_right fun v => ?_
  have so : StrictMono (nam E j x) ↔ (List.ofFn x).Pairwise (· < ·) := by
    rw [List.pairwise_ofFn]
    exact ⟨fun h i k l => (strict E j).lt_iff_lt.mp (h l), fun h i k l => strict E j (h l)⟩
  have ro : ∀ r ∈ P, at' (nam E j x) r.1 = r.1.map (gamma E j ∘ read (List.ofFn x)) := fun r m =>
    at_eq _ _ (fun i => by
      rw [Function.comp_apply, RealizeTapeRecognition.read, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]; rfl)
      fun a ha => by have := valid_bounded v r m a ha; omega
  rw [so]
  constructor
  · rintro ⟨s, h⟩
    exact ⟨by simp [e], s, fun r m => by rw [← ro r m]; exact h r m⟩
  · rintro ⟨-, s, h⟩
    exact ⟨s, fun r m => by rw [ro r m]; exact h r m⟩

/-- **`Few` holds on arbitrary points.** -/
theorem ptc_few : (ptc K E j Em).Few := by
  intro n
  refine (((valid_finite (n - 2)).image fun P => fun _ : Unit =>
    {c : Fin n → α | K P ∧ Valid P ∧ StrictMono c ∧ ∀ r ∈ P, ∃ w, RowActs E (term E j w) (at' c r.1) r.2}).union
    (Set.finite_singleton fun _ => ∅)).subset ?_
  rintro C ⟨P, e, rfl⟩
  have e' : P.length + 2 = n := e
  by_cases v : Valid P
  · exact .inl ⟨P, ⟨v, by omega⟩, funext fun _ => Set.ext fun c => (ptc_cast K E j Em c e').symm⟩
  · exact .inr (Set.mem_singleton_iff.mpr (funext fun _ => Set.eq_empty_iff_forall_notMem.mpr fun c hc => v ((ptc_cast K E j Em c e').mp hc).2.1))

/-- **`Types` fails for every number n of points**: the first n critical names are no copy. -/
theorem ptc_types_no {n : ℕ} (P : Pat) (e : P.length + 2 = n) :
    ¬ (ptc K E j Em).Copy P () (nam E j (fun i : Fin n => (i : ℕ)) ∘ Fin.cast e) := by
  rw [ptc_names, ← copy_iff K (fun _ => True) _ e]
  exact charts_types_no K _ P e

theorem ptc_typesC_no : ¬ (ptc Valid E j Em).TypesC := by
  intro h
  let x : Fin 5 → ℕ := ![0, 1, 2, 4, 8]
  let y : Fin 5 → ℕ := ![0, 1, 2, 4, 256]
  obtain ⟨R, e, hR, H⟩ := h () RealizeOrbitSeparation.tape (nam E j x)
    ((ptc_names Valid E j Em x rfl).mpr ⟨RealizeOrbitSeparation.valid, RealizeOrbitSeparation.admitted⟩)
  have hR := (ptc_names Valid E j Em x e).mp hR
  have s := H () (nam E j y) ((ptc_names Valid E j Em y e).mpr ⟨hR.1, raise_top (ys := [0, 1, 2, 4]) hR.2 (by decide : 8 ≤ 256)⟩)
  have q := (s BOPath.Above.Product.stem (Fin.cast rfl)).mpr
    ((ptc_names Valid E j Em y rfl).mpr ⟨RoadStem256.stem_least.1.valid, RoadStem256.stem_least.1⟩)
  exact absurd (RoadMixedMinima.chart_all ((ptc_names Valid E j Em x rfl).mp q).2) (by decide)

end
end Dse
end LogicUnity.CrossRepo.MainBench
