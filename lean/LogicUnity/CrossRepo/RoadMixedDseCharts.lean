import LogicUnity.CrossRepo.RoadCrossRootMainBenchContTab
import LogicUnity.CrossRepo.RealizeTapePointwiseCounter
import LogicUnity.CrossRepo.RoadStem256
import Mathlib.Data.Set.Finite.List
import LogicUnity.CrossRepo.RoadMixedDseTab

/-!
# Charts of tapes: do they determine their points, and which points do they reach

The points are the critical names, as numbers. No theorem here has a hypothesis on F.

* `raise_top`: the last point of a chart can be moved up to any larger number.
* `apart`: no chart of a valid tape contains 0, 2 and 3.
* `charts_types_no`: for every number of points n > 0 the charts fail `Level.Types`: the tuple 0, 1, …, n − 1 is no chart.
  `charts_lies_no`: they fail `Level.Lies` too; {0, 2, 3} lies in no chart.
* `charts_few`: the charts meet `Level.Few`, for every class K of tapes.
* `Level.TypesC`: `Types` only for the tuples that are copies. `valid_typesC_no`: the charts of all valid tapes fail it, at the
  five points 0, 1, 2, 4, 8.
* `no_type`: the reason, for every class K. If x is a chart of a tape in K and becomes a chart of a second tape in K when its
  last point is moved up, but is none itself, then no tape determines x.
* `closed_iff`: a tuple is a chart of a valid tape iff its first four points lie on one orbit and each later pair of neighbours
  ends a row.
-/

namespace LogicUnity.CrossRepo.MainBench
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed LogicUnity.CrossRepo.RealizeTapeRecognition
open AppFiniteCriticalAction AppFiniteSourceSupply RealizeRowSolver RealizeFiniteOrbits RawOrderedCopy
open RealizeTapePointwise (finite_pair)
open BOPath.Above.Product (stem)
open OmegaLinedSeeds (patternSyntax)

set_option autoImplicit false
universe a b

namespace Dse

/-! ### The last point can be moved up -/

theorem raise_row {s : List ℕ} {y z l : ℕ} (h0 : s ≠ []) (hs : ∀ a ∈ s, a < y) (l0 : 0 < l) (yz : y ≤ z)
    (h : (witness (s ++ [y]) l).isSome = true) : (witness (s ++ [z]) l).isSome = true := by
  rcases yz.eq_or_lt with rfl | yz
  · exact h
  have len : 0 < s.length := List.length_pos_iff.mpr h0
  have bd : ∀ a ∈ s ++ [y], a < z + 1 := by
    intro a m
    rcases List.mem_append.mp m with m | m
    · have := hs a m; omega
    · have := List.mem_singleton.mp m; omega
  have bd' : ∀ a ∈ s ++ [z], a < z + 1 := by
    intro a m
    rcases List.mem_append.mp m with m | m
    · have := hs a m; omega
    · have := List.mem_singleton.mp m; omega
  obtain ⟨w, ⟨_, c⟩, r⟩ := (witness_at (N := z + 1) bd l).mp h
  obtain ⟨g, gc, gy⟩ := finite_pair yz (Nat.lt_succ_self z)
  have fix : ∀ a < y, actN (z + 1) g a = a := fun a l => actN_fix (gc.symm ▸ l)
  have old : ∀ i (hi : i < s.length), actN (z + 1) g s[i] = s[i] := fun i hi => fix _ (hs _ (List.getElem_mem hi))
  refine (witness_at (N := z + 1) bd' l).mpr ⟨.dot g w, ⟨by simp, ?_⟩, fun i hi => ?_⟩
  · rw [sigN_app, c, List.getElem_append_left len, List.getElem_append_left len, old 0 len]
  · have hi' : i + l < (s ++ [y]).length := by simpa using hi
    have b : i < s.length := by simp at hi; omega
    have e := r i hi'
    rw [List.getElem_append_left b] at e ⊢
    have a := actN_app (z + 1) g w s[i]
    rw [old i b, e] at a
    rw [a]
    by_cases q : i + l < s.length
    · rw [List.getElem_append_left q, List.getElem_append_left q, old _ q]
    · have q : i + l = s.length := by simp at hi; omega
      simp only [q, List.getElem_concat_length]
      exact gy

/-- A row of a valid tape is a nonempty beginning with two neighbours at the end. -/
theorem row_split {i : ℕ} {r : Row × ℕ} (h : RowAt i r) : ∃ s, s ≠ [] ∧ r.1 = s ++ [i, i + 1] ∧ (∀ a ∈ s, a < i) ∧ s.Pairwise (· < ·) := by
  have sz := h.nontrivial
  have o := h.own
  have n := h.next
  have inc := h.increasing
  rw [fromEnd, List.getD_eq_getElem _ _ (by omega)] at o n
  have e : r.1 = r.1.take (r.1.length - 2) ++ [i, i + 1] := by
    refine List.ext_getElem (by simp; omega) fun k k1 k2 => ?_
    by_cases q : k < r.1.length - 2
    · rw [List.getElem_append_left (by simp; omega), List.getElem_take]
    · rw [List.getElem_append_right (by simp; omega)]
      have : k = r.1.length - 2 ∨ k = r.1.length - 1 := by omega
      rcases this with rfl | rfl
      · simp [o]
      · have : r.1.length - 1 - (r.1.take (r.1.length - 2)).length = 1 := by simp; omega
        simp only [this, n]; rfl
  have inc' := inc
  rw [Increasing, e, List.pairwise_append] at inc'
  exact ⟨_, List.ne_nil_of_length_pos (by simp; omega), e, fun a m => inc'.2.2 a m i (by simp), inc'.1⟩

theorem read_low {ys zs : List ℕ} {i : ℕ} (h : i < ys.length) : read (ys ++ zs) i = read ys i := by
  rw [RealizeTapeRecognition.read, RealizeTapeRecognition.read, List.getD_append _ _ _ _ h]

theorem read_last (ys : List ℕ) (y : ℕ) : read (ys ++ [y]) ys.length = y := by
  rw [RealizeTapeRecognition.read, List.getD_append_right _ _ _ _ le_rfl]; simp

theorem read_mem {xs : List ℕ} {i : ℕ} (h : i < xs.length) : read xs i ∈ xs := by
  rw [RealizeTapeRecognition.read, List.getD_eq_getElem _ _ h]; exact List.getElem_mem h

theorem read_lt {xs : List ℕ} (h : xs.Pairwise (· < ·)) {i j : ℕ} (ij : i < j) (hj : j < xs.length) : read xs i < read xs j := by
  rw [RealizeTapeRecognition.read, RealizeTapeRecognition.read, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ (ij.trans hj)]
  exact List.pairwise_iff_getElem.mp h _ _ _ _ ij

/-- **The last point of a chart can be moved up.** -/
theorem raise_top {P : Pat} {ys : List ℕ} {y z : ℕ} (h : Admitted P (ys ++ [y])) (yz : y ≤ z) : Admitted P (ys ++ [z]) := by
  have len : ys.length = P.length + 1 := by have := h.length; simp at this; omega
  have so := List.pairwise_append.mp h.sorted
  refine ⟨h.valid, by simp [len], ?_, fun r m => ?_⟩
  · exact List.pairwise_append.mpr ⟨so.1, by simp, fun a ha b hb => by
      have := so.2.2 a ha y (by simp); simp at hb; omega⟩
  have R := h.rows r m
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp m
  have q := h.valid.rows i hi
  obtain ⟨s, s0, e, sl, -⟩ := row_split q
  unfold test at R ⊢
  have low : ∀ t, ∀ a ∈ s ++ [i + 1], read (ys ++ [t]) a = read ys a := fun t a ha => by
    refine read_low ?_
    rcases List.mem_append.mp ha with ha | ha
    · have := sl a ha; omega
    · have := List.mem_singleton.mp ha; omega
  have sp : ∀ t, P[i].1.map (read (ys ++ [t])) = (s ++ [i + 1]).map (read ys) ++ [read (ys ++ [t]) (i + 1 + 1)] := fun t => by
    rw [e, show s ++ [i + 1, i + 1 + 1] = (s ++ [i + 1]) ++ [i + 1 + 1] by simp, List.map_append, List.map_congr_left (low t)]
    rfl
  rw [sp] at R ⊢
  by_cases t : i + 1 + 1 < ys.length
  · rwa [read_low t] at R ⊢
  · have t : i + 1 + 1 = ys.length := by omega
    rw [t, read_last] at R ⊢
    refine raise_row (by simp) (fun a ha => ?_) q.step_pos yz R
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    refine so.2.2 _ (read_mem ?_) y (by simp)
    rcases List.mem_append.mp hb with hb | hb
    · have := sl b hb; omega
    · have := List.mem_singleton.mp hb; omega

/-! ### Points that no chart contains together -/

theorem no023 : (witness [0, 2, 3] 1).isSome = false ∧ (witness [1, 2, 3] 1).isSome = false ∧
    (witness [0, 1, 2, 3] 1).isSome = false := by
  rw [row8 (by decide), row8 (by decide), row8 (by decide)]
  decide +kernel

/-- **No chart of a valid tape contains 0, 2 and 3.** -/
theorem apart {P : Pat} {xs : List ℕ} (h : Admitted P xs) : ¬ (0 ∈ xs ∧ 2 ∈ xs ∧ 3 ∈ xs) := by
  rintro ⟨m0, m2, m3⟩
  obtain ⟨a, ha, ea⟩ := List.mem_iff_getElem.mp m0
  obtain ⟨b, hb, eb⟩ := List.mem_iff_getElem.mp m2
  obtain ⟨c, hc, ec⟩ := List.mem_iff_getElem.mp m3
  have R : ∀ i (hi : i < xs.length), read xs i = xs[i] := fun i hi => List.getD_eq_getElem _ _ hi
  have lt : ∀ i j, i < j → j < xs.length → read xs i < read xs j := fun i j => read_lt h.sorted
  have ab : a < b := by
    by_contra q
    rcases (not_lt.mp q).eq_or_lt with q | q
    · subst q; omega
    · have := lt b a q ha; rw [R _ hb, R _ ha] at this; omega
  have bc : b < c := by
    by_contra q
    rcases (not_lt.mp q).eq_or_lt with q | q
    · subst q; omega
    · have := lt c b q hb; rw [R _ hb, R _ hc] at this; omega
  have cb : c = b + 1 := by
    by_contra q
    have u := lt b (b + 1) (by omega) (by omega)
    have v := lt (b + 1) c (by omega) hc
    rw [R b hb] at u; rw [R c hc] at v; omega
  have len := h.length
  obtain ⟨i, rfl⟩ : ∃ i, b = i + 1 := ⟨b - 1, by omega⟩
  have hi : i < P.length := by omega
  have q := h.valid.rows i hi
  obtain ⟨s, s0, e, sl, inc⟩ := row_split q
  have t := h.rows _ (List.getElem_mem hi)
  have so := q.step
  unfold test at t
  have v : P[i].1.map (read xs) = s.map (read xs) ++ [2, 3] := by
    rw [e, List.map_append]
    simp [R _ hb, eb, ← cb, R _ hc, ec]
  have low : ∀ x ∈ s.map (read xs), x < 2 := fun x hx => by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    have := lt j (i + 1) (sl j hj) hb
    rw [R _ hb] at this; omega
  have inc : (s.map (read xs)).Pairwise (· < ·) := by
    rw [List.pairwise_map]
    exact inc.imp_of_mem fun {a b} _ hb l => lt _ _ l ((sl _ hb).trans (by omega))
  have lenS : P[i].1.length = (s.map (read xs)).length + 2 := by rw [e]; simp
  have ne : s.map (read xs) ≠ [] := by simpa using s0
  rw [v] at t
  rw [lenS] at so
  generalize s.map (read xs) = u at t so low inc ne
  rcases u with _ | ⟨x, _ | ⟨y, _ | ⟨z, u⟩⟩⟩
  · exact ne rfl
  · have : P[i].2 = 1 := by rcases so with so | so | so <;> (simp at so; try omega)
    have hx := low x (by simp)
    rw [this] at t
    obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
    · exact absurd t (by rw [show [0] ++ [2, 3] = [0, 2, 3] from rfl, no023.1]; decide)
    · exact absurd t (by rw [show [1] ++ [2, 3] = [1, 2, 3] from rfl, no023.2.1]; decide)
  · have : P[i].2 = 1 := by rcases so with so | so | so <;> (simp at so; try omega)
    have hx := low x (by simp)
    have hy := low y (by simp)
    simp at inc
    obtain ⟨rfl, rfl⟩ : x = 0 ∧ y = 1 := by omega
    rw [this] at t
    exact absurd t (by rw [show [0, 1] ++ [2, 3] = [0, 1, 2, 3] from rfl, no023.2.2]; decide)
  · have hz := low z (by simp)
    simp at inc
    omega

/-! ### The conditions of the test -/

section
variable (K : Pat → Prop) (E : (ℕ → ℕ) → Prop)

theorem ofFn_cast {n m : ℕ} (e : m = n) (x : Fin n → ℕ) : List.ofFn (x ∘ Fin.cast e) = List.ofFn x := by subst e; rfl

theorem copy_iff {n : ℕ} (x : Fin n → ℕ) {P : Pat} (e : P.length + 2 = n) :
    (charts K E).Copy P () (x ∘ Fin.cast e) ↔ K P ∧ Admitted P (List.ofFn x) := by
  rw [← ofFn_cast e x]; rfl

theorem four_le {P : Pat} (h : Valid P) : 2 ≤ P.length := h.starts.length_le

/-- **For every number of points the charts fail `Types`**, whatever the class K: 0, 1, …, n − 1 is no chart. -/
theorem charts_types_no {n : ℕ} (P : Pat) (e : P.length + 2 = n) : ¬ (charts K E).Copy P () ((fun i : Fin n => (i : ℕ)) ∘ Fin.cast e) := by
  rw [copy_iff]
  rintro ⟨-, h⟩
  have := four_le h.valid
  have m : ∀ k < n, k ∈ List.ofFn (fun i : Fin n => (i : ℕ)) := fun k hk => List.mem_ofFn.mpr ⟨⟨k, hk⟩, rfl⟩
  exact apart h ⟨m 0 (by omega), m 2 (by omega), m 3 (by omega)⟩

/-- {0, 2, 3} lies in no chart, so the charts fail `Lies`. -/
theorem charts_lies_no : ¬ (charts K E).Lies := by
  intro h
  have sm : StrictMono (![0, 2, 3] : Fin 3 → ℕ) := by decide
  obtain ⟨P, c, s, hc, e, -⟩ := h () 3 (![0, 2, 3] : Fin 3 → ℕ) sm
  have m : ∀ i : Fin 3, (![0, 2, 3] : Fin 3 → ℕ) i ∈ List.ofFn c := fun i => List.mem_ofFn.mpr ⟨s i, (congrFun e i).symm⟩
  exact apart hc.2 ⟨m 0, m 1, m 2⟩

/-- A strictly increasing list of numbers below n is a sublist of 0, …, n − 1. -/
theorem sub_range {s : List ℕ} {n : ℕ} (h : s.Pairwise (· < ·)) (b : ∀ a ∈ s, a < n) : s.Sublist (List.range n) :=
  List.sublist_of_subperm_of_pairwise (r := (· < ·)) (List.subperm_of_subset (h.imp fun l => ne_of_lt l) fun a m => List.mem_range.mpr (b a m)) h
    List.pairwise_lt_range

theorem step_le {n l : ℕ} (h : StepAllowed n l) : l ≤ n := by rcases h with h | h | h <;> omega

/-- There are finitely many valid tapes of each length. -/
theorem valid_finite (m : ℕ) : {P : Pat | Valid P ∧ P.length = m}.Finite := by
  let S : Set (Row × ℕ) := {s | s.Sublist (List.range (m + 2))} ×ˢ {l | l ≤ m + 2}
  have fS : S.Finite := by
    refine Set.Finite.prod (((List.range (m + 2)).sublists.toFinset.finite_toSet).subset fun s h => ?_) (Set.finite_le_nat _)
    simpa using h
  have : Finite S := fS
  refine ((List.finite_length_eq S m).image (List.map Subtype.val)).subset ?_
  rintro P ⟨v, e⟩
  have all : ∀ r ∈ P, r ∈ S := by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hr
    have q := v.rows i hi
    obtain ⟨s, -, d, sl, -⟩ := row_split q
    have sub : P[i].1.Sublist (List.range (m + 2)) := sub_range q.increasing fun a ha => by
      rw [d] at ha
      rcases List.mem_append.mp ha with ha | ha
      · have := sl a ha; omega
      · simp at ha; omega
    exact ⟨sub, (step_le q.step).trans (by simpa using sub.length_le)⟩
  exact ⟨P.attach.map fun r => ⟨r.1, all r.1 r.2⟩, by simpa using e, by rw [List.map_map]; exact List.attach_map_subtype_val P⟩

/-- **The charts meet `Few`**, for every class K. -/
theorem charts_few : (charts K E).Few := by
  intro n
  refine (((valid_finite (n - 2)).image fun P => fun _ : Unit => {c : Fin n → ℕ | K P ∧ Admitted P (List.ofFn c)}).union
    (Set.finite_singleton fun _ => ∅)).subset ?_
  rintro C ⟨P, e, rfl⟩
  have e' : P.length + 2 = n := e
  by_cases v : Valid P
  · exact .inl ⟨P, ⟨v, by omega⟩, funext fun _ => Set.ext fun c => (copy_iff K E c e').symm⟩
  · exact .inr (Set.mem_singleton_iff.mpr (funext fun _ => Set.eq_empty_iff_forall_notMem.mpr fun c hc => v ((copy_iff K E c e').mp hc).2.valid))

end

end Dse

/-- `Types` only for the tuples that are copies: each has a pattern that determines what its copies look like. -/
def Level.TypesC (L : Level.{a, b}) : Prop := ∀ w p (x : Fin (L.size p) → L.Pt w), L.Copy p w x →
  ∃ q, ∃ e : L.size q = L.size p, L.Copy q w (x ∘ Fin.cast e) ∧ ∀ w' (y : Fin (L.size p) → L.Pt w'), L.Copy q w' (y ∘ Fin.cast e) → L.Same x y

theorem Level.Types.typesC {L : Level.{a, b}} (h : L.Types) (inc : ∀ p w c, L.Copy p w c → 0 < L.size p ∧ StrictMono c) : L.TypesC :=
  fun w p x c => h w _ x (inc p w x c).1 (inc p w x c).2

namespace Dse
section
variable {K : Pat → Prop} {E : (ℕ → ℕ) → Prop}

/-- **When no tape determines a chart x.** -/
theorem no_type {P Q : Pat} {ys : List ℕ} {y z : ℕ} (yz : y ≤ z) (hQ : K Q) (len : P.length = Q.length)
    (b : Admitted Q (ys ++ [z])) (c : ¬ Admitted Q (ys ++ [y])) (kP : K P) (aP : Admitted P (ys ++ [y])) : ¬ (charts K E).TypesC := by
  intro h
  have l1 : ys.length + 1 = P.length + 2 := by simpa using aP.length
  let v (t : ℕ) : Fin (P.length + 2) → ℕ := fun i => read (ys ++ [t]) i
  have o : ∀ t, List.ofFn (v t) = ys ++ [t] := fun t => List.ext_getElem (by simp [l1]) fun i i1 i2 => by
    rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ i2
  have cp : ∀ t (R : Pat) (e : R.length + 2 = P.length + 2), (charts K E).Copy R () (v t ∘ Fin.cast e) ↔ K R ∧ Admitted R (ys ++ [t]) :=
    fun t R e => by rw [← o t]; exact copy_iff K E (v t) e
  obtain ⟨R, e, hR, H⟩ := h () P (v y) ((cp y P rfl).mpr ⟨kP, aP⟩)
  have hR := (cp y R e).mp hR
  have s := H () (v z) ((cp z R e).mpr ⟨hR.1, raise_top hR.2 yz⟩)
  have q : Q.length + 2 = P.length + 2 := by omega
  exact c ((cp y Q q).mp ((s Q (Fin.cast q)).mpr ((cp z Q q).mpr ⟨hQ, b⟩))).2

/-- **The charts of all valid tapes fail `TypesC`**: no tape determines the chart 0, 1, 2, 4, 8. -/
theorem valid_typesC_no : ¬ (charts Valid E).TypesC :=
  no_type (P := RealizeOrbitSeparation.tape) (Q := stem) (ys := [0, 1, 2, 4]) (y := 8) (z := 256) (by decide) RoadStem256.stem_least.1.valid rfl
    RoadStem256.stem_least.1 (fun h => absurd (RoadMixedMinima.chart_all h) (by decide)) RealizeOrbitSeparation.valid RealizeOrbitSeparation.admitted

end

/-! ### Which tuples are charts of valid tapes -/

/-- The first four points lie on one orbit, and each later pair of neighbours ends a row with an allowed step. -/
def Clo (xs : List ℕ) : Prop := xs.Pairwise (· < ·) ∧ 4 ≤ xs.length ∧ (∀ r ∈ base, (test xs r).isSome = true) ∧
  ∀ i, 3 ≤ i → i + 1 < xs.length → ∃ r, RowAt i r ∧ (test xs r).isSome = true

theorem closed_iff (xs : List ℕ) : (∃ P, Admitted P xs) ↔ Clo xs := by
  constructor
  · rintro ⟨P, h⟩
    have l := h.length
    have := four_le h.valid
    refine ⟨h.sorted, by omega, fun r m => h.rows r (h.valid.starts.subset m), fun i a b => ?_⟩
    obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    exact ⟨_, h.valid.rows k (by omega), h.rows _ (List.getElem_mem _)⟩
  · rintro ⟨so, l, b, H⟩
    choose f hf using H
    let R : Pat := List.ofFn fun k : Fin (xs.length - 4) => f (k + 3) (by omega) (by omega)
    have bl : base.length = 2 := rfl
    refine ⟨base ++ R, ⟨List.prefix_append _ _, fun i hi => ?_⟩, by simp [R, bl]; omega, so, fun r m => ?_⟩
    · by_cases q : i < 2
      · rw [List.getElem_append_left (show i < base.length from q)]
        have bv := (valid_iff_syntax (P := base)).mpr (by decide)
        exact bv.rows i q
      · have hi' : i - 2 < xs.length - 4 := by simp [R, bl] at hi; omega
        have := (hf (i - 2 + 3) (by omega) (by omega)).1
        rw [List.getElem_append_right (show base.length ≤ i by rw [bl]; omega)]
        simp only [R, List.getElem_ofFn, bl]
        have e : i - 2 + 3 = i + 1 := by omega
        generalize f (i - 2 + 3) (by omega) (by omega) = g at this ⊢
        rwa [e] at this
    · rcases List.mem_append.mp m with m | m
      · exact b r m
      · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp m
        exact (hf _ _ _).2

end Dse
end LogicUnity.CrossRepo.MainBench
