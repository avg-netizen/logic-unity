import LogicUnity.CrossRepo.RoadMixedDseCharts

/-!
# Complete row diagrams, with no closure

A pattern is given by a list of critical names and stands for all its rows with at least three entries and an allowed step, true
and false ones. A copy is an increasing tuple with the same rows. So every finite set of critical names counts as closed.

* `dia_types`, `dia_lies`, `dia_few`: this level meets `Types`, `Lies` and `Few`.
* `dia_not_least`: **it has a pattern with a copy and no least copy.** The copies 0, 2, 3, 5, 6, 7 and 1, 2, 3, 4, 6, 7 have the
  same diagram, and no copy lies below both. No hypothesis on F.
-/

namespace LogicUnity.CrossRepo.MainBench
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed LogicUnity.CrossRepo.RealizeTapeRecognition
open RealizeRowSolver

set_option autoImplicit false

namespace Dse

/-- Some word acts as the row s, read on xs, with step l. -/
def holds (xs s : List ℕ) (l : ℕ) : Bool := (witness (s.map (read xs)) l).isSome

/-- The places s and the step l are asked about in a diagram with n points. -/
def Asked (n : ℕ) (s : List ℕ) (l : ℕ) : Prop := s.Pairwise (· < ·) ∧ (∀ a ∈ s, a < n) ∧ 3 ≤ s.length ∧ StepAllowed s.length l

/-- The two tuples have the same length and the same rows. -/
def SameRows (xs ys : List ℕ) : Prop := xs.length = ys.length ∧ ∀ s l, Asked xs.length s l → holds xs s l = holds ys s l

theorem SameRows.refl (xs : List ℕ) : SameRows xs xs := ⟨rfl, fun _ _ _ => rfl⟩
theorem SameRows.symm {xs ys : List ℕ} (h : SameRows xs ys) : SameRows ys xs := ⟨h.1.symm, fun s l a => (h.2 s l (h.1 ▸ a)).symm⟩
theorem SameRows.trans {xs ys zs : List ℕ} (h : SameRows xs ys) (k : SameRows ys zs) : SameRows xs zs :=
  ⟨h.1.trans k.1, fun s l a => (h.2 s l a).trans (k.2 s l (h.1 ▸ a))⟩

/-- **The level of the complete diagrams.** The embeddings keep and reflect all rows. -/
def dia : Level.{0, 0} where
  Pat := List ℕ
  size := List.length
  size_comp := Computable.list_length
  World := Unit
  Pt _ := ℕ
  Copy P _ c := StrictMono c ∧ SameRows P (List.ofFn c)
  Emb _ _ g := StrictMono g ∧ ∀ s l, s.Pairwise (· < ·) → 3 ≤ s.length → StepAllowed s.length l →
    ((witness s l).isSome = (witness (s.map g) l).isSome)

theorem dia_copy {n : ℕ} (x : Fin n → ℕ) {P : List ℕ} (e : P.length = n) :
    dia.Copy P () (x ∘ Fin.cast e) ↔ StrictMono x ∧ SameRows P (List.ofFn x) := by subst e; exact Iff.rfl

theorem read_ofFn {n : ℕ} (x : Fin n → ℕ) (i : Fin n) : read (List.ofFn x) i = x i := by
  rw [RealizeTapeRecognition.read, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

/-- Rows of a choice of points are rows of the tuple. -/
theorem holds_sub {n k : ℕ} (x : Fin n → ℕ) (u : Fin k → Fin n) (s : List ℕ) (b : ∀ a ∈ s, a < k) (l : ℕ) :
    holds (List.ofFn (x ∘ u)) s l = holds (List.ofFn x) (s.map (read (List.ofFn fun i => (u i : ℕ)))) l := by
  unfold holds
  rw [List.map_map]
  congr 2
  refine List.map_congr_left fun a ha => ?_
  have q := b a ha
  rw [Function.comp_apply, read_ofFn (x ∘ u) ⟨a, q⟩, read_ofFn (fun i => (u i : ℕ)) ⟨a, q⟩, read_ofFn x (u ⟨a, q⟩)]
  rfl

theorem same_sub {n k : ℕ} {x y : Fin n → ℕ} (hx : StrictMono x) (h : SameRows (List.ofFn x) (List.ofFn y)) {u : Fin k → Fin n}
    (hu : StrictMono (x ∘ u)) : SameRows (List.ofFn (x ∘ u)) (List.ofFn (y ∘ u)) := by
  have mu : StrictMono u := fun i j l => hx.lt_iff_lt.mp (hu l)
  refine ⟨by simp, fun s l a => ?_⟩
  obtain ⟨so, b, len, st⟩ := a
  have b : ∀ a ∈ s, a < k := by simpa using b
  rw [holds_sub x u s b, holds_sub y u s b]
  refine h.2 _ l ⟨?_, ?_, by simpa using len, by simpa using st⟩
  · rw [List.pairwise_map]
    refine so.imp_of_mem fun {i j} hi hj l => ?_
    rw [read_ofFn (fun i => (u i : ℕ)) ⟨i, b i hi⟩, read_ofFn (fun i => (u i : ℕ)) ⟨j, b j hj⟩]
    exact mu l
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
    rw [read_ofFn (fun i => (u i : ℕ)) ⟨i, b i hi⟩]
    simp

theorem dia_same {n : ℕ} {x y : Fin n → ℕ} (hx : StrictMono x) (hy : StrictMono y) (h : SameRows (List.ofFn x) (List.ofFn y)) :
    dia.Same (w := ()) (w' := ()) x y := by
  intro q u
  constructor
  · rintro ⟨m, r⟩
    exact ⟨hy.comp fun i j l => hx.lt_iff_lt.mp (m l), r.trans (same_sub hx h m)⟩
  · rintro ⟨m, r⟩
    exact ⟨hx.comp fun i j l => hy.lt_iff_lt.mp (m l), r.trans (same_sub hy h.symm m)⟩

/-- **Every finite set of critical names is a copy of its diagram, and the diagram determines what its copies look like.** -/
theorem dia_types : dia.Types := by
  rintro ⟨⟩ n x - hx
  have e : (List.ofFn x).length = n := List.length_ofFn
  refine ⟨List.ofFn x, e, (dia_copy x e).mpr ⟨hx, .refl _⟩, ?_⟩
  rintro ⟨⟩ y hy
  obtain ⟨my, r⟩ := (dia_copy y e).mp hy
  exact dia_same hx my r

/-- **There are finitely many diagrams with n points.** -/
theorem dia_few : dia.Few := by
  intro n
  let A : Set (List ℕ × ℕ) := {s | s.Sublist (List.range n)} ×ˢ {l | l ≤ n}
  have fA : A.Finite := by
    refine Set.Finite.prod (((List.range n).sublists.toFinset.finite_toSet).subset fun s h => ?_) (Set.finite_le_nat _)
    simpa using h
  have : Finite A := fA
  let f (P : List ℕ) : A → Bool := fun a => holds P a.1.1 a.1.2
  let g (t : A → Bool) : Set (∀ _ : Unit, Set (Fin n → ℕ)) := {C | ∃ P, ∃ e : P.length = n, f P = t ∧ C = fun _ => {c | dia.Copy P () (c ∘ Fin.cast e)}}
  refine (Set.finite_iUnion (f := g) fun t => Set.Subsingleton.finite ?_).subset ?_
  · rintro C ⟨P, e, hP, rfl⟩ D ⟨Q, k, hQ, rfl⟩
    have pq : SameRows P Q := ⟨e.trans k.symm, fun s l a => by
      have sub : s.Sublist (List.range n) := sub_range a.1 (e ▸ a.2.1)
      have m : (s, l) ∈ A := ⟨sub, (step_le a.2.2.2).trans (by simpa using sub.length_le)⟩
      exact congrFun (hP.trans hQ.symm) ⟨_, m⟩⟩
    funext _
    ext c
    exact (dia_copy c e).trans (Iff.trans ⟨fun h => ⟨h.1, pq.symm.trans h.2⟩, fun h => ⟨h.1, pq.trans h.2⟩⟩ (dia_copy c k).symm)
  · rintro C ⟨P, e, rfl⟩
    exact Set.mem_iUnion.mpr ⟨f P, P, e, rfl, rfl⟩

/-! ### A diagram without a least copy -/

/-- The rows asked about, as a list. -/
def asks (n : ℕ) : List (List ℕ × ℕ) :=
  (List.range n).sublists.flatMap fun s => ((List.range n).filter fun l => decide (3 ≤ s.length) && decide (2*l+1 = s.length ∨ (s.length = 4 ∧ l = 1) ∨
    (4 < s.length ∧ (2*l = s.length ∨ 2*l+2 = s.length)))).map fun l => (s, l)

theorem asks_mem {n : ℕ} {s : List ℕ} {l : ℕ} (h : Asked n s l) : (s, l) ∈ asks n := by
  obtain ⟨so, b, len, st⟩ := h
  have sub := sub_range so b
  have := sub.length_le
  simp only [asks, List.mem_flatMap, List.mem_sublists, List.mem_map, List.mem_filter, List.mem_range, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨s, sub, l, ⟨?_, len, ?_⟩, rfl⟩ <;> rw [StepAllowed] at st <;> simp at this <;> omega

def tests (xs : List ℕ) (r : List ℕ × ℕ) : Bool := tst (r.1.map (read xs)) r.2

theorem holds_tst {xs : List ℕ} (h : ∀ i ∈ xs, i < 8) (s : List ℕ) (b : ∀ a ∈ s, a < xs.length) (l : ℕ) : holds xs s l = tests xs (s, l) :=
  row8 (fun i hi => by obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hi; exact h _ (read_mem (b a ha))) l

theorem two_copies : SameRows [0, 2, 3, 5, 6, 7] [1, 2, 3, 4, 6, 7] := by
  have h : ∀ r ∈ asks 6, tests [0, 2, 3, 5, 6, 7] r = tests [1, 2, 3, 4, 6, 7] r := by decide +kernel
  exact ⟨rfl, fun s l a => (holds_tst (xs := [0, 2, 3, 5, 6, 7]) (by decide) s a.2.1 l).trans
    ((h _ (asks_mem a)).trans (holds_tst (xs := [1, 2, 3, 4, 6, 7]) (by decide) s a.2.1 l).symm)⟩

/-- Rows that tell the candidates apart. -/
def keys : List (List ℕ × ℕ) := [([0, 1, 2], 1), ([3, 4, 5], 1), ([0, 1, 2, 3, 4, 5], 3)]

theorem none_all : ((List.range 3).all fun b => (List.range 4).all fun c => (List.range 5).all fun d => (List.range 7).all fun e => (List.range 8).all fun f =>
    !(decide (0 < b) && decide (b < c) && decide (c < d) && decide (d < e) && decide (e < f)) ||
      keys.any fun r => tests [0, 2, 3, 5, 6, 7] r != tests [0, b, c, d, e, f] r) = true := by decide +kernel

theorem none_below {b c d e f : ℕ} (hb : b < 3) (hc : c < 4) (hd : d < 5) (he : e < 7) (hf : f < 8) (h : 0 < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f) :
    (keys.any fun r => tests [0, 2, 3, 5, 6, 7] r != tests [0, b, c, d, e, f] r) = true := by
  have k := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp none_all b
    (List.mem_range.mpr hb)) c (List.mem_range.mpr hc)) d (List.mem_range.mpr hd)) e (List.mem_range.mpr he)) f (List.mem_range.mpr hf)
  simpa only [h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, decide_true, Bool.and_true, Bool.not_true, Bool.false_or] using k

theorem keys_asked : ∀ r ∈ keys, Asked 6 r.1 r.2 := by
  intro r h
  simp only [keys, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl
  · exact ⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨by decide, by decide, by decide, .inl ⟨rfl, rfl⟩⟩
  · exact ⟨by decide, by decide, by decide, .inr (.inr ⟨by decide, rfl, .inl rfl⟩)⟩

/-- No copy lies below both. -/
theorem no_common (c : Fin 6 → ℕ) (mc : StrictMono c) (rc : SameRows [0, 2, 3, 5, 6, 7] (List.ofFn c))
    (lx : c ≤ ![0, 2, 3, 5, 6, 7]) (ly : c ≤ ![1, 2, 3, 4, 6, 7]) : False := by
  have x0 : c 0 ≤ 0 := lx 0
  have x1 : c 1 ≤ 2 := lx 1
  have x2 : c 2 ≤ 3 := lx 2
  have x3 : c 3 ≤ 4 := ly 3
  have x4 : c 4 ≤ 6 := lx 4
  have x5 : c 5 ≤ 7 := lx 5
  have m0 : c 0 < c 1 := mc (by decide)
  have m1 : c 1 < c 2 := mc (by decide)
  have m2 : c 2 < c 3 := mc (by decide)
  have m3 : c 3 < c 4 := mc (by decide)
  have m4 : c 4 < c 5 := mc (by decide)
  have e : List.ofFn c = [0, c 1, c 2, c 3, c 4, c 5] := by
    rw [← Nat.le_zero.mp x0]; simp [List.ofFn_succ]
  obtain ⟨r, hr, d⟩ := List.any_eq_true.mp (none_below (b := c 1) (c := c 2) (d := c 3) (e := c 4) (f := c 5) (by omega) (by omega) (by omega) (by omega) (by omega)
    ⟨by omega, m1, m2, m3, m4⟩)
  have a := keys_asked r hr
  have t := rc.2 r.1 r.2 a
  rw [e, holds_tst (xs := [0, 2, 3, 5, 6, 7]) (by decide) r.1 a.2.1,
    holds_tst (xs := [0, c 1, c 2, c 3, c 4, c 5]) (by simp; omega) r.1 a.2.1] at t
  exact (bne_iff_ne.mp d) t

/-- **The level of the complete diagrams does not have all least copies.** -/
theorem dia_not_least : ¬ dia.Least () := by
  intro h
  have sx : StrictMono (![0, 2, 3, 5, 6, 7] : Fin 6 → ℕ) := by decide
  have sy : StrictMono (![1, 2, 3, 4, 6, 7] : Fin 6 → ℕ) := by decide
  obtain ⟨c, hc, l⟩ := h [0, 2, 3, 5, 6, 7] ⟨(![0, 2, 3, 5, 6, 7] : Fin 6 → ℕ), sx, .refl _⟩
  exact no_common c hc.1 hc.2 (l (![0, 2, 3, 5, 6, 7] : Fin 6 → ℕ) ⟨sx, .refl _⟩) (l (![1, 2, 3, 4, 6, 7] : Fin 6 → ℕ) ⟨sy, two_copies⟩)

end Dse
end LogicUnity.CrossRepo.MainBench
