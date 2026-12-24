import LogicUnity.CrossRepo.RoadMixedSetDef
import LogicUnity.CrossRepo.RoadMixedRecogNot

/-!
# Mixed sets, part 3: a chart does not show its tape

* **`outside`**: for each Mixed tape U, over any base, there is a valid tape of the same length that is Mixed over no base and has all charts of U. It is U with `(0,1,2,4,5,6)/3` as fifth row.
* **`link_tape`**: in a tape with a row (0,1,2,c,e,e+1)/3, a later row (0,1,2,e,n,n+1)/3 may be replaced by (0,1,2,c,n,n+1)/3; each chart stays a chart.
* `M w`: the tape of the term *move s s (s) w*, with s the seed. **`fit_sub`**: each chart of `M [0,1,2]` is a chart of `M [0,1,1]`. **`fit_rank`**: both are Mixed, with 47 rows, and the first has the larger
  rank. Neither has a hypothesis on F. **`fit_chart`**: if F is total, the first tape has a chart.
* `far_sub`, `far_rank`: the same for `M [0,1,1,2]` and `M [0,1,1,1]`, with 48 rows. There the link stands two places after the row that it names, so in `link` e' < n.
-/

namespace LogicUnity.CrossRepo.MainBench
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed LogicUnity.CrossRepo.RealizeTapeRecognition
open LogicUnity.CrossRepo.PointerCover.Stack LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Parse
open BOPath.Above BOPath.Above.Product
open AppDyadicCritical (Leveled)

set_option autoImplicit false

namespace Dse

/-! ### A tape that is not Mixed -/

theorem test_iff (xs : List ℕ) (s : List ℕ) (l : ℕ) : (test xs (s, l)).isSome = (RealizeRowSolver.witness (s.map (read xs)) l).isSome := rfl

/-- One row of a valid tape is replaced by a row for the same place that holds on the chart. -/
theorem swap_row {A B : Pat} {r r' : Row × ℕ} {xs : List ℕ} (l : 2 ≤ A.length) (q : RowAt (A.length + 1) r') (h : Admitted (A ++ r :: B) xs)
    (t : (test xs r').isSome = true) : Admitted (A ++ r' :: B) xs := by
  refine ⟨⟨?_, fun i hi => ?_⟩, by simpa using h.length, h.sorted, fun s m => ?_⟩
  · exact (List.prefix_of_prefix_length_le h.valid.starts (List.prefix_append _ _) l).trans (List.prefix_append _ _)
  · rcases lt_trichotomy i A.length with c | rfl | c
    · have := h.valid.rows i (by simp; omega)
      rw [List.getElem_append_left c] at this ⊢; exact this
    · simpa using q
    · have := h.valid.rows i (by simpa using hi)
      obtain ⟨k, rfl⟩ : ∃ k, i = A.length + (k + 1) := ⟨i - A.length - 1, by omega⟩
      rw [List.getElem_append_right (by omega)] at this ⊢
      simpa using this
  · rcases List.mem_append.mp m with m | m
    · exact h.rows s (by simp [m])
    · rcases List.mem_cons.mp m with rfl | m
      · exact t
      · exact h.rows s (by simp [m])

/-- The row (0,1,2,c,n,n+1)/3 stands at the place n. -/
theorem link_at {c n : ℕ} (h : 2 < c) (k : c < n) : RowAt n ([0, 1, 2, c, n, n + 1], 3) :=
  ⟨by simp [RawOrderedCopy.Increasing]; omega, by simp, by simp [fromEnd], by simp [fromEnd], by simp [StepAllowed]⟩

/-- **Each Mixed tape has a valid tape beside it that is not Mixed and has all its charts.** -/
theorem outside {T : ℕ → Pat} {U : Pat} (h : InLanguage T U) :
    ∃ V : Pat, V.length = U.length ∧ (∀ S, ¬ InLanguage S V) ∧ (Valid U → Valid V) ∧ ∀ xs, Admitted U xs → Admitted V xs := by
  obtain ⟨p, -, rfl⟩ := h
  obtain ⟨W, e⟩ := Mixed.Parse.factor_front T p
  let A : Pat := stem ++ [nodeRow 3 4]
  let B : Pat := [BOGainLimit.rooted 6, ([5, 6, 7, 8], 1), nodeRow 6 8] ++ W
  have eU : p.tape T = A ++ ([3, 4, 5, 6], 1) :: B := by rw [Mixed.tape, e]; rfl
  have q : RowAt (A.length + 1) ([0, 1, 2, 4, 5, 6], 3) := link_at (c := 4) (n := 5) (by omega) (by omega)
  refine ⟨A ++ ([0, 1, 2, 4, 5, 6], 3) :: B, by rw [eU]; simp, ?_, ?_, ?_⟩
  · rintro S ⟨p', -, h⟩
    obtain ⟨W', e'⟩ := Mixed.Parse.factor_front S p'
    rw [Mixed.tape, e'] at h
    have e1 : (stem ++ (factorRows ++ W'))[4]? = some ([3, 4, 5, 6], 1) := rfl
    have e2 : (A ++ ([0, 1, 2, 4, 5, 6], 3) :: B)[4]? = some ([0, 1, 2, 4, 5, 6], 3) := rfl
    rw [h, e2] at e1
    exact absurd e1 (by decide)
  · rw [eU]
    refine fun v => ⟨?_, fun i hi => ?_⟩
    · exact (List.prefix_of_prefix_length_le v.starts (List.prefix_append _ _) (by decide)).trans (List.prefix_append _ _)
    · rcases lt_trichotomy i A.length with c | rfl | c
      · have := v.rows i (by simp; omega)
        rw [List.getElem_append_left c] at this ⊢; exact this
      · simpa using q
      · have := v.rows i (by simpa using hi)
        obtain ⟨k, rfl⟩ : ∃ k, i = A.length + (k + 1) := ⟨i - A.length - 1, by omega⟩
        rw [List.getElem_append_right (by omega)] at this ⊢
        simpa using this
  · rw [eU]
    intro xs h
    have L : 7 ≤ xs.length := by have := h.length; simp [A, B] at this; omega
    have lt : ∀ i j, i < j → j < 7 → read xs i < read xs j := fun i j a b => read_lt h.sorted a (by omega)
    refine swap_row (by decide) q h ?_
    exact five (lt 0 1 (by omega) (by omega)) (lt 1 2 (by omega) (by omega)) (lt 2 3 (by omega) (by omega)) (lt 3 4 (by omega) (by omega))
      (lt 4 5 (by omega) (by omega)) (lt 5 6 (by omega) (by omega)) (h.rows (nodeRow 3 4) (by simp [A])) (h.rows ([3, 4, 5, 6], 1) (by simp))

/-! ### Links -/

/-- **A link that names a link may as well name what that one names.** -/
theorem link_tape {A B : Pat} {c e : ℕ} {xs : List ℕ} (c2 : 2 < c) (ce : c < e) (en : e < A.length + 1)
    (m : (([0, 1, 2, c, e, e + 1], 3) : Row × ℕ) ∈ A) (h : Admitted (A ++ ([0, 1, 2, e, A.length + 1, A.length + 2], 3) :: B) xs) :
    Admitted (A ++ ([0, 1, 2, c, A.length + 1, A.length + 2], 3) :: B) xs := by
  have L : A.length + 2 < xs.length := by have := h.length; simp at this; omega
  have lt : ∀ i j, i < j → j ≤ A.length + 2 → read xs i < read xs j := fun i j a b => read_lt h.sorted a (by omega)
  have b0 : (([0, 1, 2], 1) : Row × ℕ) ∈ A ++ ([0, 1, 2, e, A.length + 1, A.length + 2], 3) :: B := h.valid.starts.subset (by simp [base])
  refine swap_row (by omega) (link_at c2 (by omega)) h ?_
  refine link (e' := read xs (e + 1)) (lt 0 1 (by omega) (by omega)) (lt 1 2 (by omega) (by omega)) (lt 2 e (by omega) (by omega)) (lt c e ce (by omega))
    (lt e (e + 1) (by omega) (by omega)) ?_ (lt _ _ (by omega) (by omega)) (h.rows _ b0) (h.rows _ (List.mem_append_left _ m)) (h.rows ([0, 1, 2, e, A.length + 1, A.length + 2], 3) (by simp))
  rcases (show e + 1 ≤ A.length + 1 by omega).eq_or_lt with q | q
  · rw [q]
  · exact (lt _ _ q (by omega)).le

/-! ### Two Mixed tapes of different rank -/

/-- The term *move s s (s) w*. -/
def mv (w : List ℕ) : Mixed := .move .seed .seed 1 (fun _ => .seed) w
/-- Its tape over the base ε. -/
def M (w : List ℕ) : Pat := MixedRecog.tp (mv w)

theorem mv_legal {w : List ℕ} (h : ∀ i (hi : i < w.length), w[i] < i + 1) : (mv w).legal :=
  (TapeText.legal_t 1 .seed .seed .seed _ _).2.2.mpr ⟨trivial, trivial, fun _ => trivial, fun i hi => by simpa [add_comm] using h i hi⟩
theorem M_eps (w : List ℕ) : (mv w).tape epsStep = M w := MixedRecog.tp_eps _
theorem M_in {w : List ℕ} (h : (mv w).legal) : InLanguage epsStep (M w) := ⟨mv w, h, MixedRecog.tp_eps _⟩
theorem M_rank {v w : List ℕ} (hv : (mv v).legal) (hw : (mv w).legal) (h : (mv v).cmp (mv w) = .lt) :
    ∃ x y, HasRankRaw (M v) x ∧ HasRankRaw (M w) y ∧ x < y :=
  ⟨_, _, M_eps v ▸ (Mixed.literal epsilon_jump _ hv).2, M_eps w ▸ (Mixed.literal epsilon_jump _ hw).2,
    (Mixed.cmp_lt_iff epsilon_jump _ _).mp h⟩

theorem legal2 : (mv [0, 1, 2]).legal ∧ (mv [0, 1, 1]).legal := by
  constructor <;> refine mv_legal fun i hi => ?_ <;> have hi : i < 3 := hi <;> interval_cases i <;> simp
theorem legal3 : (mv [0, 1, 1, 2]).legal ∧ (mv [0, 1, 1, 1]).legal := by
  constructor <;> refine mv_legal fun i hi => ?_ <;> have hi : i < 4 := hi <;> interval_cases i <;> simp

theorem split2 : ∃ A : Pat, A.length = 46 ∧ (([0, 1, 2, 25, 46, 47], 3) : Row × ℕ) ∈ A ∧
    M [0, 1, 2] = A ++ [([0, 1, 2, 46, 47, 48], 3)] ∧ M [0, 1, 1] = A ++ [([0, 1, 2, 25, 47, 48], 3)] :=
  ⟨(M [0, 1, 2]).take 46, by decide +kernel⟩
theorem split3 : ∃ A : Pat, A.length = 47 ∧ (([0, 1, 2, 25, 46, 47], 3) : Row × ℕ) ∈ A ∧
    M [0, 1, 1, 2] = A ++ [([0, 1, 2, 46, 48, 49], 3)] ∧ M [0, 1, 1, 1] = A ++ [([0, 1, 2, 25, 48, 49], 3)] :=
  ⟨(M [0, 1, 1, 2]).take 47, by decide +kernel⟩

/-- **Every chart of the first tape is a chart of the second.** -/
theorem fit_sub {xs : List ℕ} (h : Admitted (M [0, 1, 2]) xs) : Admitted (M [0, 1, 1]) xs := by
  obtain ⟨A, l, m, e, e'⟩ := split2
  have := link_tape (A := A) (B := []) (c := 25) (e := 46) (xs := xs) (by omega) (by omega) (by omega) m (by rw [l]; exact e ▸ h)
  rw [l] at this; exact e' ▸ this
/-- **Both are Mixed, equally long, and the first has the larger rank.** -/
theorem fit_rank : InLanguage epsStep (M [0, 1, 2]) ∧ InLanguage epsStep (M [0, 1, 1]) ∧ (M [0, 1, 2]).length = 47 ∧ (M [0, 1, 1]).length = 47 ∧
    ∃ x y, HasRankRaw (M [0, 1, 1]) x ∧ HasRankRaw (M [0, 1, 2]) y ∧ x < y :=
  ⟨M_in legal2.1, M_in legal2.2, by decide +kernel, by decide +kernel, M_rank legal2.2 legal2.1 (by decide +kernel)⟩
/-- **If F is total, there is such a chart.** -/
theorem fit_chart (H : Leveled) : ∃ xs, Admitted (M [0, 1, 2]) xs :=
  RealizeTapeSupply.of_F (AppReverseF.leveled_iff_ftotal.mp H) _ (mixed_valid (M_in legal2.1))

/-- The same with a link two places after the row that it names. -/
theorem far_sub {xs : List ℕ} (h : Admitted (M [0, 1, 1, 2]) xs) : Admitted (M [0, 1, 1, 1]) xs := by
  obtain ⟨A, l, m, e, e'⟩ := split3
  have := link_tape (A := A) (B := []) (c := 25) (e := 46) (xs := xs) (by omega) (by omega) (by omega) m (by rw [l]; exact e ▸ h)
  rw [l] at this; exact e' ▸ this
theorem far_rank : InLanguage epsStep (M [0, 1, 1, 2]) ∧ InLanguage epsStep (M [0, 1, 1, 1]) ∧
    ∃ x y, HasRankRaw (M [0, 1, 1, 1]) x ∧ HasRankRaw (M [0, 1, 1, 2]) y ∧ x < y :=
  ⟨M_in legal3.1, M_in legal3.2, M_rank legal3.2 legal3.1 (by decide +kernel)⟩

end Dse
end LogicUnity.CrossRepo.MainBench
