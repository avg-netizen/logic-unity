import LogicUnity.CrossRepo.MatrixTapeRank
import LogicUnity.CrossRepo.QiEvaluatorTotality

/-! Qi's rank and Qi's f on the tape of a matrix, written as recursions on the matrix. -/
namespace LogicUnity.CrossRepo.MatrixTape

open LogicUnity.TrackA LogicUnity.CrossRepo.ParentMatrix
open LogicUnity.TrackA.Raw hiding sh
open LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RawMacroLeaves
open LogicUnity.CrossRepo.QiEvaluator

/-! ### The last row, case by case -/

theorem ok_front {h : ℕ} {W : Lay} {x : Col × ℕ} (o : Ok h (W ++ [x])) :
    Ok h W ∧ (∀ p ∈ x.1, p < W.length) ∧ x.1.length ≤ h ∧ h + 1 ≤ x.2 := by
  refine ⟨⟨o.one, ?_, fun x hx => o.height x (by simp [hx]), fun x hx => o.width x (by simp [hx])⟩, ?_, ?_, ?_⟩
  · intro j hj p hp
    exact o.left j (by simp; omega) p (by rw [List.getElem_append_left hj]; exact hp)
  · intro p hp
    exact o.left W.length (by simp) p (by simpa using hp)
  · exact o.height x (by simp)
  · exact o.width x (by simp)

theorem tape_zero {W : Lay} {L : Col} {h : ℕ} (o : Ok h W) (hL : ∀ p ∈ L, p < W.length) : tape (W ++ [(L, 0)]) = tape W := by
  rw [tape_last o hL]; simp [band]

theorem last_blank {W : Lay} {L : Col} {h w : ℕ} (o : Ok h W) (hL : ∀ p ∈ L, p < W.length) (hw : w = 0 ∨ 2 ≤ w ∧ L.length < w) :
    case (tape (W ++ [(L, w + 1)])) = .del ∧ (tape (W ++ [(L, w + 1)])).dropLast = tape (W ++ [(L, w)]) := by
  rw [tape_snoc o hL, mk_blank hw]
  exact ⟨case_del (by simp), List.dropLast_concat⟩

theorem last_zero {W : Lay} {h : ℕ} (o : Ok h W) :
    case (tape (W ++ [([], 2)])) = .successor ∧ (tape (W ++ [([], 2)])).dropLast = tape (W ++ [([], 1)]) := by
  have e := tape_snoc o (L := []) (by simp) 1
  have m : mk (pos W) [] (3 + wid W) 1 = ([0, 1, 2, 3 + wid W + 1, 3 + wid W + 2], 2) := rfl
  rw [show (2 : ℕ) = 1 + 1 from rfl, e, m]
  have c := case_successor (Z := rows (pos (W ++ [(([] : Col), 1)])) 3 (W ++ [([], 1)])) (i := 3 + wid W + 1)
  rw [← tape] at c
  exact ⟨c, List.dropLast_concat⟩

theorem last_one {W : Lay} {h c : ℕ} (oW : Ok h W) (hc : c < W.length) : case (tape (W ++ [([c], 2)])) = .limit ∧
    ∀ m, ∃ V, Ok h V ∧ cols V = expandAt (cols W) [c] c (2 ^ m - 1) ∧ E (tape (W ++ [([c], 2)])) m = some (tape V) := by
  have hL : ∀ p ∈ [c], p < W.length := by simpa using hc
  obtain ⟨U, ⟨C, u⟩, rfl⟩ : ∃ U x, W = U ++ [x] := by
    rcases List.eq_nil_or_concat W with rfl | ⟨U, x, rfl⟩
    · simp at hc
    · exact ⟨U, x, by simp⟩
  obtain ⟨oU, hC, hCl, hu⟩ := ok_front oW
  simp only at hC hCl hu
  have h1 := oW.one
  have oW' : Ok h (U ++ [(C, u + 1)]) := by
    refine ok_append oU ?_ ?_ ?_
    · intro j hj p hp
      simp only [List.length_singleton, Nat.lt_one_iff] at hj; subst hj
      exact hC p (by simpa using hp)
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; exact hCl
    · intro x hx; simp only [List.mem_singleton] at hx; subst hx; simp only; omega
  have hc' : c < (U ++ [(C, u + 1)]).length := by simpa using hc
  have cW : cols (U ++ [(C, u + 1)]) = cols (U ++ [(C, u)]) := by simp [cols]
  have lenW : (cols (U ++ [(C, u)])).length = (U ++ [(C, u)]).length := by simp [cols]
  have e := tape_snoc oW hL 1
  have mm : mk (pos (U ++ [(C, u)])) [c] (3 + wid (U ++ [(C, u)])) 1 =
      ([0, 1, 2, pos (U ++ [(C, u)]) c, 3 + wid (U ++ [(C, u)]) + 1, 3 + wid (U ++ [(C, u)]) + 2], 3) := rfl
  have e1 : tape (U ++ [(C, u)] ++ [([c], 1)]) = tape (U ++ [(C, u + 1)]) := by
    have a := tape_snoc oW hL 0
    rw [mk_blank (Or.inl rfl), tape_zero oW hL] at a
    rw [show (1 : ℕ) = 0 + 1 from rfl, a, tape_snoc oU hC u, mk_blank (Or.inr ⟨by omega, by omega⟩)]
    simp [Nat.add_assoc]
  have posc : pos (U ++ [(C, u)]) c = pos (U ++ [(C, u + 1)]) c := by
    have : c ≤ U.length := by simp at hc; omega
    rw [pos_left this, pos_left this]
  rw [show (2 : ℕ) = 1 + 1 from rfl, e, mm]
  refine ⟨?_, fun m => ?_⟩
  · have cs := case_limit (Z := rows (pos (U ++ [(C, u)] ++ [([c], 1)])) 3 (U ++ [(C, u)] ++ [([c], 1)]))
      (i := 3 + wid (U ++ [(C, u)]) + 1) (d := pos (U ++ [(C, u)]) c)
    rw [← tape] at cs
    exact cs
  · have run := eiter_tape m oW' hc'
    refine ⟨steps c m (U ++ [(C, u + 1)]), run.2, ?_, ?_⟩
    · rw [cols_steps (S := cols (U ++ [(C, u)])) (by rw [lenW]; exact hc) m (n := 0) (by rw [cW]; simp [reps]),
        expandAt_one (by rw [lenW]; exact hc)]
      · simp
      · intro p hp
        have g : (cols (U ++ [(C, u)])).getD c [] = ((U ++ [(C, u)])[c]).1 := by
          rw [List.getD_eq_getElem _ _ (by rw [lenW]; exact hc)]; simp only [cols, List.getElem_map]
        rw [g] at hp
        exact oW.left c hc p hp
    · unfold E
      rw [List.getLast?_append, List.getLast?_singleton, Option.some_or, List.dropLast_concat]
      rw [e1, ← run.1, posc]; rfl

theorem last_high {W : Lay} {L : Col} {h c : ℕ} (oW : Ok h W) (hL : ∀ p ∈ L, p < W.length) (hLh : L.length ≤ h)
    (L2 : 2 ≤ L.length) (ctl : L.getLast? = some c) : case (tape (W ++ [(L, L.length + 1)])) = .M ∧
    ∃ V, Ok h V ∧ cols V = expandAt (cols W) L c 1 ∧ M (tape (W ++ [(L, L.length + 1)])) = some (tape V) := by
  have hc : c < W.length := hL c (List.mem_of_getLast? ctl)
  have cp := copied_tape oW hc hLh hL L2 ctl
  refine ⟨?_, copyLay W L c, ok_copyLay oW hc hLh hL, cols_copyLay W L c, M_tape cp⟩
  have ctl' : L[L.length - 1]? = some c := by rw [← List.getLast?_eq_getElem?]; exact ctl
  have e := tape_snoc oW hL L.length
  rw [e] at cp ⊢
  simp only [mk, if_neg (show ¬ L.length = 0 by omega), if_neg (show ¬ L.length = 1 by omega), ctl'] at cp ⊢
  refine case_M (by simp) cp ?_
  have : 3 ≤ pos W c := by unfold pos; omega
  rw [List.range'_succ]
  simp only [List.cons_append, List.take_succ_cons]
  intro a
  have := (List.cons.inj a).1
  omega

/-! ### f and the rank as recursions on matrices -/

/-- Qi's f on matrices. -/
inductive Value : Mat → ℕ → ℕ → Prop
  | nil {m} : 0 < m → Value [] m (m * 2 ^ m)
  | zero {S m v} (g : ℕ → ℕ) : g 0 = m → (∀ i < 2 ^ m, Value S (g i) (g (i + 1))) → g (2 ^ m) = v → Value (S ++ [[]]) m v
  | one {S c m v} : Value (expandAt S [c] c (2 ^ m - 1)) m v → Value (S ++ [[c]]) m v
  | high {S L c m v} : 2 ≤ L.length → L.getLast? = some c → Value (expandAt S L c 1) m v → Value (S ++ [L]) m v

/-- Qi's rank on matrices. -/
inductive Rank : Mat → Ordinal.{0} → Prop
  | nil : Rank [] 0
  | zero {S a} : Rank S a → Rank (S ++ [[]]) (a + 1)
  | one {S c} (f : ℕ → Ordinal.{0}) : (∀ m, Rank (expandAt S [c] c (2 ^ (m + 1) - 1)) (f m)) → Rank (S ++ [[c]]) (⨆ m, f m)
  | high {S L c a} : 2 ≤ L.length → L.getLast? = some c → Rank (expandAt S L c 1) a → Rank (S ++ [L]) a

/-- What a tape whose last band is cut at `w` stands for. -/
def Reads (h : ℕ) (p : Pat) (P : Mat) : Prop :=
  (∃ V, Ok h V ∧ p = tape V ∧ cols V = P) ∨
  (∃ W L w, Ok h W ∧ (∀ q ∈ L, q < W.length) ∧ L.length ≤ h ∧ 2 ≤ w ∧ L.length < w ∧ p = tape (W ++ [(L, w)]) ∧ cols W ++ [L] = P) ∨
  (∃ W L, Ok h W ∧ (∀ q ∈ L, q < W.length) ∧ p = tape (W ++ [(L, 1)]) ∧ cols W = P)

/-- One look at a tape that reads `P`: the case, and what the call reads. -/
inductive Look (h : ℕ) (p : Pat) : Mat → Prop
  | nil : case p = .zero → Look h p []
  | del {P} : case p = .del → Reads h p.dropLast P → Look h p P
  | zero {S} : case p = .successor → Reads h p.dropLast S → Look h p (S ++ [[]])
  | one {S c} : case p = .limit → (∀ m, ∃ q, E p m = some q ∧ Reads h q (expandAt S [c] c (2 ^ m - 1))) → Look h p (S ++ [[c]])
  | high {S L c} : case p = .M → 2 ≤ L.length → L.getLast? = some c →
      (∃ q, M p = some q ∧ Reads h q (expandAt S L c 1)) → Look h p (S ++ [L])

theorem Reads.look {h : ℕ} {p : Pat} {P : Mat} (r : Reads h p P) : Look h p P := by
  have main : ∀ W L w, Ok h W → (∀ q ∈ L, q < W.length) → L.length ≤ h → 2 ≤ w → L.length < w →
      Look h (tape (W ++ [(L, w)])) (cols W ++ [L]) := by
    intro W L w o hL hLh w2 wL
    by_cases big : 2 < w ∧ L.length + 1 < w
    · obtain ⟨u, rfl⟩ : ∃ u, w = u + 1 := ⟨w - 1, by omega⟩
      have b := last_blank o hL (w := u) (Or.inr ⟨by omega, by omega⟩)
      exact .del b.1 (Or.inr (Or.inl ⟨W, L, u, o, hL, hLh, by omega, by omega, b.2, rfl⟩))
    · rcases Nat.lt_or_ge L.length 2 with l2 | l2
      · have w' : w = 2 := by omega
        subst w'
        match L, l2, hL with
        | [], _, _ =>
          have b := last_zero o
          exact .zero b.1 (Or.inr (Or.inr ⟨W, [], o, by simp, b.2, rfl⟩))
        | [c], _, hL =>
          have b := last_one o (hL c (by simp))
          refine .one b.1 fun m => ?_
          obtain ⟨V, oV, cV, e⟩ := b.2 m
          exact ⟨_, e, Or.inl ⟨V, oV, rfl, cV⟩⟩
      · have w' : w = L.length + 1 := by omega
        subst w'
        obtain ⟨c, ctl⟩ : ∃ c, L.getLast? = some c := by
          cases e : L.getLast? with
          | none => rw [List.getLast?_eq_none_iff] at e; subst e; simp at l2
          | some c => exact ⟨c, rfl⟩
        obtain ⟨b, V, oV, cV, e⟩ := last_high o hL hLh l2 ctl
        exact .high b l2 ctl ⟨_, e, Or.inl ⟨V, oV, rfl, cV⟩⟩
  rcases r with ⟨V, o, rfl, rfl⟩ | ⟨W, L, w, o, hL, hLh, w2, wL, rfl, rfl⟩ | ⟨W, L, o, hL, rfl, rfl⟩
  · rcases List.eq_nil_or_concat V with rfl | ⟨W, ⟨L, w⟩, rfl⟩
    · exact .nil (by simp [tape, rows, case, base])
    · rw [List.concat_eq_append] at o ⊢
      obtain ⟨oW, hL, hLh, hw⟩ := ok_front o
      have := oW.one
      have r := main W L w oW hL hLh (by simp only at hw; omega) (by simp only at hw hLh; omega)
      simpa [cols] using r
  · exact main W L w o hL hLh w2 wL
  · have b := last_blank o hL (w := 0) (Or.inl rfl)
    rw [tape_zero o hL] at b
    exact .del b.1 (Or.inl ⟨W, o, b.2, rfl⟩)

theorem value_of_computes {h : ℕ} {p : Pat} {m v : ℕ} (k : Computes p m v) : ∀ {P : Mat}, Reads h p P → Value P m v := by
  induction k with
  | zero tag hm => intro P r; cases r.look <;> simp_all; exact .nil hm
  | del tag _ ih =>
    intro P r
    cases r.look with
    | del _ s => exact ih s
    | _ => simp_all
  | succ tag g start _ finish ih =>
    intro P r
    cases r.look with
    | zero _ s => exact .zero g start (fun i hi => ih i hi s) finish
    | _ => simp_all
  | lim tag e _ ih =>
    intro P r
    cases r.look with
    | one _ s =>
      obtain ⟨q, e', s⟩ := s _
      rw [e] at e'
      exact .one (ih (Option.some.inj e' ▸ s))
    | _ => simp_all
  | trans tag e _ ih =>
    intro P r
    cases r.look with
    | high _ l2 ctl s =>
      obtain ⟨q, e', s⟩ := s
      rw [e] at e'
      exact .high l2 ctl (ih (Option.some.inj e' ▸ s))
    | _ => simp_all

theorem rank_of_hasRank {h : ℕ} {p : Pat} {a : Ordinal.{0}} (k : HasRankRaw p a) : ∀ {P : Mat}, Reads h p P → Rank P a := by
  induction k with
  | zero tag => intro P r; cases r.look <;> simp_all; exact .nil
  | del tag _ ih =>
    intro P r
    cases r.look with
    | del _ s => exact ih s
    | _ => simp_all
  | succ tag _ ih =>
    intro P r
    cases r.look with
    | zero _ s => exact .zero (ih s)
    | _ => simp_all
  | lim f q tag e _ ih =>
    intro P r
    cases r.look with
    | one _ s =>
      refine .one f fun m => ?_
      obtain ⟨q, e', s⟩ := s (m + 1)
      rw [e] at e'
      exact ih m (Option.some.inj e' ▸ s)
    | _ => simp_all
  | trans tag e _ ih =>
    intro P r
    cases r.look with
    | high _ l2 ctl s =>
      obtain ⟨q, e', s⟩ := s
      rw [e] at e'
      exact .high l2 ctl (ih (Option.some.inj e' ▸ s))
    | _ => simp_all

theorem reads_matrix {P : Mat} (left : Leftward P) : Reads (height P) (tape (lay (height P) P)) P :=
  Or.inl ⟨_, ok_matrix left, rfl, cols_lay _ _⟩

/-- The rank of the tape of a matrix is the rank of the matrix. -/
theorem rank_matrix {P : Mat} (left : Leftward P) {a : Ordinal.{0}} (r : HasRankRaw (tape (lay (height P) P)) a) : Rank P a :=
  rank_of_hasRank r (reads_matrix left)

/-- Qi's f on the tape of a matrix is `Value`. -/
theorem value_matrix {P : Mat} (left : Leftward P) {m v : ℕ} (r : Computes (tape (lay (height P) P)) m v) : Value P m v :=
  value_of_computes r (reads_matrix left)

/-- If Qi's f is total on the valid tapes, the recursion `Value` is total on the matrices. -/
theorem value_total_of_total (all : ∀ T, Valid T → ∀ m, 0 < m → ∃ v, Computes T m v) {P : Mat} (left : Leftward P)
    {m : ℕ} (hm : 0 < m) : ∃ v, Value P m v :=
  (all _ (valid_tape (ok_matrix left)) m hm).imp fun _ => value_matrix left

end LogicUnity.CrossRepo.MatrixTape

#print axioms LogicUnity.CrossRepo.MatrixTape.rank_matrix
#print axioms LogicUnity.CrossRepo.MatrixTape.value_total_of_total
