import LogicUnity.CrossRepo.BoundedForm
import LogicUnity.CrossRepo.QiUnprovable
import LogicUnity.CrossRepo.RoadCrossRootMainComp

/-! "Qi's f is total" as a sentence `∀ e, ∀ m, ∃ w, Q (e, m, w)` with a bounded formula `Q`.

f is computed by a machine with a stack (`next`), which is a computable function (`next_computable`); it stops with v exactly when `Computes p m v`
(`run_iff`). So the graph of f has a bounded form (`BoundedForm.sg_of_partrec`): **`exists_form`**. In it, `Q (e, m, w)` for the code `e`
of a tape and `0 < m` implies that f has a value `≤ w` there.
**`no_certificate_pair`**: the search for such a `w`, over the pairs `(e, m)` and for any coding of the tapes, has no certificate (as `QiUnprovable.no_certificate`). -/
namespace LogicUnity.CrossRepo.QiForm

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.QiEvaluator
open LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.OmegaLinedSeeds LogicUnity.CrossRepo.BoundedForm
open LogicUnity.CrossRepo.RoadCrossRoot.Comp

/-- Tapes with the number of evaluations still to be done, and the present argument. -/
abbrev State := List (Pat × ℕ) × ℕ

/-- One step for the uppermost tape. -/
def act (p : Pat) (s : List (Pat × ℕ)) (m : ℕ) : State :=
  if Raw.case p = .zero then (s, m * 2 ^ m)
  else if Raw.case p = .successor then ((p.dropLast, 2 ^ m) :: s, m)
  else if Raw.case p = .limit then (((rawStep p (m - 1)).getD [], 1) :: s, m)
  else (((rawStep p 0).getD [], 1) :: s, m)

def next (q : State) : State :=
  match q.1 with
  | [] => q
  | t :: s => if t.2 = 0 then (s, q.2) else act t.1 ((t.1, t.2 - 1) :: s) q.2

@[rcomp] theorem act_computable : Computable fun q : Pat × List (Pat × ℕ) × ℕ => act q.1 q.2.1 q.2.2 := by comp

theorem next_computable : Computable next := by comp

/-! ### The machine is right -/

theorem case_nil : Raw.case [] = .del := by decide

theorem not_nil {p : Pat} {m v : ℕ} (h : Computes p m v) : p ≠ [] := by
  induction h with
  | zero e | succ e | lim e | trans e => rintro rfl; rw [case_nil] at e; cases e
  | del _ _ ih => rintro rfl; exact ih rfl

/-- What a call that is not a repetition leads to. -/
theorem computes_call {p : Pat} {m v : ℕ} (h0 : Raw.case p ≠ .zero) (h1 : Raw.case p ≠ .successor) (hm : 0 < m) :
    Computes p m v ↔ Computes ((rawStep p (if Raw.case p = .limit then m - 1 else 0)).getD []) m v := by
  cases e : Raw.case p with
  | zero => exact absurd e h0
  | successor => exact absurd e h1
  | del =>
    simp only [rawStep, e, if_neg (show ¬ Raw.Case.del = .limit by decide), if_true, Option.getD_some]
    refine ⟨fun h => ?_, .del e⟩
    cases h with
    | del _ h => exact h
    | zero e' | succ e' | lim e' | trans e' => rw [e] at e'; cases e'
  | limit =>
    simp only [rawStep, e, if_true, show m - 1 + 1 = m by omega]
    constructor
    · intro h
      cases h with
      | lim _ q h => rw [q]; exact h
      | zero e' | succ e' | del e' | trans e' => rw [e] at e'; cases e'
    · intro h
      cases q : E p m with
      | none => rw [q] at h; exact absurd rfl (not_nil h)
      | some q' => rw [q] at h; exact .lim e q h
  | M =>
    simp only [rawStep, e, if_neg (show ¬ Raw.Case.M = .limit by decide), if_true]
    constructor
    · intro h
      cases h with
      | trans _ q h => rw [q]; exact h
      | zero e' | succ e' | del e' | lim e' => rw [e] at e'; cases e'
    · intro h
      cases q : M p with
      | none => rw [q] at h; exact absurd rfl (not_nil h)
      | some q' => rw [q] at h; exact .trans e q h

theorem act_call {p : Pat} {s : List (Pat × ℕ)} {m : ℕ} (h0 : Raw.case p ≠ .zero) (h1 : Raw.case p ≠ .successor) :
    act p s m = (((rawStep p (if Raw.case p = .limit then m - 1 else 0)).getD [], 1) :: s, m) := by
  unfold act; rw [if_neg h0, if_neg h1]; split_ifs <;> rfl

/-- `k` evaluations of `p`, one after the other. -/
def Many (p : Pat) (k m v : ℕ) : Prop := ∃ g : ℕ → ℕ, g 0 = m ∧ g k = v ∧ ∀ i < k, Computes p (g i) (g (i + 1))

theorem many_succ {p : Pat} {k m v : ℕ} : Many p (k + 1) m v ↔ ∃ u, Computes p m u ∧ Many p k u v := by
  constructor
  · rintro ⟨g, rfl, rfl, h⟩
    exact ⟨g 1, h 0 (by omega), fun i => g (i + 1), rfl, rfl, fun i hi => h (i + 1) (by omega)⟩
  · rintro ⟨u, h, g, rfl, rfl, hg⟩
    refine ⟨fun i => if i = 0 then m else g (i - 1), rfl, by simp, fun i hi => ?_⟩
    rcases i with _ | i
    · simpa using h
    · simpa using hg i (by omega)

theorem many_one {p : Pat} {m v : ℕ} : Many p 1 m v ↔ Computes p m v := by
  rw [many_succ]
  constructor
  · rintro ⟨u, h, g, rfl, rfl, _⟩; exact h
  · exact fun h => ⟨v, h, fun _ => v, rfl, rfl, by simp⟩

def Reach (q q' : State) : Prop := ∃ n, next^[n] q = q'

theorem Reach.trans {q q' q'' : State} : Reach q q' → Reach q' q'' → Reach q q'' := by
  rintro ⟨n, rfl⟩ ⟨k, rfl⟩; exact ⟨k + n, Function.iterate_add_apply _ _ _ _⟩

theorem Reach.one (q : State) : Reach q (next q) := ⟨1, rfl⟩

theorem reach_many {p : Pat} (one : ∀ {m v : ℕ}, Computes p m v → ∀ k s, Reach ((p, k + 1) :: s, m) ((p, k) :: s, v)) (s : List (Pat × ℕ)) :
    ∀ k {m v : ℕ}, Many p k m v → Reach ((p, k) :: s, m) (s, v) := by
  intro k
  induction k with
  | zero => rintro m v ⟨g, rfl, rfl, _⟩; exact Reach.one _
  | succ k ih => intro m v h; obtain ⟨u, h, h'⟩ := many_succ.1 h; exact (one h k s).trans (ih h')

theorem reach {p : Pat} {m v : ℕ} (h : Computes p m v) : ∀ k s, Reach ((p, k + 1) :: s, m) ((p, k) :: s, v) := by
  induction h with
  | zero e hm =>
    intro k s
    refine ⟨1, ?_⟩
    simp [next, act, e]
  | @succ p m v e g g0 hg gv ih =>
    intro k s
    have first : next ((p, k + 1) :: s, m) = ((p.dropLast, 2 ^ m) :: (p, k) :: s, m) := by simp [next, act, e]
    refine (first ▸ Reach.one ((p, k + 1) :: s, m) : Reach _ ((p.dropLast, 2 ^ m) :: (p, k) :: s, m)).trans ?_
    have go : ∀ j ≤ 2 ^ m, Reach ((p.dropLast, 2 ^ m) :: (p, k) :: s, m) ((p.dropLast, 2 ^ m - j) :: (p, k) :: s, g j) := by
      intro j
      induction j with
      | zero => exact fun _ => ⟨0, by simp [g0]⟩
      | succ j ihj =>
        intro hj
        refine (ihj (by omega)).trans ?_
        have := ih j (by omega) (2 ^ m - (j + 1)) ((p, k) :: s)
        rwa [show 2 ^ m - (j + 1) + 1 = 2 ^ m - j by omega] at this
    have := go (2 ^ m) le_rfl
    rw [Nat.sub_self, gv] at this
    exact this.trans (Reach.one _)
  | @del p m v e h ih =>
    intro k s
    have := act_call (p := p) (s := (p, k) :: s) (m := m) (by rw [e]; decide) (by rw [e]; decide)
    have first : next ((p, k + 1) :: s, m) = ((p.dropLast, 1) :: (p, k) :: s, m) := by
      simp only [next, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero k), this]
      simp [rawStep, e]
    exact (first ▸ Reach.one ((p, k + 1) :: s, m) : Reach _ ((p.dropLast, 1) :: (p, k) :: s, m)).trans ((ih 0 _).trans (Reach.one _))
  | @lim p q m v e hq h ih =>
    intro k s
    have mp := h.positive.1
    have := act_call (p := p) (s := (p, k) :: s) (m := m) (by rw [e]; decide) (by rw [e]; decide)
    have first : next ((p, k + 1) :: s, m) = ((q, 1) :: (p, k) :: s, m) := by
      simp only [next, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero k), this]
      simp [rawStep, e, show m - 1 + 1 = m by omega, hq]
    exact (first ▸ Reach.one ((p, k + 1) :: s, m) : Reach _ ((q, 1) :: (p, k) :: s, m)).trans ((ih 0 _).trans (Reach.one _))
  | @trans p q m v e hq h ih =>
    intro k s
    have := act_call (p := p) (s := (p, k) :: s) (m := m) (by rw [e]; decide) (by rw [e]; decide)
    have first : next ((p, k + 1) :: s, m) = ((q, 1) :: (p, k) :: s, m) := by
      simp only [next, Nat.add_sub_cancel, if_neg (Nat.succ_ne_zero k), this]
      simp [rawStep, e, hq]
    exact (first ▸ Reach.one ((p, k + 1) :: s, m) : Reach _ ((q, 1) :: (p, k) :: s, m)).trans ((ih 0 _).trans (Reach.one _))

/-- If the machine stops, it has done the evaluations on the stack. -/
theorem back : ∀ n {p : Pat} {k m w : ℕ} {s : List (Pat × ℕ)}, 0 < m → next^[n] ((p, k) :: s, m) = ([], w) →
    ∃ v n', n' < n ∧ 0 < v ∧ Many p k m v ∧ next^[n'] (s, v) = ([], w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p k m w s hm h
    obtain _ | n := n
    · simp at h
    rw [Function.iterate_succ_apply] at h
    obtain _ | k := k
    · exact ⟨m, n, by omega, hm, ⟨fun _ => m, rfl, rfl, by simp⟩, by simpa [next] using h⟩
    have nx : next ((p, k + 1) :: s, m) = act p ((p, k) :: s) m := by simp [next]
    rw [nx] at h
    -- one evaluation of `p`, then the other `k`
    suffices one : ∃ u n', n' < n + 1 ∧ 0 < u ∧ Computes p m u ∧ next^[n'] ((p, k) :: s, u) = ([], w) by
      obtain ⟨u, n', l, u0, c, h⟩ := one
      obtain ⟨v, n'', l', v0, c', h'⟩ := ih n' l u0 h
      exact ⟨v, n'', by omega, v0, many_succ.2 ⟨u, c, c'⟩, h'⟩
    by_cases e0 : Raw.case p = .zero
    · rw [act, if_pos e0] at h
      exact ⟨_, n, by omega, Nat.mul_pos hm (by positivity), .zero e0 hm, h⟩
    by_cases e1 : Raw.case p = .successor
    · rw [act, if_neg e0, if_pos e1] at h
      obtain ⟨v, n', l, v0, ⟨g, g0, gv, hg⟩, h⟩ := ih n (by omega) hm h
      exact ⟨v, n', by omega, v0, .succ e1 g g0 hg gv, h⟩
    · rw [act_call e0 e1] at h
      obtain ⟨v, n', l, v0, c, h⟩ := ih n (by omega) hm h
      exact ⟨v, n', by omega, v0, (computes_call e0 e1 hm).2 (many_one.1 c), h⟩

theorem next_end (w : ℕ) (n : ℕ) : next^[n] ([], w) = ([], w) := Function.iterate_fixed rfl n

/-- **The machine computes f.** -/
theorem run_iff {p : Pat} {m v : ℕ} (hm : 0 < m) : Computes p m v ↔ Reach ([(p, 1)], m) ([], v) := by
  constructor
  · exact fun h => (reach h 0 []).trans (Reach.one _)
  · rintro ⟨n, h⟩
    obtain ⟨u, n', _, _, c, h⟩ := back n hm h
    rw [next_end] at h
    obtain rfl : u = v := (Prod.mk.inj h).2
    exact many_one.1 c

/-! ### The sentence -/

def begin (o : Option Pat) (m : ℕ) : State :=
  match o with
  | none => ([], 0)
  | some p => if patternSyntax p && decide (0 < m) then ([(p, 1)], m) else ([], 0)

theorem begin_computable : Computable fun q : Option Pat × ℕ => begin q.1 q.2 := by comp

theorem code_computable : Computable QiUnprovable.code := Computable.decode

attribute [local irreducible] QiUnprovable.code

/-- The first state for the code `e` and the argument `m`; for other `e`, and for `m = 0`, the machine stops at once. -/
def start (x : ℕ) : State := begin (QiUnprovable.code x.unpair.1) x.unpair.2

theorem start_computable : Computable start :=
  begin_computable.comp ((code_computable.comp (Computable.fst.comp Computable.unpair)).pair (Computable.snd.comp Computable.unpair))

/-- The value at which the machine stops. -/
def final (x : ℕ) : Part ℕ :=
  (Nat.rfind fun n => Part.some (decide ((next^[n] (start x)).1 = []))).map fun n => (next^[n] (start x)).2

theorem until_partrec {σ : Type} [Primcodable σ] {f : σ → σ} (hf : Computable f) {s : ℕ → σ} (hs : Computable s) {d : σ → Bool}
    (hd : Computable d) {o : σ → ℕ} (ho : Computable o) :
    Partrec fun x => (Nat.rfind fun n => Part.some (d (f^[n] (s x)))).map fun n => o (f^[n] (s x)) := by
  have it : Computable fun q : ℕ × ℕ => f^[q.2] (s q.1) := (iterate_comp hf).comp ((hs.comp .fst).pair .snd)
  have a : Computable fun q : ℕ × ℕ => d (f^[q.2] (s q.1)) := hd.comp it
  exact (Partrec.rfind (p := fun x n => Part.some (d (f^[n] (s x)))) a.partrec).map (ho.comp it).to₂

theorem stopped_computable : Computable fun q : State => decide (q.1 = []) := by
  have : Computable fun q : State => q.1.length == 0 := by comp
  exact this.of_eq fun q => by rcases q with ⟨_ | _, _⟩ <;> simp

theorem final_partrec : Nat.Partrec final :=
  Partrec.nat_iff.1 (until_partrec next_computable start_computable stopped_computable .snd)

theorem mem_final {x v : ℕ} : v ∈ final x ↔ Reach (start x) ([], v) := by
  simp only [final, Part.mem_map_iff, Nat.mem_rfind, Part.mem_some_iff]
  constructor
  · rintro ⟨n, ⟨h, _⟩, rfl⟩
    exact ⟨n, Prod.ext (by simpa using h.symm) rfl⟩
  · rintro ⟨n, h⟩
    have ex : ∃ n, (next^[n] (start x)).1 = [] := ⟨n, by rw [h]⟩
    classical
    have hf := Nat.find_spec ex
    refine ⟨Nat.find ex, ⟨by simpa using hf, fun {k} hk => by simpa using Nat.find_min ex hk⟩, ?_⟩
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.find_min' ex (show (next^[n] (start x)).1 = [] by rw [h]))
    rw [Nat.add_comm, Function.iterate_add_apply, show next^[Nat.find ex] (start x) = ([], (next^[Nat.find ex] (start x)).2) from
      Prod.ext hf rfl, next_end] at h
    exact (Prod.mk.inj h).2

theorem final_valid {e m : ℕ} {T : Pat} (he : QiUnprovable.code e = some T) (vT : Valid T) (hm : 0 < m) (v : ℕ) :
    v ∈ final (Nat.pair e m) ↔ Computes T m v := by
  rw [mem_final, run_iff hm]
  have : start (Nat.pair e m) = ([(T, 1)], m) := by
    simp [start, begin, he, valid_iff_syntax.1 vT, hm]
  rw [this]

/-- **The sentence.** There is a bounded formula `Q` such that `∀ e, ∀ m, ∃ w, Q (e, m, w)` says that f is total, and `Q (e, m, w)` for the code
`e` of a tape and `0 < m` implies that f has a value `≤ w` there. -/
theorem exists_form : ∃ Q : (Fin 3 → ℕ) → Prop, Bdd Q ∧
    (∀ e m w, Q ![e, m, w] → ∀ T, QiUnprovable.code e = some T → Valid T → 0 < m → ∃ v ≤ w, Computes T m v) ∧
    ((∀ e m, ∃ w, Q ![e, m, w]) ↔ ∀ T, Valid T → ∀ m, 0 < m → ∃ v, Computes T m v) := by
  obtain ⟨G, hG, hg⟩ := (sg_of_partrec final_partrec).at (n := 2) 0 1
  -- variables of G: the witness, the argument, the value
  have pairB : Bdd (n := 6) fun v => Nat.pair (v 3) (v 4) = v 2 := by
    have := ((Bdd.lt (n := 6) (.var 3) (.var 4) 4 rfl).and (.eq (.add (.mul (.var 4) (.var 4)) (.var 3)) (.var 2))).or
      ((Bdd.lt (n := 6) (.var 3) (.var 4) 4 rfl).not.and (.eq (.add (.add (.mul (.var 3) (.var 3)) (.var 3)) (.var 4)) (.var 2)))
    refine this.of_iff fun v => ?_
    simp only [Tm.val, Nat.pair]
    split_ifs with h <;> simp [h]
  have b := (((pairB.and (hG.ren (k := 6) ![0, 2, 1])).ex (4 : Fin 5)).ex (3 : Fin 4)).ex (2 : Fin 3)
  -- `Q (e, m, w)`: some x, y, t `≤ w` with x = (e, m), y the value at x, t the witness
  have mean : ∀ e m w, (∃ x ≤ w, ∃ y ≤ w, ∃ t ≤ w, Nat.pair e m = x ∧ G ![t, x, y]) →
      ∃ v ≤ w, v ∈ final (Nat.pair e m) := by
    rintro e m w ⟨x, _, y, hy, t, _, rfl, h⟩
    exact ⟨y, hy, (hg ![Nat.pair e m, y]).2 ⟨t, h⟩⟩
  have ren : ∀ (t y x : ℕ) (v : Fin 3 → ℕ), (Fin.cons t (Fin.cons y (Fin.cons x v : Fin 4 → ℕ) : Fin 5 → ℕ) : Fin 6 → ℕ) ∘
      (![0, 2, 1] : Fin 3 → Fin 6) = ![t, x, y] := fun t y x v => by
    funext i; fin_cases i <;> rfl
  have form : ∀ e m w, (∃ x ≤ w, ∃ y ≤ w, ∃ t ≤ w, Nat.pair e m = x ∧ G ![t, x, y]) ↔ _ := fun e m w => Iff.rfl
  refine ⟨fun v => ∃ x ≤ v 2, ∃ y ≤ v 2, ∃ t ≤ v 2, Nat.pair (v 0) (v 1) = x ∧ G ![t, x, y], b.of_iff fun v => ?_, ?_, ?_⟩
  · simp only [ren]; rfl
  · intro e m w h T he vT hm
    obtain ⟨v, hv, h⟩ := mean e m w h
    exact ⟨v, hv, (final_valid he vT hm v).1 h⟩
  · constructor
    · intro h T vT m hm
      obtain ⟨e, he⟩ := QiUnprovable.code_onto T
      obtain ⟨w, hw⟩ := h e m
      obtain ⟨v, _, hv⟩ := mean e m w hw
      exact ⟨v, (final_valid he vT hm v).1 hv⟩
    · intro h e m
      have : ∃ v, v ∈ final (Nat.pair e m) := by
        by_cases c : ∃ T, QiUnprovable.code e = some T ∧ Valid T ∧ 0 < m
        · obtain ⟨T, he, vT, hm⟩ := c
          obtain ⟨v, hv⟩ := h T vT m hm
          exact ⟨v, (final_valid he vT hm v).2 hv⟩
        · refine ⟨0, mem_final.2 ⟨0, ?_⟩⟩
          show start (Nat.pair e m) = _
          simp only [start, Nat.unpair_pair]
          cases he : QiUnprovable.code e with
          | none => rfl
          | some T =>
            have : ¬ (patternSyntax T = true ∧ 0 < m) := fun ⟨a, b⟩ => c ⟨T, he, valid_iff_syntax.2 a, b⟩
            simp only [begin, Bool.and_eq_true, decide_eq_true_eq, if_neg this]
      obtain ⟨v, hv⟩ := this
      obtain ⟨t, ht⟩ := (hg ![Nat.pair e m, v]).1 hv
      exact ⟨max (Nat.pair e m) (max v t), _, le_max_left _ _, v, (le_max_left _ _).trans (le_max_right _ _), t,
        (le_max_right _ _).trans (le_max_right _ _), rfl, ht⟩

/-! ### The search over pairs -/

open LogicUnity.CrossRepo.ParentMatrix LogicUnity.CrossRepo.RoadMatrixCovers LogicUnity.CrossRepo.MatrixTape

theorem no_certificate_pair {code : ℕ → Option Pat} (onto : ∀ T, Valid T → ∃ e, code e = some T) {C : ℕ → ℕ → Prop}
    (hC : ∀ e m b, C ((e + m) * (e + m) + e) b → ∀ T, code e = some T → Valid T → 0 < m → ∃ v ≤ b, Computes T m v) :
    ¬ QiUnprovable.Certified (QiUnprovable.SearchEdge C) fun z => z * z + z := by
  rintro ⟨s, gs, N, h⟩
  have gE := good_enc gs
  have gP := good_zero gE
  set T := tape (lay (height (enc s ++ [[]])) (enc s ++ [[]])) with hT
  have vT : Valid T := valid_tape (ok_matrix gP.left)
  obtain ⟨e, he⟩ := onto T vT
  obtain ⟨m, hm⟩ : ∃ m, m = N + e + 5 := ⟨_, rfl⟩
  obtain ⟨n, hn⟩ : ∃ n, n = (e + m) * (e + m) + e := ⟨_, rfl⟩
  have n0 : m ≤ n := by have := Nat.le_mul_self (e + m); omega
  obtain ⟨v, hv⟩ := Value.total gE (show 0 < n by omega)
  have none : ∀ c < v, ¬ C n c := fun c cv hc => by
    rw [hn] at hc
    obtain ⟨w, wc, hw⟩ := hC e m c hc T he vT (by omega)
    obtain ⟨g, g0, hg, gw⟩ := (value_matrix gP.left hw).of_zero
    have two : 2 ≤ 2 ^ m := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
    have a := (hg 0 (by omega)).big
    rw [g0] at a
    have grow : ∀ k, 4 * (k + 5) + 1 ≤ 2 ^ (k + 5) := by
      intro k
      induction k with
      | zero => norm_num
      | succ k ih => rw [show k + 1 + 5 = (k + 5) + 1 by omega, pow_succ]; omega
    have b : n ≤ g 1 := by
      refine le_trans ?_ a
      have c1 := Nat.mul_le_mul_left m (grow (N + e))
      rw [← hm] at c1
      refine le_trans ?_ c1
      have : (e + m) * (e + m) ≤ (2 * m) * (2 * m) := Nat.mul_le_mul (by omega) (by omega)
      have em : e ≤ m := by omega
      rw [hn]; nlinarith
    have c2 : v ≤ g 2 := hv.le_prefix gE (List.prefix_refl _) b (hg 1 (by omega))
    have c3 : g 2 ≤ g (2 ^ m) := iter_le (R := fun x v => Value (enc s) x v) (R' := fun x v => Value (enc s) x v)
      (n := 2) (fun h x y => x.le_prefix gE (List.prefix_refl _) h y) (fun h => h.lt) two le_rfl (fun i hi => hg i (by omega)) hg
    omega
  obtain ⟨lab, edge⟩ := QiUnprovable.long_path C n v none
  obtain ⟨b, y, W⟩ := h n (by omega) (QiUnprovable.label n) (v + 1) lab edge
  have := walk_le gs W hv
  omega

end LogicUnity.CrossRepo.QiForm

