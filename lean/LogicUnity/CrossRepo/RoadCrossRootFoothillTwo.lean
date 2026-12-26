import LogicUnity.CrossRepo.RoadCrossRootFoothillLimit

/-!
# Two letters are enough to carry out edits

As `FoothillEdit`, but over the letters `0 < 1` (`false < true`), with one set `F` of parts that may
be copied when the last `1` becomes `0`. The number `m` is written as the block `1^m 0`; the empty
block is the separator, and the letter `c` of an edit is the block of length `c + 1`.

A copied part may begin inside a block. So the first letter of the part `y` that an edit takes over
may be smaller than in the old word (`Ps`).

**`wf_iff`.** If no rule has an empty `y`, and under the condition `Tidy`: all runs of the copying
system over two letters end if and only if all runs of the edits `p a z → p b y` end.
-/

namespace LogicUnity.FoothillTwo
open LogicUnity.CrossRepo.RoadFootBack LogicUnity.FoothillLimit

/-- `y` is an end part of `C`, but its first letter may be smaller. -/
def Ps (y C : List ℕ) : Prop := y = [] ∨ ∃ c e r x, y = c :: r ∧ C = x ++ (c + e) :: r

theorem Ps.refl (C : List ℕ) : Ps C C := by
  cases C with
  | nil => exact .inl rfl
  | cons c r => exact .inr ⟨c, 0, r, [], rfl, rfl⟩

theorem Ps.app {y C : List ℕ} (h : Ps y C) (u : List ℕ) : Ps y (u ++ C) := by
  rcases h with h | ⟨c, e, r, x, h1, h2⟩
  · exact .inl h
  · exact .inr ⟨c, e, r, u ++ x, h1, by rw [h2]; simp⟩

theorem Ps.comp {y y' C : List ℕ} (h : Ps y C) (h' : Ps y' C) : Ps y y' ∨ Ps y' y := by
  rcases h with rfl | ⟨c, e, r, x, rfl, h2⟩
  · exact .inl (.inl rfl)
  rcases h' with rfl | ⟨c', e', r', x', rfl, h2'⟩
  · exact .inr (.inl rfl)
  rw [h2] at h2'
  rcases List.append_eq_append_iff.1 h2' with ⟨d, h3, h4⟩ | ⟨d, h3, h4⟩
  · cases d with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h4
      obtain ⟨h5, rfl⟩ := h4
      rcases le_total c c' with h6 | h6
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h6
        exact .inl (.inr ⟨c, k, r, [], rfl, rfl⟩)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h6
        exact .inr (.inr ⟨c', k, r, [], rfl, rfl⟩)
    | cons f d =>
      simp only [List.cons_append, List.cons.injEq] at h4
      exact .inr (.inr ⟨c', e', r', c :: d, rfl, by rw [h4.2]; rfl⟩)
  · cases d with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h4
      obtain ⟨h5, rfl⟩ := h4
      rcases le_total c c' with h6 | h6
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h6
        exact .inl (.inr ⟨c, k, r', [], rfl, rfl⟩)
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h6
        exact .inr (.inr ⟨c', k, r', [], rfl, rfl⟩)
    | cons f d =>
      simp only [List.cons_append, List.cons.injEq] at h4
      exact .inl (.inr ⟨c, e, r, c' :: d, rfl, by rw [h4.2]; rfl⟩)

/-- The edits: `Al p b y` says when `C = p a z` may become `p b y`. -/
def Ed (Al : List ℕ → ℕ → List ℕ → Prop) (C' C : List ℕ) : Prop :=
  ∃ p a z b y, C = p ++ a :: z ∧ b < a ∧ Ps y C ∧ Al p b y ∧ C' = p ++ b :: y

/-- Numbers as blocks. -/
def bl (w : List ℕ) : List Bool := w.flatMap fun m => List.replicate m true ++ [false]

/-- The letters of an edit are the blocks that are not empty. -/
def up (C : List ℕ) : List ℕ := C.map (· + 1)

/-- What may be copied: `y`, the separator, `p`, and `1^(b+1)`. -/
def F (Al : List ℕ → ℕ → List ℕ → Prop) (_ : Bool) (t : List Bool) : Prop :=
  ∃ p b y, Al p b y ∧ t = bl (up y ++ 0 :: up p) ++ List.replicate (b + 1) true

def Tidy (Al : List ℕ → ℕ → List ℕ → Prop) : Prop :=
  ∀ p b y y1 a z b' y', Al p b y → y = y1 ++ a :: z → b' < a → Al (p ++ b :: y1) b' y' →
    Ps y y' → y' = y

variable {Al : List ℕ → ℕ → List ℕ → Prop}

local notation "St" => Cp (F Al)
local notation "SN" => Acc (Cp (F Al))

theorem bl_append (v w : List ℕ) : bl (v ++ w) = bl v ++ bl w := by simp [bl]
theorem bl_one (m : ℕ) : bl [m] = List.replicate m true ++ [false] := by simp [bl]
theorem bl_cons (m : ℕ) (v : List ℕ) : bl (m :: v) = List.replicate m true ++ false :: bl v := by
  simp [bl]

theorem bl_cut (w z : List ℕ) (e c : ℕ) :
    bl w ++ List.replicate e true ++ bl (c :: z) = bl (w ++ (c + e) :: z) := by
  rw [bl_append, bl_cons, bl_cons, List.append_assoc, ← List.append_assoc (List.replicate e _),
    List.replicate_append_replicate, Nat.add_comm e c]

theorem ends_ne (u v : List Bool) : u ++ [false] ≠ v ++ [true] := by
  intro h
  simpa using (List.append_inj' h rfl).2
theorem up_append (v w : List ℕ) : up (v ++ w) = up v ++ up w := by simp [up]

/-- Every word is a row of blocks and a rest `1^m`. -/
theorem exists_bl (x : List Bool) : ∃ w m, x = bl w ++ List.replicate m true := by
  induction x using List.reverseRecOn with
  | nil => exact ⟨[], 0, rfl⟩
  | append_singleton x c ih =>
    obtain ⟨w, m, rfl⟩ := ih
    cases c with
    | true => exact ⟨w, m + 1, by simp [List.replicate_succ']⟩
    | false => exact ⟨w ++ [m], 0, by simp [bl_append, bl_one]⟩

theorem tail_eq {x x' : List Bool} {m m' : ℕ} (hx : x = [] ∨ ∃ u, x = u ++ [false])
    (hx' : x' = [] ∨ ∃ u, x' = u ++ [false])
    (h : x ++ List.replicate m true = x' ++ List.replicate m' true) : x = x' ∧ m = m' := by
  induction m generalizing m' with
  | zero =>
    cases m' with
    | zero => exact ⟨by simpa using h, rfl⟩
    | succ m' =>
      rw [List.replicate_succ', ← List.append_assoc] at h
      rcases hx with rfl | ⟨u, rfl⟩
      · simp at h
      · exact absurd (by simpa using h) (ends_ne u (x' ++ List.replicate m' true))
  | succ m ih =>
    cases m' with
    | zero =>
      rw [List.replicate_succ', ← List.append_assoc] at h
      rcases hx' with rfl | ⟨u, rfl⟩
      · simp at h
      · exact absurd (by simpa using h.symm) (ends_ne u (x ++ List.replicate m true))
    | succ m' =>
      rw [List.replicate_succ', List.replicate_succ', ← List.append_assoc, ← List.append_assoc] at h
      obtain ⟨h1, h2⟩ := ih (List.append_inj' h rfl).1
      exact ⟨h1, by rw [h2]⟩

theorem bl_end (w : List ℕ) : bl w = [] ∨ ∃ u, bl w = u ++ [false] := by
  rcases w.eq_nil_or_concat with rfl | ⟨w, m, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨bl w ++ List.replicate m true, by simp [bl_append, bl_one]⟩

/-- A row of blocks at the end of a row of blocks: only the first one may be cut. -/
theorem bl_suffix (r : List ℕ) : ∀ (c : ℕ) (w : List ℕ) (h : List Bool), h ++ bl (c :: r) = bl w →
    ∃ w1 e, w = w1 ++ (c + e) :: r ∧ h = bl w1 ++ List.replicate e true := by
  have one : ∀ (c : ℕ) (w : List ℕ) (h : List Bool), h ++ bl [c] = bl w →
      ∃ w1 e, w = w1 ++ [c + e] ∧ h = bl w1 ++ List.replicate e true := by
    intro c w h e
    rcases w.eq_nil_or_concat with rfl | ⟨w, m, rfl⟩
    · simp [bl] at e
    · obtain ⟨w', m', rfl⟩ := exists_bl h
      simp only [List.concat_eq_append, bl_append, bl_one, ← List.append_assoc] at e
      have e1 := (List.append_inj' e rfl).1
      rw [List.append_assoc, List.replicate_append_replicate] at e1
      obtain ⟨h1, h2⟩ := tail_eq (bl_end _) (bl_end _) e1
      exact ⟨w, m', by simp [← h2, Nat.add_comm], by rw [h1]⟩
  induction r using List.reverseRecOn with
  | nil => exact one
  | append_singleton r d ih =>
    intro c w h e
    have e' : (h ++ bl (c :: r)) ++ bl [d] = bl w := by rw [← e]; simp [bl]
    obtain ⟨w1, k, rfl, h2⟩ := one d w _ e'
    have hk : h ++ bl (c :: r) = bl w1 ∧ k = 0 := by
      refine tail_eq ?_ (bl_end _) (m := 0) (by simpa using h2) |>.imp id Eq.symm
      rcases bl_end (c :: r) with h3 | ⟨u, h3⟩
      · simp [bl] at h3
      · exact .inr ⟨h ++ u, by rw [h3]; simp⟩
    obtain ⟨w2, e2, rfl, h5⟩ := ih c w1 h hk.1
    exact ⟨w2, e2, by simp [hk.2], h5⟩

theorem zero_up {g g' : List ℕ} {q q' : List ℕ} (h : g ++ 0 :: up q = g' ++ 0 :: up q') :
    g = g' ∧ q = q' := by
  induction q using List.reverseRecOn generalizing q' with
  | nil =>
    rcases q'.eq_nil_or_concat with rfl | ⟨q', c, rfl⟩
    · exact ⟨(List.append_inj' h rfl).1, rfl⟩
    · have h' : g ++ [0] = (g' ++ 0 :: up q') ++ [c + 1] := by simpa [up] using h
      have := (List.append_inj' h' rfl).2
      simp at this
  | append_singleton q c ih =>
    rcases q'.eq_nil_or_concat with rfl | ⟨q', c', rfl⟩
    · have h' : (g ++ 0 :: up q) ++ [c + 1] = g' ++ [0] := by simpa [up] using h
      have := (List.append_inj' h' rfl).2
      simp at this
    · have h' : (g ++ 0 :: up q) ++ [c + 1] = (g' ++ 0 :: up q') ++ [c' + 1] := by
        simpa [up] using h
      obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
      obtain ⟨h3, rfl⟩ := ih h1
      exact ⟨h3, by simpa using h2⟩

/-- `C` is the last block row of `g`. -/
def LB (g C : List ℕ) : Prop := g = up C ∨ ∃ g0, g = g0 ++ 0 :: up C

theorem LB.next (g C : List ℕ) : LB (g ++ 0 :: up C) C := .inr ⟨g, rfl⟩

theorem LB.ps {C : List ℕ} : ∀ {g h r : List ℕ} {c e : ℕ}, LB g C → g = h ++ (c + 1 + e) :: up r →
    Ps (c :: r) C := by
  induction C using List.reverseRecOn with
  | nil =>
    intro g h r c e hg e1
    rcases r.eq_nil_or_concat with rfl | ⟨r, d, rfl⟩ <;> rcases hg with hg | ⟨g0, hg⟩ <;>
      rw [hg] at e1
    · simp [up] at e1
    · have := (List.append_inj' (show g0 ++ [0] = h ++ [c + 1 + e] from e1) rfl).2
      simp at this; omega
    · simp [up] at e1
    · have := (List.append_inj' (show g0 ++ [0] = (h ++ (c + 1 + e) :: up r) ++ [d + 1] by
        simpa [up] using e1) rfl).2
      simp at this
  | append_singleton C d ih =>
    intro g h r c e hg e1
    obtain ⟨g1, h1, h2⟩ : ∃ g1, LB g1 C ∧ g = g1 ++ [d + 1] := by
      rcases hg with hg | ⟨g0, hg⟩
      · exact ⟨up C, .inl rfl, by rw [hg]; simp [up]⟩
      · exact ⟨g0 ++ 0 :: up C, .inr ⟨g0, rfl⟩, by rw [hg]; simp [up]⟩
    rw [h2] at e1
    rcases r.eq_nil_or_concat with rfl | ⟨r, d', rfl⟩
    · have := (List.append_inj' (show g1 ++ [d + 1] = h ++ [c + 1 + e] from e1) rfl).2
      have : d = c + e := by simp at this; omega
      exact .inr ⟨c, e, [], C, rfl, by rw [this]⟩
    · obtain ⟨h3, h4⟩ := List.append_inj' (show g1 ++ [d + 1] = (h ++ (c + 1 + e) :: up r) ++ [d' + 1]
        by simpa [up] using e1) rfl
      have h5 : d = d' := by simpa using h4
      rcases ih h1 h3 with h6 | ⟨c1, e1, r1, x, h6, h7⟩
      · simp at h6
      · simp only [List.cons.injEq] at h6
        obtain ⟨rfl, rfl⟩ := h6
        exact .inr ⟨c, e1, r ++ [d'], x, by simp, by rw [h7, h5]; simp⟩

/-- `w` with `n` finished copies of `D` below it, then the beginning `q`. -/
def cps (g : List ℕ) (n : ℕ) (D q : List ℕ) : List ℕ :=
  g ++ (List.replicate n (0 :: up D)).flatten ++ 0 :: up q

theorem cp_bl (v : List ℕ) (m n : ℕ) :
    cp (bl v ++ List.replicate m true ++ [false]) n = bl (List.replicate n (v ++ [m])).flatten := by
  induction n with
  | zero => simp [cp, bl]
  | succ n ih => rw [cp_succ', ih, List.replicate_succ]; simp [bl]

theorem shift (Y Q : List ℕ) (n : ℕ) : (List.replicate (n + 1) (Y ++ 0 :: Q)).flatten =
    Y ++ (List.replicate n (0 :: (Q ++ Y))).flatten ++ 0 :: Q := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ, List.flatten_cons, ih]; simp [List.replicate_succ]

/-- The steps from `g 0 q 1^(m+1)`. -/
theorem step_cases (hne : ∀ p b, ¬ Al p b []) {g C q : List ℕ} {m : ℕ} (hg : LB g C)
    {x : List Bool} (h : St x (bl (g ++ 0 :: up q) ++ List.replicate (m + 1) true)) :
    x = bl (g ++ 0 :: up q) ++ List.replicate m true ∨ ∃ b y n, m = b + 1 ∧ Ps y C ∧ Al q b y ∧
      x = bl (cps g n (q ++ b :: y) (q ++ [b])) := by
  rw [List.replicate_succ', ← List.append_assoc] at h
  generalize hW : (bl (g ++ 0 :: up q) ++ List.replicate m true) ++ [true] = W at h
  cases h with
  | del _ c => exact .inl (List.append_inj' hW rfl).1.symm
  | cp h t c b' n hb hF =>
    obtain ⟨p, b, y, hAl, rfl⟩ := hF
    obtain ⟨h1, h2⟩ := List.append_inj' hW rfl
    have hc : true = c := by simpa using h2
    subst hc
    have hb' : b' = false := by cases b' <;> simp_all
    subst hb'
    cases y with
    | nil => exact absurd hAl (hne _ _)
    | cons c r =>
      have e1 : (h ++ bl ((c + 1) :: (up r ++ 0 :: up p))) ++ List.replicate (b + 1) true =
          bl (g ++ 0 :: up q) ++ List.replicate m true := by rw [h1]; simp [up]
      have hend : h ++ bl ((c + 1) :: (up r ++ 0 :: up p)) = [] ∨
          ∃ u, h ++ bl ((c + 1) :: (up r ++ 0 :: up p)) = u ++ [false] := by
        rcases bl_end ((c + 1) :: (up r ++ 0 :: up p)) with h3 | ⟨u, h3⟩
        · simp [bl] at h3
        · exact .inr ⟨h ++ u, by rw [h3]; simp⟩
      obtain ⟨h3, h4⟩ := tail_eq hend (bl_end _) e1
      obtain ⟨w1, e, h5, h6⟩ := bl_suffix _ _ _ _ h3
      have h5' : g ++ 0 :: up q = (w1 ++ (c + 1 + e) :: up r) ++ 0 :: up p := by rw [h5]; simp
      obtain ⟨h7, rfl⟩ := zero_up h5'
      refine .inr ⟨b, c :: r, n, h4.symm, hg.ps h7, hAl, ?_⟩
      have e2 := cp_bl (up (c :: r) ++ 0 :: up q) (b + 1) (n + 1)
      have e3 : up (c :: r) ++ 0 :: up q ++ [b + 1] = up (c :: r) ++ 0 :: up (q ++ [b]) := by
        simp [up]
      rw [e2, e3, shift, h6, h7]
      have e5 : up (c :: r) ++ (List.replicate n (0 :: (up (q ++ [b]) ++ up (c :: r)))).flatten ++
          0 :: up (q ++ [b]) = (c + 1) :: (up r ++ (List.replicate n
            (0 :: (up (q ++ [b]) ++ up (c :: r)))).flatten ++ 0 :: up (q ++ [b])) := by simp [up]
      rw [e5, bl_cut, cps, ← up_append]
      simp

theorem acc_zero {x : List Bool} (h : SN x) : SN (x ++ [false]) := by
  refine ⟨_, fun w hw => ?_⟩
  generalize hW : x ++ [false] = W at hw
  cases hw with
  | del _ c => rw [← (List.append_inj' hW rfl).1]; exact h
  | cp h t c b n hb _ =>
    have hc : false = c := by simpa using (List.append_inj' hW rfl).2
    subst hc; exact absurd hb (by cases b <;> simp)

theorem acc_bl {w : List ℕ} {m : ℕ} (h : SN (bl w ++ List.replicate m true)) : SN (bl (w ++ [m])) := by
  have := acc_zero h
  simpa [bl_append, bl_one] using this

variable (Al) in
/-- One more copy of the last block row `C`, begun but not finished, does no harm. -/
def P (C : List ℕ) : Prop :=
  ∀ g, LB g C → SN (bl g) → ∀ q, q <+: C → SN (bl (g ++ 0 :: up q))

theorem many {D : List ℕ} (hP : P Al D) {g : List ℕ} (h : SN (bl (g ++ 0 :: up D)))
    {q : List ℕ} (hq : q <+: D) (h0 : SN (bl (g ++ 0 :: up q))) (n : ℕ) :
    SN (bl (cps g n D q)) := by
  have e : ∀ n, g ++ (List.replicate (n + 1) (0 :: up D)).flatten =
      (g ++ (List.replicate n (0 :: up D)).flatten) ++ 0 :: up D := by
    intro n; rw [List.replicate_succ']; simp
  have h1 : ∀ n, SN (bl (g ++ (List.replicate (n + 1) (0 :: up D)).flatten)) := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [e]
      exact hP _ (by rw [e]; exact LB.next _ _) ih D (List.prefix_refl _)
  cases n with
  | zero => simpa [cps] using h0
  | succ n => exact hP _ (by rw [e]; exact LB.next _ _) (h1 n) q hq

theorem key (hne : ∀ p b, ¬ Al p b []) (hE : WellFounded (Ed Al)) (hT : Tidy Al) {g C : List ℕ}
    (hg : LB g C) (D : List ℕ) : ∀ u y, D = u ++ y → Ps y C →
    (∀ D', Relation.TransGen (Ed Al) D' D → P Al D') →
    (∀ y1 a z b y', y = y1 ++ a :: z → b < a → Ps y' C → Al (u ++ y1) b y' → Ps y' D) →
    SN (bl (g ++ 0 :: up u)) → ∀ y1, y1 <+: y → SN (bl (g ++ 0 :: up (u ++ y1))) := by
  induction D using hE.induction with
  | _ D ih =>
    intro u y hD hy hP hs hu y1
    induction y1 using List.reverseRecOn with
    | nil => intro _; simpa using hu
    | append_singleton y1 a ihy =>
      rintro ⟨z, hz⟩
      have hz' : y = y1 ++ a :: z := by rw [← hz]; simp
      have h1 := ihy ⟨a :: z, hz'.symm⟩
      have hc : ∀ m, m ≤ a + 1 → SN (bl (g ++ 0 :: up (u ++ y1)) ++ List.replicate m true) := by
        intro m
        induction m with
        | zero => intro _; simpa using h1
        | succ m ihm =>
          intro hma
          refine ⟨_, fun w hw => ?_⟩
          rcases step_cases hne hg hw with rfl | ⟨b, y', n, rfl, hy', hAl, rfl⟩
          · exact ihm (by omega)
          · have hba : b < a := by omega
            have hED : Ed Al (u ++ y1 ++ b :: y') D :=
              ⟨u ++ y1, a, z, b, y', by rw [hD, hz']; simp, hba, hs y1 a z b y' hz' hba hy' hAl,
                hAl, rfl⟩
            have h2 : SN (bl (g ++ 0 :: up (u ++ y1 ++ [b]))) := by
              have := acc_bl (ihm (by omega))
              simpa [up] using this
            have h3 := ih _ hED (u ++ y1 ++ [b]) y' (by simp) hy'
              (fun D' hD' => hP D' (hD'.tail hED)) (fun y2 a' z' b' y'' e hb' hy'' hAl' => by
                have := hT _ _ _ _ _ _ _ _ hAl e hb' (by simpa using hAl')
                have h4 : Ps y'' y' := (hy''.comp hy').elim id fun h => this h ▸ Ps.refl _
                have := h4.app (u ++ y1 ++ [b])
                simpa using this) h2 y' (List.prefix_refl _)
            have h3' : SN (bl (g ++ 0 :: up (u ++ y1 ++ b :: y'))) := by simpa using h3
            exact many (hP _ (.single hED)) h3' ⟨y', by simp⟩ h2 n
      have := acc_bl (hc (a + 1) le_rfl)
      simpa [up] using this

theorem all_P (hne : ∀ p b, ¬ Al p b []) (hE : WellFounded (Ed Al)) (hT : Tidy Al) (C : List ℕ) :
    P Al C := by
  induction C using hE.transGen.induction with
  | _ C ih =>
    intro g hg hs q hq
    have h0 : SN (bl (g ++ 0 :: up ([] : List ℕ))) := by
      have := acc_zero hs
      simpa [up, bl_append, bl] using this
    simpa using key hne hE hT hg C [] C rfl (Ps.refl _) ih
      (fun _ _ _ _ _ _ _ h _ => h) h0 q hq

theorem wf_of_edit (hne : ∀ p b, ¬ Al p b []) (hE : WellFounded (Ed Al)) (hT : Tidy Al) :
    WellFounded St := by
  have hP := all_P hne hE hT
  have up_ne : ∀ (h : List Bool) (y p : List ℕ) (q : List ℕ), y ≠ [] →
      h ++ bl (up y ++ 0 :: up p) ≠ bl (up q) := by
    intro h y p q hy e
    obtain ⟨c, r, rfl⟩ := List.exists_cons_of_ne_nil hy
    obtain ⟨w1, k, h1, -⟩ := bl_suffix (up r ++ 0 :: up p) (c + 1) _ h (by simpa [up] using e)
    have : (0 : ℕ) ∈ up q := by
      have h2 : up q = _ := h1
      rw [h2]; simp
    simp [up] at this
  -- a word without separator, with a rest
  have h0 : ∀ q : List ℕ, SN (bl (up q)) ∧ ∀ m, SN (bl (up q) ++ List.replicate m true) := by
    intro q
    have hm : SN (bl (up q)) → ∀ m, SN (bl (up q) ++ List.replicate m true) := by
      intro hq m
      induction m with
      | zero => simpa using hq
      | succ m ih =>
        refine ⟨_, fun w hw => ?_⟩
        rw [List.replicate_succ', ← List.append_assoc] at hw
        generalize hW : (bl (up q) ++ List.replicate m true) ++ [true] = W at hw
        cases hw with
        | del _ c => rw [← (List.append_inj' hW rfl).1]; exact ih
        | cp h t c b' n hb hF =>
          obtain ⟨p, b, y, hAl, rfl⟩ := hF
          have hy : y ≠ [] := fun h => hne _ _ (h ▸ hAl)
          have e := (List.append_inj' hW rfl).1
          rw [← List.append_assoc] at e
          have hend : h ++ bl (up y ++ 0 :: up p) = [] ∨
              ∃ u, h ++ bl (up y ++ 0 :: up p) = u ++ [false] := by
            rcases bl_end (up y ++ 0 :: up p) with h3 | ⟨u, h3⟩
            · simp [bl] at h3
            · exact .inr ⟨h ++ u, by rw [h3]; simp⟩
          exact absurd (tail_eq hend (bl_end _) e.symm).1 (up_ne _ _ _ _ hy)
    suffices SN (bl (up q)) from ⟨this, hm this⟩
    clear hm
    induction q using List.reverseRecOn with
    | nil => exact ⟨_, fun w hw => absurd hw.ne (by simp [up, bl])⟩
    | append_singleton q a ih =>
      have h1 : ∀ m, SN (bl (up q) ++ List.replicate m true) := by
        intro m
        induction m with
        | zero => simpa using ih
        | succ m ihm =>
          refine ⟨_, fun w hw => ?_⟩
          rw [List.replicate_succ', ← List.append_assoc] at hw
          generalize hW : (bl (up q) ++ List.replicate m true) ++ [true] = W at hw
          cases hw with
          | del _ c => rw [← (List.append_inj' hW rfl).1]; exact ihm
          | cp h t c b' n hb hF =>
            obtain ⟨p, b, y, hAl, rfl⟩ := hF
            have hy : y ≠ [] := fun h => hne _ _ (h ▸ hAl)
            have e := (List.append_inj' hW rfl).1
            rw [← List.append_assoc] at e
            have hend : h ++ bl (up y ++ 0 :: up p) = [] ∨
                ∃ u, h ++ bl (up y ++ 0 :: up p) = u ++ [false] := by
              rcases bl_end (up y ++ 0 :: up p) with h3 | ⟨u, h3⟩
              · simp [bl] at h3
              · exact .inr ⟨h ++ u, by rw [h3]; simp⟩
            exact absurd (tail_eq hend (bl_end _) e.symm).1 (up_ne _ _ _ _ hy)
      have := acc_bl (h1 (a + 1))
      simpa [up] using this
  -- one more row, of any kind, with a rest
  have h1 : ∀ (g C : List ℕ), LB g C → SN (bl g) → ∀ q : List ℕ, SN (bl (g ++ 0 :: up q)) ∧
      ∀ m, SN (bl (g ++ 0 :: up q) ++ List.replicate m true) := by
    intro g C hg hs
    have hm : ∀ q, SN (bl (g ++ 0 :: up q)) →
        ∀ m, SN (bl (g ++ 0 :: up q) ++ List.replicate m true) := by
      intro q hq m
      induction m with
      | zero => simpa using hq
      | succ m ihm =>
        refine ⟨_, fun w hw => ?_⟩
        rcases step_cases hne hg hw with rfl | ⟨b, y', n, rfl, hy', hAl, rfl⟩
        · exact ihm
        · have h2 : SN (bl (g ++ 0 :: up (q ++ [b]))) := by
            have := acc_bl ihm
            simpa [up] using this
          have h3 := key hne hE hT hg (q ++ b :: y') (q ++ [b]) y' (by simp) hy' (fun D' _ => hP D')
            (fun y2 a' z' b' y'' e hb' hy'' hAl' => by
              have := hT _ _ _ _ _ _ _ _ hAl e hb' (by simpa using hAl')
              have h4 : Ps y'' y' := (hy''.comp hy').elim id fun h => this h ▸ Ps.refl _
              have := h4.app (q ++ [b])
              simpa using this) h2 y' (List.prefix_refl _)
          have h3' : SN (bl (g ++ 0 :: up (q ++ b :: y'))) := by simpa using h3
          exact many (hP _) h3' ⟨y', by simp⟩ h2 n
    intro q
    suffices SN (bl (g ++ 0 :: up q)) from ⟨this, hm q this⟩
    induction q using List.reverseRecOn with
    | nil => exact hP C g hg hs [] List.nil_prefix
    | append_singleton q a ih =>
      have := acc_bl (hm q ih (a + 1))
      simpa [up] using this
  -- every row of numbers
  have split : ∀ w : List ℕ, (∃ q, w = up q) ∨ ∃ g q, w = g ++ 0 :: up q := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact .inl ⟨[], rfl⟩
    | append_singleton w a ih =>
      cases a with
      | zero => exact .inr ⟨w, [], rfl⟩
      | succ a =>
        rcases ih with ⟨q, rfl⟩ | ⟨g, q, rfl⟩
        · exact .inl ⟨q ++ [a], by simp [up]⟩
        · exact .inr ⟨g, q ++ [a], by simp [up]⟩
  have h2 : ∀ k, ∀ w : List ℕ, w.length = k → (SN (bl w) ∧ ∃ C, LB w C) ∧
      ∀ m, SN (bl w ++ List.replicate m true) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro w hw
      rcases split w with ⟨q, rfl⟩ | ⟨g, q, rfl⟩
      · exact ⟨⟨(h0 q).1, q, .inl rfl⟩, (h0 q).2⟩
      · obtain ⟨⟨h3, C, h4⟩, -⟩ := ih g.length (by rw [← hw]; simp) g rfl
        exact ⟨⟨(h1 g C h4 h3 q).1, q, LB.next _ _⟩, (h1 g C h4 h3 q).2⟩
  refine ⟨fun x => ?_⟩
  obtain ⟨w, m, rfl⟩ := exists_bl x
  exact (h2 _ w rfl).2 m

theorem edit_of_wf (hne : ∀ p b, ¬ Al p b []) (h : WellFounded St) : WellFounded (Ed Al) := by
  have dels : ∀ u v : List Bool, Relation.ReflTransGen St u (u ++ v) := by
    intro u v
    induction v using List.reverseRecOn with
    | nil => simpa using Relation.ReflTransGen.refl
    | append_singleton v _ ih => rw [← List.append_assoc]; exact .tail ih (.del _ _)
  have key : ∀ x : List Bool, ∀ g C, x = bl (g ++ up C ++ 0 :: up C) → Acc (Ed Al) C := by
    intro x
    induction x using h.transGen.induction with
    | _ x ih =>
      rintro g C rfl
      refine ⟨_, ?_⟩
      rintro _ ⟨p, a, z, b, y, hC, hb, hy, hAl, rfl⟩
      rcases hy with rfl | ⟨c, e, r, x, rfl, hx⟩
      · exact absurd hAl (hne _ _)
      refine ih _ ?_ (g ++ up C ++ [0]) (p ++ b :: c :: r) rfl
      have h1 := Cp.cp (F := F Al) (bl (g ++ up x) ++ List.replicate e true)
        (bl (up (c :: r) ++ 0 :: up p) ++ List.replicate (b + 1) true) true false 2
        (by simp) ⟨p, b, c :: r, hAl, rfl⟩
      have e4 : ∀ z, bl (g ++ up x) ++ List.replicate e true ++ bl ((c + 1) :: z) =
          bl (g ++ up x ++ (c + e + 1) :: z) := by
        intro z
        rw [bl_cut, Nat.add_right_comm]
      obtain ⟨k, rfl⟩ : ∃ k, a = b + 1 + k := ⟨a - (b + 1), by omega⟩
      have e1 : bl (g ++ up C ++ 0 :: up C) = ((bl (g ++ up x) ++ List.replicate e true) ++
          (bl (up (c :: r) ++ 0 :: up p) ++ List.replicate (b + 1) true) ++ [true]) ++
          (List.replicate k true ++ false :: bl (up z)) := by
        have e5 : g ++ up C ++ 0 :: up C =
            g ++ up x ++ (c + e + 1) :: (up r ++ 0 :: up p ++ [b + 1 + k + 1] ++ up z) := by
          rw [show g ++ up C ++ 0 :: up C = g ++ up (x ++ (c + e) :: r) ++
            0 :: up (p ++ (b + 1 + k) :: z) by rw [← hx, ← hC]]
          simp [up]
        have e6 : List.replicate (b + 1 + k + 1) true =
            List.replicate (b + 1) true ++ [true] ++ List.replicate k true := by
          rw [← List.replicate_succ', List.replicate_append_replicate]; congr 1; omega
        rw [e5, ← e4]
        rw [show up (c :: r) ++ 0 :: up p = (c + 1) :: (up r ++ 0 :: up p) by simp [up]]
        rw [show (c + 1) :: (up r ++ 0 :: up p ++ [b + 1 + k + 1] ++ up z) =
          ((c + 1) :: (up r ++ 0 :: up p)) ++ [b + 1 + k + 1] ++ up z by simp]
        rw [bl_append (_ ++ _), bl_append (_ :: _), bl_one, e6]
        simp only [List.append_assoc, List.cons_append, List.nil_append]
      have e2 : (bl (g ++ up x) ++ List.replicate e true) ++
          cp (bl (up (c :: r) ++ 0 :: up p) ++ List.replicate (b + 1) true ++ [false]) (2 + 1) =
          bl (g ++ up C ++ [0] ++ up (p ++ b :: c :: r) ++ 0 :: up (p ++ b :: c :: r)) ++
            bl (0 :: up (p ++ [b])) := by
        rw [cp_bl, show up (c :: r) ++ 0 :: up p ++ [b + 1] = up (c :: r) ++ 0 :: up (p ++ [b]) by
          simp [up], shift]
        rw [show up (c :: r) ++ (List.replicate 2 (0 :: (up (p ++ [b]) ++ up (c :: r)))).flatten ++
          0 :: up (p ++ [b]) = (c + 1) :: (up r ++ (List.replicate 2
            (0 :: (up (p ++ [b]) ++ up (c :: r)))).flatten ++ 0 :: up (p ++ [b])) by simp [up]]
        rw [e4, ← bl_append, hx]
        simp [up, List.replicate_succ]
      rw [e2] at h1
      rw [e1]
      exact (Relation.TransGen.tail' (dels _ _) h1).trans_left (dels _ _)
  exact ⟨fun C => key _ [] C rfl⟩

/-- **Over two letters: all runs of the copying system end iff all runs of the edits end.** -/
theorem wf_iff (hne : ∀ p b, ¬ Al p b []) (hT : Tidy Al) :
    WellFounded (Cp (F Al)) ↔ WellFounded (Ed Al) :=
  ⟨edit_of_wf hne, fun h => wf_of_edit hne h hT⟩

end LogicUnity.FoothillTwo

#print axioms LogicUnity.FoothillTwo.wf_iff
