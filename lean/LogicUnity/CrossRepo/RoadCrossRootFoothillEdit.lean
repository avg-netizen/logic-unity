import LogicUnity.CrossRepo.RoadCrossRootFoothillLimit

/-!
# Copying at the end can carry out any edit of a block

Words that change at the end only, as in `FoothillLimit`: the last letter falls away, or a smaller
letter `b` takes its place and an end part `t` in `F b` is copied with it. Take a separator `⊥`
below all letters, and let `t` be `y ⊥ p` with no other separator. If the word ends with
`C ⊥ p a`, where `y` is an end part of the block `C`, then a step leads to `C ⊥ p b y ⊥ p b y ⊥ …`.
If `p a` is a beginning of `C`, then the block `C = p a z` has been changed into `p b y`: a
beginning is kept, a letter falls, and any end part of `C` follows.

**`wf_iff_edit`.** Under one mild condition (`Tidy`), all runs of the copying system end if and only
if all runs of the edits `C → p b y` end. The condition on `y` and `p` may be anything that a rule
on `t = y ⊥ p` can say; for a finite automaton it is a condition on both parts by finite automata.
The note of region N uses this to show that termination is undecidable for such rules.
-/

namespace LogicUnity.FoothillEdit
open LogicUnity.CrossRepo.RoadFootBack LogicUnity.FoothillLimit

variable {A : Type*} [PartialOrder A]

/-- The edits: `Al p b y` says when `C = p a z` may become `p b y`. -/
def Ed (Al : List A → A → List A → Prop) (C' C : List A) : Prop :=
  ∃ p a z b y, C = p ++ a :: z ∧ b < a ∧ y <:+ C ∧ Al p b y ∧ C' = p ++ b :: y

/-- A block, written with the letters above the separator. -/
def up (C : List A) : List (WithBot A) := C.map (↑)

/-- What may be copied: `y ⊥ p`. -/
def F (Al : List A → A → List A → Prop) (b : WithBot A) (t : List (WithBot A)) : Prop :=
  ∃ p b' y, b = (b' : A) ∧ Al p b' y ∧ t = up y ++ ⊥ :: up p

/-- An edit that follows inside the part `y` just written does not use an end part that
properly contains `y`. -/
def Tidy (Al : List A → A → List A → Prop) : Prop :=
  ∀ p b y y1 a z b' y', Al p b y → y = y1 ++ a :: z → b' < a → Al (p ++ b :: y1) b' y' →
    y <:+ y' → y' = y

variable {Al : List A → A → List A → Prop}

local notation "St" => Cp (F Al)
local notation "SN" => Acc (Cp (F Al))

omit [PartialOrder A] in
theorem up_append (C D : List A) : up (C ++ D) = up C ++ up D := List.map_append

omit [PartialOrder A] in
theorem bot_up (C : List A) : (⊥ : WithBot A) ∉ up C := by simp [up]

omit [PartialOrder A] in
theorem up_inj {C D : List A} (h : up C = up D) : C = D :=
  List.map_injective_iff.2 WithBot.coe_injective h

omit [PartialOrder A] in
/-- The last separator of a word can be found in one way only. -/
theorem last_bot {g g' : List (WithBot A)} {q q' : List A} (h : g ++ ⊥ :: up q = g' ++ ⊥ :: up q') :
    g = g' ∧ q = q' := by
  induction q using List.reverseRecOn generalizing q' with
  | nil =>
    rcases q'.eq_nil_or_concat with rfl | ⟨q', c, rfl⟩
    · exact ⟨(List.append_inj' h rfl).1, rfl⟩
    · have h' : g ++ [⊥] = (g' ++ ⊥ :: up q') ++ [(c : WithBot A)] := by simpa [up] using h
      have := (List.append_inj' h' rfl).2
      simp at this
  | append_singleton q c ih =>
    rcases q'.eq_nil_or_concat with rfl | ⟨q', c', rfl⟩
    · have h' : (g ++ ⊥ :: up q) ++ [(c : WithBot A)] = g' ++ [⊥] := by simpa [up] using h
      have := (List.append_inj' h' rfl).2
      simp at this
    · have h' : (g ++ ⊥ :: up q) ++ [(c : WithBot A)] = (g' ++ ⊥ :: up q') ++ [(c' : WithBot A)] := by
        simpa [up] using h
      obtain ⟨h1, h2⟩ := List.append_inj' h' rfl
      obtain ⟨h3, rfl⟩ := ih h1
      exact ⟨h3, by simpa using h2⟩

omit [PartialOrder A] in
theorem exists_up (w : List (WithBot A)) (h : ⊥ ∉ w) : ∃ q : List A, w = up q := by
  induction w with
  | nil => exact ⟨[], rfl⟩
  | cons c w ih =>
    obtain ⟨q, rfl⟩ := ih fun h' => h (List.mem_cons_of_mem _ h')
    obtain ⟨d, rfl⟩ := WithBot.ne_bot_iff_exists.1 fun h' : c = ⊥ => h (by simp [h'])
    exact ⟨d :: q, rfl⟩

/-- `C` is the last block of `g`. -/
def LB (g : List (WithBot A)) (C : List A) : Prop := g = up C ∨ ∃ g0, g = g0 ++ ⊥ :: up C

omit [PartialOrder A] in
theorem LB.next (g : List (WithBot A)) (C : List A) : LB (g ++ ⊥ :: up C) C := .inr ⟨g, rfl⟩

omit [PartialOrder A] in
/-- An end part without separator that is followed by the end lies in the last block. -/
theorem LB.suffix {g h : List (WithBot A)} {C y : List A} (hg : LB g C) (e : g = h ++ up y) :
    y <:+ C := by
  induction y using List.reverseRecOn generalizing g C with
  | nil => exact List.nil_suffix
  | append_singleton y c ih =>
    have e' : g = (h ++ up y) ++ [(c : WithBot A)] := by simpa [up] using e
    rcases C.eq_nil_or_concat with rfl | ⟨C, d, rfl⟩
    · rcases hg with hg | ⟨g0, hg⟩
      · rw [hg] at e'; simp [up] at e'
      · rw [hg] at e'
        have := (List.append_inj' (show g0 ++ [⊥] = _ from e') rfl).2
        simp at this
    · have key : ∃ g1, LB g1 C ∧ g = g1 ++ [(d : WithBot A)] := by
        rcases hg with hg | ⟨g0, hg⟩
        · exact ⟨up C, .inl rfl, by rw [hg]; simp [up]⟩
        · exact ⟨g0 ++ ⊥ :: up C, .inr ⟨g0, rfl⟩, by rw [hg]; simp [up]⟩
      obtain ⟨g1, h1, h2⟩ := key
      rw [h2] at e'
      obtain ⟨h3, h4⟩ := List.append_inj' e' rfl
      obtain ⟨u, hu⟩ := ih h1 h3
      have : d = c := by simpa using h4
      exact ⟨u, by rw [this, ← hu]; simp⟩

/-- The steps from a word whose last block is `q a`. -/
theorem step_cases {g : List (WithBot A)} {C q : List A} {a : A} (hg : LB g C)
    {w : List (WithBot A)} (h : St w (g ++ ⊥ :: up (q ++ [a]))) :
    w = g ++ ⊥ :: up q ∨ ∃ b y n, b < a ∧ y <:+ C ∧ Al q b y ∧
      w = g ++ (List.replicate n (⊥ :: up (q ++ b :: y))).flatten ++ ⊥ :: up (q ++ [b]) := by
  have e0 : g ++ ⊥ :: up (q ++ [a]) = (g ++ ⊥ :: up q) ++ [(a : WithBot A)] := by simp [up]
  rw [e0] at h
  generalize hW : (g ++ ⊥ :: up q) ++ [(a : WithBot A)] = W at h
  cases h with
  | del u c => exact .inl (List.append_inj' hW rfl).1.symm
  | cp h t c b n hb hF =>
    obtain ⟨p, b', y, rfl, hAl, rfl⟩ := hF
    obtain ⟨h1, h2⟩ := List.append_inj' hW rfl
    have hc : (a : WithBot A) = c := by simpa using h2
    subst hc
    have h1' : g ++ ⊥ :: up q = (h ++ up y) ++ ⊥ :: up p := by simpa using h1
    obtain ⟨h3, rfl⟩ := last_bot h1'
    refine .inr ⟨b', y, n, WithBot.coe_lt_coe.1 hb, hg.suffix h3, hAl, ?_⟩
    clear h1 h1' hW h2 e0
    subst h3
    have : ∀ n, h ++ cp (up y ++ ⊥ :: up q ++ [(b' : WithBot A)]) (n + 1) =
        h ++ up y ++ (List.replicate n (⊥ :: up (q ++ b' :: y))).flatten ++ ⊥ :: up (q ++ [b']) := by
      intro n
      induction n with
      | zero => simp [cp, up]
      | succ n ih =>
        have e1 : ∀ n, up y ++ (List.replicate n (⊥ :: up (q ++ b' :: y))).flatten ++
            ⊥ :: up (q ++ [b']) = cp (up y ++ ⊥ :: up q ++ [(b' : WithBot A)]) (n + 1) := by
          intro n
          induction n with
          | zero => simp [cp, up]
          | succ n ih2 =>
            rw [cp_succ', ← ih2]
            simp [List.replicate_succ, up]
        rw [← e1]; simp
    exact this n

variable (Al) in
/-- One more copy of the last block `C`, begun but not finished, does no harm. -/
def P (C : List A) : Prop :=
  ∀ g, LB g C → SN g → ∀ q, q <+: C → SN (g ++ ⊥ :: up q)

theorem many {D : List A} (hP : P Al D) {g : List (WithBot A)} (h : SN (g ++ ⊥ :: up D))
    {q : List A} (hq : q <+: D) (h0 : SN (g ++ ⊥ :: up q)) (n : ℕ) :
    SN (g ++ (List.replicate n (⊥ :: up D)).flatten ++ ⊥ :: up q) := by
  have h1 : ∀ n, SN (g ++ (List.replicate (n + 1) (⊥ :: up D)).flatten) := by
    intro n
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have e : ∀ n, g ++ (List.replicate (n + 1) (⊥ :: up D)).flatten =
          (g ++ (List.replicate n (⊥ :: up D)).flatten) ++ ⊥ :: up D := by
        intro n; rw [List.replicate_succ']; simp
      rw [e]
      exact hP _ (by rw [e]; exact LB.next _ _) ih D (List.prefix_refl _)
  cases n with
  | zero => simpa using h0
  | succ n =>
    have e : g ++ (List.replicate (n + 1) (⊥ :: up D)).flatten =
        (g ++ (List.replicate n (⊥ :: up D)).flatten) ++ ⊥ :: up D := by
      rw [List.replicate_succ']; simp
    exact hP _ (by rw [e]; exact LB.next _ _) (h1 n) q hq

variable [WellFoundedLT A]

/-- The main step. The block `D = u y` is being written below the last block `C`, and `y` is an
end part of `C`. If all blocks that come from `D` by edits are harmless, so is every beginning of
`D` from `u` on. -/
theorem key (hE : WellFounded (Ed Al)) (hT : Tidy Al) {g : List (WithBot A)} {C : List A}
    (hg : LB g C) (D : List A) : ∀ u y, D = u ++ y → y <:+ C →
    (∀ D', Relation.TransGen (Ed Al) D' D → P Al D') →
    (∀ y1 a z b y', y = y1 ++ a :: z → b < a → y' <:+ C → Al (u ++ y1) b y' → y' <:+ D) →
    SN (g ++ ⊥ :: up u) → ∀ y1, y1 <+: y → SN (g ++ ⊥ :: up (u ++ y1)) := by
  induction D using hE.induction with
  | _ D ih =>
    intro u y hD hy hP hs hu y1
    induction y1 using List.reverseRecOn with
    | nil => intro _; simpa using hu
    | append_singleton y1 a ihy =>
      rintro ⟨z, hz⟩
      have hz' : y = y1 ++ a :: z := by rw [← hz]; simp
      have h1 := ihy ⟨a :: z, hz'.symm⟩
      rw [← List.append_assoc]
      -- the letter `a`, and all smaller letters in its place
      have hc : ∀ c, c ≤ a → SN (g ++ ⊥ :: up (u ++ y1 ++ [c])) := by
        intro c
        induction c using (wellFounded_lt (α := A)).induction with
        | _ c ihc =>
          intro hca
          refine ⟨_, fun w hw => ?_⟩
          rcases step_cases hg hw with rfl | ⟨b, y', n, hb, hy', hAl, rfl⟩
          · exact h1
          · have hba := hb.trans_le hca
            have hED : Ed Al (u ++ y1 ++ b :: y') D :=
              ⟨u ++ y1, a, z, b, y', by rw [hD, hz']; simp, hba, hs y1 a z b y' hz' hba hy' hAl,
                hAl, rfl⟩
            have h2 := ihc b hb hba.le
            have h3 := ih _ hED (u ++ y1 ++ [b]) y' (by simp) hy'
              (fun D' hD' => hP D' (hD'.tail hED)) (fun y2 a' z' b' y'' e hb' hy'' hAl' => by
                have := hT _ _ _ _ _ _ _ _ hAl e hb' (by simpa using hAl')
                have h4 : y'' <:+ y' := (List.suffix_or_suffix_of_suffix hy'' hy').elim id
                  fun h => this h ▸ List.suffix_refl _
                exact h4.trans ⟨u ++ y1 ++ [b], by simp⟩) h2 y' (List.prefix_refl _)
            have h3' : SN (g ++ ⊥ :: up (u ++ y1 ++ b :: y')) := by simpa using h3
            exact many (hP _ (.single hED)) h3' ⟨y', by simp⟩ h2 n
      exact hc a le_rfl

theorem all_P (hE : WellFounded (Ed Al)) (hT : Tidy Al) (C : List A) : P Al C := by
  induction C using hE.transGen.induction with
  | _ C ih =>
    intro g hg hs q hq
    have h0 : SN (g ++ ⊥ :: up ([] : List A)) := by
      refine ⟨_, fun w hw => ?_⟩
      generalize hW : g ++ ⊥ :: up ([] : List A) = W at hw
      cases hw with
      | del _ c => rw [← (List.append_inj' (show g ++ [⊥] = _ ++ [c] from hW) rfl).1]; exact hs
      | cp h t c b n hb _ =>
        have := (List.append_inj' (show g ++ [⊥] = (h ++ t) ++ [c] from hW) rfl).2
        have hc : ⊥ = c := by simpa using this
        subst hc; exact absurd hb not_lt_bot
    simpa using key hE hT hg C [] C rfl (List.suffix_refl _) ih
      (fun _ _ _ _ _ _ _ h _ => h) h0 q hq

theorem wf_of_edit (hE : WellFounded (Ed Al)) (hT : Tidy Al) : WellFounded St := by
  classical
  have hP := all_P hE hT
  -- a word without separator only loses letters
  have h0 : ∀ q : List A, SN (up q) := by
    intro q
    induction q using List.reverseRecOn with
    | nil => exact ⟨_, fun w hw => by
        have := hw.ne
        simp [up] at this⟩
    | append_singleton q a ih =>
      refine ⟨_, fun w hw => ?_⟩
      generalize hW : up (q ++ [a]) = W at hw
      have hW' : up q ++ [(a : WithBot A)] = W := by rw [← hW]; simp [up]
      cases hw with
      | del _ c => rw [← (List.append_inj' hW' rfl).1]; exact ih
      | cp h t c b n hb hF =>
        obtain ⟨p, b', y, -, -, rfl⟩ := hF
        have := (List.append_inj' hW' rfl).1
        exact absurd (this ▸ (by simp : (⊥ : WithBot A) ∈ h ++ (up y ++ ⊥ :: up p))) (bot_up q)
  -- one more block, of any kind
  have h1 : ∀ (g : List (WithBot A)) C, LB g C → SN g → ∀ q : List A, SN (g ++ ⊥ :: up q) := by
    intro g C hg hs q
    induction q using List.reverseRecOn with
    | nil => exact hP C g hg hs [] List.nil_prefix
    | append_singleton q a ih =>
      induction a using (wellFounded_lt (α := A)).induction with
      | _ a iha =>
        refine ⟨_, fun w hw => ?_⟩
        rcases step_cases hg hw with rfl | ⟨b, y', n, hb, hy', hAl, rfl⟩
        · exact ih
        · have h2 := iha b hb
          have h3 := key hE hT hg (q ++ b :: y') (q ++ [b]) y' (by simp) hy' (fun D' _ => hP D')
            (fun y2 a' z' b' y'' e hb' hy'' hAl' => by
              have := hT _ _ _ _ _ _ _ _ hAl e hb' (by simpa using hAl')
              have h4 : y'' <:+ y' := (List.suffix_or_suffix_of_suffix hy'' hy').elim id
                fun h => this h ▸ List.suffix_refl _
              exact h4.trans ⟨q ++ [b], by simp⟩) h2 y' (List.prefix_refl _)
          have h3' : SN (g ++ ⊥ :: up (q ++ b :: y')) := by simpa using h3
          exact many (hP _) h3' ⟨y', by simp⟩ h2 n
  -- every word is a row of blocks
  have h2 : ∀ w : List (WithBot A), SN w ∧ ∃ C, LB w C := by
    intro w
    induction h : w.count ⊥ using Nat.strong_induction_on generalizing w with
    | _ k ih =>
      by_cases hw : (⊥ : WithBot A) ∈ w
      · obtain ⟨s, t, e, ht⟩ := List.eq_append_cons_of_mem (List.mem_reverse.2 hw)
        have e' : w = t.reverse ++ ⊥ :: s.reverse := by
          have := congrArg List.reverse e; simpa using this
        obtain ⟨q, hq⟩ := exists_up s.reverse (by simpa using ht)
        rw [hq] at e'
        have hlt : t.reverse.count ⊥ < k := by rw [← h, e']; simp
        obtain ⟨h3, C, h4⟩ := ih _ hlt t.reverse rfl
        exact ⟨e' ▸ h1 _ C h4 h3 q, q, .inr ⟨_, e'⟩⟩
      · obtain ⟨q, rfl⟩ := exists_up w hw
        exact ⟨h0 q, q, .inl rfl⟩
  exact ⟨fun w => (h2 w).1⟩

omit [WellFoundedLT A] in
theorem edit_of_wf (h : WellFounded St) : WellFounded (Ed Al) := by
  have dels : ∀ u v : List (WithBot A), Relation.ReflTransGen St u (u ++ v) := by
    intro u v
    induction v using List.reverseRecOn with
    | nil => simpa using Relation.ReflTransGen.refl
    | append_singleton v _ ih => rw [← List.append_assoc]; exact .tail ih (.del _ _)
  have key : ∀ w : List (WithBot A), ∀ g C, w = g ++ up C ++ ⊥ :: up C → Acc (Ed Al) C := by
    intro w
    induction w using h.transGen.induction with
    | _ w ih =>
      rintro g C rfl
      refine ⟨_, ?_⟩
      rintro _ ⟨p, a, z, b, y, hC, hb, ⟨x, hx⟩, hAl, rfl⟩
      refine ih _ ?_ (g ++ up C ++ [⊥]) (p ++ b :: y) rfl
      have h1 := Cp.cp (F := F Al) (g ++ up x) (up y ++ ⊥ :: up p) (a : WithBot A) b 2
        (WithBot.coe_lt_coe.2 hb) ⟨p, b, y, rfl, hAl, rfl⟩
      have e1 : (g ++ up x) ++ (up y ++ ⊥ :: up p) ++ [(a : WithBot A)] ++ up z =
          g ++ up C ++ ⊥ :: up C := by
        rw [show g ++ up C ++ ⊥ :: up C = g ++ up (x ++ y) ++ ⊥ :: up (p ++ a :: z) by
          rw [hx, ← hC]]
        simp [up]
      have e2 : (g ++ up x) ++ cp (up y ++ ⊥ :: up p ++ [(b : WithBot A)]) (2 + 1) =
          g ++ up C ++ [⊥] ++ up (p ++ b :: y) ++ ⊥ :: up (p ++ b :: y) ++ (⊥ :: up (p ++ [b])) := by
        rw [← hx]; simp [cp, up]
      rw [e2] at h1
      rw [← e1]
      exact Relation.TransGen.tail' (dels _ _) h1 |>.trans_left (dels _ _)
  exact ⟨fun C => key _ [] C rfl⟩

/-- **All runs of the copying system end if and only if all runs of the edits end.** -/
theorem wf_iff_edit (hT : Tidy Al) : WellFounded (Cp (F Al)) ↔ WellFounded (Ed Al) :=
  ⟨edit_of_wf, fun h => wf_of_edit h hT⟩

end LogicUnity.FoothillEdit

#print axioms LogicUnity.FoothillEdit.wf_iff_edit
