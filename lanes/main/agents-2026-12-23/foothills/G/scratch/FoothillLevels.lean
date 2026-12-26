import LogicUnity.CrossRepo.RoadCrossRootFoothillStates
import Mathlib.Combinatorics.Colex

/-!
# With copying, few states make many levels

`FoothillStates.rank_lt` bounds the ranks of a terminating system with copying by
`ω ^ ω ^ (q * (k * 2 ^ (q * q)))`. Here is a system with `2 n + 2` states and `3 n + 3` letters in
which a configuration has rank at least `ω ^ ω ^ (2 ^ n - 1)` (`le_rank`). So the number of levels
is exponential in the number of states, and the bound `ω ^ ω ^ (q * k)` is wrong
(`states_mul_letters_fails`).

A block is a set `Y` of numbers below `n`, written as letters, and a closing letter `B`. A block
above `u` may be replaced by many copies of `u`, or by many blocks with a smaller set above `u`.
The new set is guessed and written; that it is smaller than the old one is checked on copies, one
for each number `i < n`: the state `find i` or `avoid i` runs down to the old block and sees
whether `i` is there. The copy is lost in the check, one bit of it is kept in the state.
-/

namespace LogicUnity.FoothillLevels

open Ordinal LogicUnity.FoothillStates

variable {n : ℕ}

inductive St (n : ℕ)
  | go | drop | find (i : Fin n) | avoid (i : Fin n)

inductive Lt (n : ℕ)
  | t (i : Fin n) | yes (i : Fin n) | no (i : Fin n) | B | fuel | mark

open St Lt

/-- The level of a set. -/
def val (Y : Finset (Fin n)) : ℕ := ∑ i ∈ Y, 2 ^ (i : ℕ)

/-- The block of a set. -/
noncomputable def blk (Y : Finset (Fin n)) : List (Lt n) := Y.toList.map t ++ [B]

open Classical in
/-- The questions whether the next block is that of `X`. -/
noncomputable def chk (X : Finset (Fin n)) (l : List (Fin n)) : List (List (Lt n)) :=
  l.map fun i => [if i ∈ X then yes i else no i]

inductive Rule : St n → Lt n → St n → List (List (Lt n)) → Prop
  | block (a) (ha : a = B ∨ ∃ i, a = t i) (m c : ℕ) :
      Rule go a go (List.replicate c (List.replicate m fuel ++ [mark, a]))
  | guess (X Y) (h : val Y < val X) : Rule go fuel go (chk X (List.finRange n) ++ [blk Y])
  | mark : Rule go mark drop [[]]
  | dropB : Rule drop B go [[]]
  | dropS (a) (h : a ≠ B) : Rule drop a drop [[]]
  | yes (i) : Rule go (yes i) (find i) [[]]
  | no (i) : Rule go (no i) (avoid i) [[]]
  | found (i) : Rule (find i) (t i) go []
  | findS (i a) (h : a ≠ t i) (h' : a ≠ B) : Rule (find i) a (find i) [[]]
  | avoidS (i a) (h : a ≠ t i) (h' : a ≠ B) : Rule (avoid i) a (avoid i) [[]]
  | avoided (i) : Rule (avoid i) B go []

/-- An empty word is taken away in the state `go` only. -/
def Pop (p r : St n) : Prop := p = go ∧ r = go

/-- The set of the first block of a word. -/
def lev : List (Lt n) → Finset (Fin n)
  | [] => ∅
  | B :: _ => ∅
  | t i :: w => insert i (lev w)
  | _ :: w => lev w

/-- What comes after the first block. -/
def rest : List (Lt n) → List (Lt n)
  | [] => []
  | B :: w => w
  | _ :: w => rest w

theorem lev_blk (Y : Finset (Fin n)) (w : List (Lt n)) : lev (blk Y ++ w) = Y := by
  have h : ∀ l : List (Fin n), lev (l.map t ++ [B] ++ w) = l.toFinset := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simp only [List.map_cons, List.cons_append, lev, List.toFinset_cons, ih]
  rw [blk, h, Finset.toList_toFinset]

theorem rest_blk (Y : Finset (Fin n)) (w : List (Lt n)) : rest (blk Y ++ w) = w := by
  have h : ∀ l : List (Fin n), rest (l.map t ++ [B] ++ w) = w := by
    intro l
    induction l with
    | nil => rfl
    | cons i l ih => simpa only [List.map_cons, List.cons_append, rest] using ih
  exact h _

theorem blk_cons (Y : Finset (Fin n)) (w : List (Lt n)) :
    ∃ a u, blk Y ++ w = a :: u ∧ (a = B ∨ ∃ i, a = t i) := by
  unfold blk
  cases Y.toList with
  | nil => exact ⟨B, w, rfl, .inl rfl⟩
  | cons i l => exact ⟨t i, _, rfl, .inr ⟨i, rfl⟩⟩

theorem lev_fuel (m : ℕ) (w : List (Lt n)) :
    lev (List.replicate m fuel ++ mark :: w) = lev w := by
  induction m with
  | zero => rfl
  | succ m ih => simpa [List.replicate_succ, lev] using ih

theorem rest_length (w : List (Lt n)) : (rest w).length ≤ w.length := by
  induction w with
  | nil => exact le_rfl
  | cons a w ih => cases a <;> simp only [rest, List.length_cons] <;> omega

/-! ### The system terminates -/

local notation "SN" => Acc (Step (Rule (n := n)) Pop)

theorem sn_stuck (p : St n) (hp : p ≠ go) (S : List (List (Lt n))) : SN (p, [] :: S) :=
  ⟨_, fun d hd => by cases hd with | pop _ h => exact absurd h.1 hp⟩

theorem sn_nil (p : St n) : SN (p, []) := ⟨_, fun _ hd => nomatch hd⟩

theorem sn_find (i : Fin n) (w : List (Lt n)) (S : List (List (Lt n)))
    (h : i ∈ lev w → SN (go, S)) : SN (find i, w :: S) := by
  induction w with
  | nil => exact sn_stuck _ (by simp) S
  | cons a w ih =>
    refine ⟨_, fun d hd => ?_⟩
    cases hd with
    | rule _ _ hr =>
      cases hr with
      | found => exact h (by simp [lev])
      | findS _ _ h1 h2 =>
        refine ih fun hi => h ?_
        cases a <;> simp_all [lev]

theorem sn_avoid (i : Fin n) (w : List (Lt n)) (S : List (List (Lt n)))
    (h : i ∉ lev w → SN (go, S)) : SN (avoid i, w :: S) := by
  induction w with
  | nil => exact sn_stuck _ (by simp) S
  | cons a w ih =>
    refine ⟨_, fun d hd => ?_⟩
    cases hd with
    | rule _ _ hr =>
      cases hr with
      | avoided => exact h (by simp [lev])
      | avoidS _ _ h1 h2 =>
        refine ih fun hi => h ?_
        cases a <;> simp_all [lev]
        exact fun h => h1 h.symm

theorem sn_drop (w : List (Lt n)) (S : List (List (Lt n))) (h : SN (go, rest w :: S)) :
    SN (drop, w :: S) := by
  induction w with
  | nil => exact sn_stuck _ (by simp) S
  | cons a w ih =>
    refine ⟨_, fun d hd => ?_⟩
    cases hd with
    | rule _ _ hr =>
      cases hr with
      | dropB => exact h
      | dropS _ h1 =>
        refine ih ?_
        cases a <;> simp_all [rest]

theorem sn_chk (X : Finset (Fin n)) (z : List (Lt n)) (l : List (Fin n))
    (S : List (List (Lt n))) (h : (∀ i ∈ l, (i ∈ X ↔ i ∈ lev z)) → SN (go, S)) :
    SN (go, under z (chk X l) ++ S) := by
  induction l with
  | nil => exact h (by simp)
  | cons i l ih =>
    refine ⟨_, fun d hd => ?_⟩
    by_cases hi : i ∈ X
    · have hd' : Step Rule Pop d (go, (Lt.yes i :: z) :: (under z (chk X l) ++ S)) := by
        simpa [chk, under, hi] using hd
      cases hd' with
      | rule _ _ hr =>
        cases hr with
        | block _ ha => simp at ha
        | yes =>
          exact sn_find i z _ fun h1 => ih fun h2 => h (by simpa [hi, h1] using h2)
    · have hd' : Step Rule Pop d (go, (Lt.no i :: z) :: (under z (chk X l) ++ S)) := by
        simpa [chk, under, hi] using hd
      cases hd' with
      | rule _ _ hr =>
        cases hr with
        | block _ ha => simp at ha
        | no =>
          exact sn_avoid i z _ fun h1 => ih fun h2 => h (by simpa [hi, h1] using h2)

/-- A word does no harm in the state `go`. -/
def Good (u : List (Lt n)) : Prop := ∀ S, SN (go, S) → SN (go, u :: S)

theorem good_nil : Good ([] : List (Lt n)) := fun S hS =>
  ⟨_, fun d hd => by cases hd with | pop _ h => rw [h.2]; exact hS⟩

theorem good_mark {w : List (Lt n)} (h : Good (rest w)) : Good (mark :: w) := by
  refine fun S hS => ⟨_, fun d hd => ?_⟩
  cases hd with
  | rule _ _ hr =>
    cases hr with
    | block _ ha => simp at ha
    | mark => exact sn_drop w S (h S hS)

theorem good_fuel {z : List (Lt n)} (h : ∀ Y, val Y < val (lev z) → Good (blk Y ++ z)) :
    Good (fuel :: z) := by
  refine fun S hS => ⟨_, fun d hd => ?_⟩
  cases hd with
  | rule _ _ hr =>
    cases hr with
    | block _ ha => simp at ha
    | guess X Y hXY =>
      rw [under_append, List.append_assoc]
      refine sn_chk X z _ _ fun h1 => ?_
      have hX : X = lev z := Finset.ext fun i => h1 i (List.mem_finRange i)
      exact h Y (hX ▸ hXY) S hS

theorem good_block (N : ℕ) : ∀ (a : Lt n) (u : List (Lt n)), (a = B ∨ ∃ i, a = t i) →
    val (lev (a :: u)) = N → Good (rest (a :: u)) → Good (a :: u) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro a u ha hN hr S hS
    have h1 : ∀ m : ℕ, Good (List.replicate m fuel ++ mark :: a :: u) := by
      intro m
      induction m with
      | zero => exact good_mark hr
      | succ m ihm =>
        rw [List.replicate_succ, List.cons_append]
        refine good_fuel fun Y hY => ?_
        rw [lev_fuel, hN] at hY
        obtain ⟨b, v, h2, hb⟩ := blk_cons Y (List.replicate m fuel ++ mark :: a :: u)
        have h3 := ih (val Y) hY b v hb (by rw [← h2, lev_blk]) (by rw [← h2, rest_blk]; exact ihm)
        rwa [h2]
    refine ⟨_, fun d hd => ?_⟩
    cases hd with
    | rule _ _ h =>
      cases h with
      | block _ _ m c =>
        induction c with
        | zero => exact hS
        | succ c ihc =>
          have := h1 m _ ihc
          simpa [under, List.replicate_succ] using this
      | guess => simp at ha
      | mark => simp at ha
      | yes => simp at ha
      | no => simp at ha

theorem good (u : List (Lt n)) : Good u := by
  induction h : u.length using Nat.strong_induction_on generalizing u with
  | _ N ih =>
    subst h
    cases u with
    | nil => exact good_nil
    | cons a w =>
      have hw : Good w := ih _ (by simp) w rfl
      have hr : Good (rest w) :=
        ih _ (by have := rest_length w; simp only [List.length_cons]; omega) _ rfl
      cases a with
      | t i => exact good_block _ _ _ (.inr ⟨i, rfl⟩) rfl hr
      | B => exact good_block _ _ _ (.inl rfl) rfl hw
      | mark => exact good_mark hr
      | fuel =>
        refine good_fuel fun Y _ => ?_
        obtain ⟨b, v, h2, hb⟩ := blk_cons Y w
        rw [h2]
        exact good_block _ b v hb rfl (by rw [← h2, rest_blk]; exact hw)
      | yes i =>
        refine fun S hS => ⟨_, fun d hd => ?_⟩
        cases hd with
        | rule _ _ hr =>
          cases hr with
          | block _ ha => simp at ha
          | yes => exact sn_find i w S fun _ => hS
      | no i =>
        refine fun S hS => ⟨_, fun d hd => ?_⟩
        cases hd with
        | rule _ _ hr =>
          cases hr with
          | block _ ha => simp at ha
          | no => exact sn_avoid i w S fun _ => hS

/-- The system terminates, from every configuration. -/
theorem wf : WellFounded (Step (Rule (n := n)) Pop) := by
  have h : ∀ S : List (List (Lt n)), SN (go, S) := by
    intro S
    induction S with
    | nil => exact sn_nil _
    | cons u S ih => exact good u S ih
  refine ⟨fun ⟨p, S⟩ => ?_⟩
  cases S with
  | nil => exact sn_nil p
  | cons u S =>
    cases p with
    | go => exact h _
    | drop => exact sn_drop u S (h _)
    | find i => exact sn_find i u S fun _ => h _
    | avoid i => exact sn_avoid i u S fun _ => h _

/-! ### The ranks are large -/

local notation "Run" => Leads (Rule (n := n)) Pop
local notation "ρ" => rk (Rule (n := n)) Pop

theorem run_head {p r : St n} {a : Lt n} {L : List (List (Lt n))} {u : List (Lt n)}
    {S : List (List (Lt n))} {c : St n × List (List (Lt n))} (h : Rule p a r L)
    (h2 : Run (r, under u L ++ S) c) : Run (p, (a :: u) :: S) c :=
  Relation.ReflTransGen.head (Step.rule u S h) h2

theorem run_find (i : Fin n) (w : List (Lt n)) (S : List (List (Lt n))) (h : i ∈ lev w) :
    Run (find i, w :: S) (go, S) := by
  induction w with
  | nil => simp [lev] at h
  | cons a w ih =>
    by_cases h1 : a = t i
    · subst h1; exact run_head (Rule.found i) .refl
    · have h2 : a ≠ B := by rintro rfl; simp [lev] at h
      refine run_head (Rule.findS i a h1 h2) (ih ?_)
      cases a <;> simp_all [lev]
      exact h.resolve_left fun h => h1 h.symm

theorem run_avoid (i : Fin n) (w : List (Lt n)) (S : List (List (Lt n))) (h : i ∉ lev w)
    (hB : B ∈ w) : Run (avoid i, w :: S) (go, S) := by
  induction w with
  | nil => simp at hB
  | cons a w ih =>
    by_cases h2 : a = B
    · subst h2; exact run_head (Rule.avoided i) .refl
    · have h1 : a ≠ t i := by rintro rfl; simp [lev] at h
      refine run_head (Rule.avoidS i a h1 h2) (ih ?_ ?_)
      · cases a <;> simp_all [lev]
      · exact (List.mem_cons.1 hB).resolve_left fun h => h2 h.symm

theorem run_drop (w : List (Lt n)) (S : List (List (Lt n))) (hB : B ∈ w) :
    Run (drop, w :: S) (go, rest w :: S) := by
  induction w with
  | nil => simp at hB
  | cons a w ih =>
    by_cases h2 : a = B
    · subst h2; exact run_head Rule.dropB .refl
    · refine run_head (Rule.dropS a h2) ?_
      have := ih ((List.mem_cons.1 hB).resolve_left fun h => h2 h.symm)
      cases a <;> first | exact this | exact absurd rfl h2

theorem run_chk (z : List (Lt n)) (hB : B ∈ z) (l : List (Fin n)) (S : List (List (Lt n))) :
    Run (go, under z (chk (lev z) l) ++ S) (go, S) := by
  induction l with
  | nil => exact .refl
  | cons i l ih =>
    refine Relation.ReflTransGen.trans ?_ ih
    by_cases hi : i ∈ lev z
    · have := run_head (Rule.yes i)
        (run_find i z (under z (chk (lev z) l) ++ S) hi)
      simpa [chk, under, hi, Leads] using this
    · have := run_head (Rule.no i)
        (run_avoid i z (under z (chk (lev z) l) ++ S) hi hB)
      simpa [chk, under, hi, Leads] using this

theorem exists_val {j : ℕ} (hj : j < 2 ^ n) : ∃ Y : Finset (Fin n), val Y = j := by
  classical
  have h1 := Finset.sum_toFinset_bitIndices_two_pow j
  have h2 : ∀ i ∈ j.bitIndices.toFinset, i < n := by
    intro i hi
    have h3 : 2 ^ i ≤ j := by
      conv_rhs => rw [← h1]
      exact Finset.single_le_sum (f := fun i => 2 ^ i) (fun _ _ => Nat.zero_le _) hi
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).1 (h3.trans_lt hj)
  refine ⟨Finset.univ.filter fun i : Fin n => (i : ℕ) ∈ j.bitIndices.toFinset, ?_⟩
  conv_rhs => rw [← h1]
  refine Finset.sum_bij (fun i _ => (i : ℕ)) ?_ ?_ ?_ ?_
  · intro i hi; exact (Finset.mem_filter.1 hi).2
  · intro i _ i' _ h; exact Fin.ext h
  · intro i hi; exact ⟨⟨i, h2 i hi⟩, by simpa using hi, rfl⟩
  · intro i _; rfl

theorem val_lt (Y : Finset (Fin n)) : val Y < 2 ^ n := by
  have h1 : val Y ≤ val (Finset.univ : Finset (Fin n)) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 : val (Finset.univ : Finset (Fin n)) = ∑ i ∈ Finset.range n, 2 ^ i :=
    Fin.sum_univ_eq_sum_range (fun i => 2 ^ i) n
  have h3 := Nat.geomSum_eq (le_refl 2) n
  have h4 : 0 < 2 ^ n := by positivity
  omega

/-- The word `u` on top adds at least `α` to the rank. -/
def Adds (u : List (Lt n)) (α : Ordinal) : Prop := ∀ S, ρ (go, S) + α ≤ ρ (go, u :: S)

theorem adds_nil : Adds ([] : List (Lt n)) 1 := fun S =>
  Order.add_one_le_of_lt (rk_lt wf (.pop S ⟨rfl, rfl⟩))

theorem Adds.replicate {u : List (Lt n)} {α : Ordinal} (h : Adds u α) (c : ℕ)
    (S : List (List (Lt n))) : ρ (go, S) + α * c ≤ ρ (go, List.replicate c u ++ S) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.cast_succ, mul_add_one, ← add_assoc]
    exact (by gcongr : _ ≤ _).trans (h (List.replicate c u ++ S))

theorem add_mul_le {x α l y : Ordinal} (hl : Order.IsSuccLimit l)
    (h : ∀ β < l, x + α * β ≤ y) : x + α * l ≤ y := by
  have h0 : x ≤ y := by simpa using h 0 hl.bot_lt
  rw [← Ordinal.le_sub_of_le h0, Ordinal.mul_le_iff_of_isSuccLimit hl]
  exact fun β hβ => (Ordinal.le_sub_of_le h0).2 (h β hβ)

/-- **A block of level `N` on top of `u` multiplies what `u` adds by `ω ^ ω ^ N`.** -/
theorem adds_blk (N : ℕ) : ∀ (Y : Finset (Fin n)), val Y = N → ∀ (u : List (Lt n)) (α : Ordinal),
    Adds u α → Adds (blk Y ++ u) (α * ω ^ ω ^ (N : Ordinal)) := by
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro Y hY u α hu
    obtain ⟨a, v, h1, ha⟩ := blk_cons Y u
    have hB : B ∈ a :: v := by rw [← h1]; simp [blk]
    have hl : lev (a :: v) = Y := by rw [← h1, lev_blk]
    have hr : rest (a :: v) = u := by rw [← h1, rest_blk]
    have h0 : Adds (mark :: a :: v) α := by
      intro S
      have h2 := run_head Rule.mark (run_drop (a :: v) S hB)
      rw [hr] at h2
      exact (hu S).trans (rk_leads wf h2)
    have hblock : ∀ (m c : ℕ) (S : List (List (Lt n))),
        ρ (go, List.replicate c (List.replicate m fuel ++ mark :: a :: v) ++ S) <
          ρ (go, (a :: v) :: S) := by
      intro m c S
      refine rk_lt wf ?_
      have := Step.rule (E := Pop) v S (Rule.block a ha m c)
      simpa [under] using this
    rw [h1]
    rcases Nat.eq_zero_or_pos N with rfl | hN
    · intro S
      rw [Nat.cast_zero, opow_zero, opow_one]
      refine add_mul_le isSuccLimit_omega0 fun β hβ => ?_
      obtain ⟨c, rfl⟩ := lt_omega0.1 hβ
      exact (h0.replicate c S).trans (hblock 0 c S).le
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one.2 hN
      obtain ⟨Y', hY'⟩ := exists_val (n := n) (j := j)
        (by have := val_lt Y; omega)
      have hm : ∀ m : ℕ, Adds (List.replicate m fuel ++ mark :: a :: v)
          (α * ω ^ (ω ^ (j : Ordinal) * m)) := by
        intro m
        induction m with
        | zero => simpa using h0
        | succ m ihm =>
          set z := List.replicate m fuel ++ mark :: a :: v with hz
          have hlz : lev z = Y := by rw [hz, lev_fuel, hl]
          have hBz : B ∈ z := by rw [hz]; exact List.mem_append_right _ (.tail _ hB)
          intro S
          have h2 := ih j (Nat.lt_succ_self j) Y' hY' z _ ihm S
          rw [mul_assoc, ← opow_add, ← mul_add_one, ← Nat.cast_succ] at h2
          refine h2.trans ?_
          have h3 := Step.rule (E := Pop) z S (Rule.guess Y Y' (by rw [hY, hY']; omega))
          rw [under_append, List.append_assoc] at h3
          have h4 := run_chk z hBz (List.finRange n) (under z [blk Y'] ++ S)
          rw [hlz] at h4
          exact rk_leads wf (.head h3 h4)
      intro S
      rw [Nat.cast_succ, opow_add_one]
      have hlim : Order.IsSuccLimit (ω ^ (j : Ordinal) * ω) :=
        isSuccLimit_mul_right (opow_pos _ omega0_pos) isSuccLimit_omega0
      refine add_mul_le (isSuccLimit_opow one_lt_omega0 hlim) fun β hβ => ?_
      obtain ⟨γ, hγ, hβ⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero hlim).1 hβ
      obtain ⟨δ, hδ, hγ⟩ := (lt_mul_iff_of_isSuccLimit isSuccLimit_omega0).1 hγ
      obtain ⟨m, rfl⟩ := lt_omega0.1 hδ
      calc _ ≤ ρ (go, S) + α * ω ^ (ω ^ (j : Ordinal) * m) := by
            gcongr
            exact hβ.le.trans (opow_le_opow_right omega0_pos hγ.le)
        _ ≤ _ := hm m S
        _ ≤ _ := by simpa using (hblock m 1 S).le

/-! ### Counting -/

/-- The states are `2 n + 2`. -/
theorem card_states : Nat.card (St n) = 2 * n + 2 := by
  let e : St n ≃ Bool × Option (Fin n) :=
    { toFun := fun
        | go => (true, none) | drop => (false, none)
        | find i => (true, some i) | avoid i => (false, some i)
      invFun := fun
        | (true, none) => go | (false, none) => drop
        | (true, some i) => find i | (false, some i) => avoid i
      left_inv := by rintro (_ | _ | i | i) <;> rfl
      right_inv := by rintro ⟨_ | _, _ | i⟩ <;> rfl }
  rw [Nat.card_congr e]
  simp [Nat.card_eq_fintype_card]; ring

/-- The letters are `3 n + 3`. -/
theorem card_letters : Nat.card (Lt n) = 3 * n + 3 := by
  let e : Lt n ≃ Fin 3 × Option (Fin n) :=
    { toFun := fun
        | t i => (0, some i) | yes i => (1, some i) | no i => (2, some i)
        | B => (0, none) | fuel => (1, none) | mark => (2, none)
      invFun := fun
        | (0, some i) => t i | (1, some i) => yes i | (2, some i) => no i
        | (0, none) => B | (1, none) => fuel | (2, none) => mark
      left_inv := by rintro (i | i | i | _ | _ | _) <;> rfl
      right_inv := by rintro ⟨x, _ | i⟩ <;> fin_cases x <;> rfl }
  rw [Nat.card_congr e]
  simp [Nat.card_eq_fintype_card]; ring

/-- **A terminating system with copying, `2 n + 2` states and `3 n + 3` letters, in which a
configuration has rank at least `ω ^ ω ^ (2 ^ n - 1)`.** -/
theorem le_rank (n : ℕ) : ω ^ ω ^ ((2 ^ n - 1 : ℕ) : Ordinal) ≤
    rk (Rule (n := n)) Pop (go, [blk Finset.univ]) := by
  obtain ⟨Y, hY⟩ := exists_val (n := n) (j := 2 ^ n - 1) (Nat.sub_lt (by positivity) one_pos)
  have h1 : val Y ≤ val (Finset.univ : Finset (Fin n)) :=
    Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  have h2 := adds_blk _ (Finset.univ : Finset (Fin n)) rfl [] 1 adds_nil []
  rw [rk_nil, zero_add, one_mul, List.append_nil] at h2
  refine le_trans (opow_le_opow_right omega0_pos (opow_le_opow_right omega0_pos ?_)) h2
  exact_mod_cast hY ▸ h1

/-- With copying, `ω ^ ω ^ (q * k)` is no bound for `q` states and `k` letters. -/
theorem states_mul_letters_fails :
    ∃ (Q A : Type) (_ : Finite Q) (_ : Finite A) (R : Q → A → Q → List (List A) → Prop)
      (E : Q → Q → Prop) (_ : WellFounded (Step R E)) (c : Q × List (List A)),
      ω ^ ω ^ ((Nat.card Q * Nat.card A : ℕ) : Ordinal) < rk R E c := by
  have hQ : Finite (St 10) := Nat.finite_of_card_ne_zero (by rw [card_states]; norm_num)
  have hA : Finite (Lt 10) := Nat.finite_of_card_ne_zero (by rw [card_letters]; norm_num)
  have key : ∀ a b : ℕ, a < b → ω ^ ω ^ (a : Ordinal) < ω ^ ω ^ (b : Ordinal) := fun a b h =>
    (opow_lt_opow_iff_right one_lt_omega0).2 ((opow_lt_opow_iff_right one_lt_omega0).2
      (by exact_mod_cast h))
  exact ⟨St 10, Lt 10, hQ, hA, Rule, Pop, wf, _, lt_of_lt_of_le
    (key _ _ (by rw [card_states, card_letters]; norm_num)) (le_rank 10)⟩

end LogicUnity.FoothillLevels

