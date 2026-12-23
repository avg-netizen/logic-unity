import LogicUnity.CrossRepo.RoadCrossRootMainMeasMemWord
import Mathlib.Order.WithBot

/-!
# Names of greedy copies

`Greedy col start step ok v`: names s ∈ N with values v s in the order O with a new least element ⊥. From the name s the name of the next
element with the colour c is `step s c`, if there is such an element; `ok s` says that the name s has its meaning in O.

* `Greedy.least`: a word that occurs has a least copy; the value of the name `run w` (the names after all letters of w) is its last
  point, and the names of the beginnings of w give the other points.
* `Greedy.occ`: a word occurs iff its name is defined and `ok`.
* `Greedy.tests`: a computable order of the names is a program that compares the points of least copies. This program does not depend on O.
* `agree_of_tests`: two worlds with a common program agree.
-/

namespace LogicUnity.CrossRepo.MainBench
open Set

set_option autoImplicit false

universe a b

section Run
variable {C N : Type} (step : N → C → Option N)

/-- The name after the word w. -/
def run (s : N) (w : List C) : Option N := w.foldl (fun o c => o.bind fun s => step s c) (some s)

theorem run_nil (s : N) : run step s [] = some s := rfl
theorem run_cons (s : N) (c : C) (w : List C) : run step s (c :: w) = (step s c).bind fun s' => run step s' w := by
  unfold run
  rw [List.foldl_cons]
  cases h : step s c with
  | some s' => simp [h]
  | none =>
    simp only [Option.bind_some, h, Option.bind_none]
    induction w with
    | nil => rfl
    | cons c w ih => simpa using ih

/-- Folds of computable functions are computable. -/
theorem comp_foldl {α β σ : Type} [Primcodable α] [Primcodable β] [Primcodable σ] {f : α → List β} {g : α → σ} {h : σ × β → σ}
    (hf : Computable f) (hg : Computable g) (hh : Computable h) : Computable fun a => (f a).foldl (fun s b => h (s, b)) (g a) := by
  have key (l : List β) (x : σ) (n : ℕ) : (Nat.rec x (fun k (s : σ) => (l[k]?).casesOn s fun b => h (s, b)) n : σ) = (l.take n).foldl (fun s b => h (s, b)) x := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change ((l[n]?).casesOn (Nat.rec x (fun k (s : σ) => (l[k]?).casesOn s fun b => h (s, b)) n) fun b => h (Nat.rec x (fun k (s : σ) => (l[k]?).casesOn s fun b => h (s, b)) n, b) : σ) = _
      rw [ih, List.take_add_one]
      cases l[n]? <;> simp
  have st : Computable₂ fun (a : α) (p : ℕ × σ) => ((((f a)[p.1]?).casesOn p.2 fun b => h (p.2, b)) : σ) :=
    Computable.option_casesOn (Computable.list_getElem?.comp (hf.comp .fst) (Computable.fst.comp .snd)) (Computable.snd.comp .snd)
      (hh.comp ((Computable.snd.comp (Computable.snd.comp .fst)).pair .snd)).to₂
  exact (Computable.nat_rec (Computable.list_length.comp hf) hg st).of_eq fun a => by
    rw [key]; simp

theorem run_comp [Primcodable C] [Primcodable N] {step : N → C → Option N} (h : Computable₂ step) (s : N) : Computable (run step s) :=
  comp_foldl (h := fun q : Option N × C => q.1.bind fun s => step s q.2) .id (.const _)
    (Computable.option_bind .fst (h.comp .snd (Computable.snd.comp .fst)).to₂)

end Run

/-- Names of greedy copies. -/
structure Greedy {C N : Type} {O : Type b} [LinearOrder O] (col : O → C) (step : N → C → Option N) (ok : N → Prop) (v : N → WithBot O) : Prop where
  hit : ∀ s c s', ok s → step s c = some s' → ok s' → ∃ y : O, v s' = y ∧ v s < y ∧ col y = c ∧ ∀ x : O, v s < x → col x = c → y ≤ x
  miss : ∀ s c, ok s → (∀ s', step s c = some s' → ¬ ok s') → ∀ x : O, v s < x → col x ≠ c

namespace Greedy
variable {C N : Type} {O : Type b} [LinearOrder O] {col : O → C} {step : N → C → Option N} {ok : N → Prop} {v : N → WithBot O}
variable (G : Greedy col step ok v)
include G

/-- d is a copy of w above s. -/
def Cop (_ : Greedy col step ok v) (s : N) (w : List C) (d : Fin w.length → O) : Prop := StrictMono d ∧ (∀ i, col (d i) = w.get i) ∧ ∀ i, v s < d i

theorem copy (w : List C) : ∀ s, ok s → (∃ d, G.Cop s w d) → ∃ e, G.Cop s w e ∧ (∀ d, G.Cop s w d → e ≤ d) ∧
    ∀ i : Fin w.length, ∃ s', run step s (w.take (i.val+1)) = some s' ∧ ok s' ∧ v s' = e i := by
  induction w with
  | nil => exact fun s _ _ => ⟨fun i => i.elim0, ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun d _ i => i.elim0, fun i => i.elim0⟩
  | cons c w ih =>
    intro s hs ⟨d, hd⟩
    -- the first letter
    obtain ⟨s', h1, h2⟩ : ∃ s', step s c = some s' ∧ ok s' := by
      by_contra k; push Not at k
      exact G.miss s c hs k (d (0 : Fin (w.length+1))) (hd.2.2 _) (hd.2.1 (0 : Fin (w.length+1)))
    obtain ⟨y, y1, y2, y3, y4⟩ := G.hit s c s' hs h1 h2
    have tl (d : Fin (c :: w).length → O) (hd : G.Cop s (c :: w) d) : y ≤ d (0 : Fin (w.length+1)) ∧ G.Cop s' w fun i => d i.succ := by
      have l := y4 _ (hd.2.2 (0 : Fin (w.length+1))) (hd.2.1 (0 : Fin (w.length+1)))
      refine ⟨l, fun i j k => hd.1 (Fin.succ_lt_succ_iff.mpr k), fun i => hd.2.1 i.succ, fun i => ?_⟩
      rw [y1]; exact WithBot.coe_lt_coe.mpr (l.trans_lt (hd.1 (Fin.succ_pos i)))
    obtain ⟨e, e1, e2, e3⟩ := ih s' h2 ⟨_, (tl d hd).2⟩
    refine ⟨(Fin.cons y e : Fin (w.length+1) → O), ⟨?_, ?_, ?_⟩, fun d hd => ?_, ?_⟩
    · refine Fin.strictMono_iff_lt_succ.mpr ?_ |> fun h => h
      intro i
      rw [Fin.cons_succ]
      revert i
      cases w with
      | nil => exact fun i => i.elim0
      | cons a w =>
        refine Fin.cases ?_ fun i => ?_
        · have := e1.2.2 (0 : Fin (w.length+1)); rw [y1] at this
          exact WithBot.coe_lt_coe.mp this
        · exact e1.1 (Fin.castSucc_lt_succ (i := i))
    · exact Fin.cases y3 e1.2.1
    · refine Fin.cases y2 fun i => ?_
      have := e1.2.2 i; rw [y1] at this
      exact y2.trans this
    · exact Fin.cases (tl d hd).1 (e2 _ (tl d hd).2)
    · refine Fin.cases ⟨s', ?_, h2, y1⟩ fun i => ?_
      · simp [run_cons, h1, run_nil]
      · obtain ⟨t, t1, t2, t3⟩ := e3 i
        refine ⟨t, ?_, t2, t3⟩
        change run step s (c :: w.take (i.val+1)) = _
        rw [run_cons, h1]; exact t1

theorem occ_of (w : List C) : ∀ s, ok s → (∀ n s', run step s (w.take n) = some s' → ok s') → (run step s w).isSome → ∃ d, G.Cop s w d := by
  induction w with
  | nil => exact fun s _ _ _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | cons c w ih =>
    intro s hs h k
    rw [run_cons] at k
    cases h1 : step s c with
    | none => simp [h1] at k
    | some s' =>
      rw [h1] at k
      have h2 : ok s' := h 1 s' (by simp [run_cons, h1, run_nil])
      obtain ⟨y, y1, y2, y3, y4⟩ := G.hit s c s' hs h1 h2
      obtain ⟨e, e1⟩ := ih s' h2 (fun n t ht => h (n+1) t (by rw [List.take_succ_cons, run_cons, h1]; exact ht)) k
      refine ⟨(Fin.cons y e : Fin (w.length+1) → O), ?_, Fin.cases y3 e1.2.1, Fin.cases y2 fun i => ?_⟩
      · refine Fin.strictMono_iff_lt_succ.mpr ?_ |> fun h => h
        intro i
        rw [Fin.cons_succ]
        revert i
        cases w with
        | nil => exact fun i => i.elim0
        | cons a w =>
          refine Fin.cases ?_ fun i => ?_
          · have := e1.2.2 (0 : Fin (w.length+1)); rw [y1] at this
            exact WithBot.coe_lt_coe.mp this
          · exact e1.1 (Fin.castSucc_lt_succ (i := i))
      · have := e1.2.2 i; rw [y1] at this
        exact y2.trans this

end Greedy

section Level
variable {C N : Type} [Primcodable C] {w : CW.{b} C} {step : N → C → Option N} {ok : N → Prop} {v : N → WithBot w.O}

/-- **Least copies**, with names. -/
theorem greedy_least (G : Greedy w.col step ok v) {s : N} (hs : ok s) (hb : v s = ⊥) {p : List C} (h : (words C).Occurs p w) :
    ∃ e : Fin p.length → w.O, (words C).LeastCopy p w e ∧ ∀ i : Fin p.length, ∃ s', run step s (p.take (i.val+1)) = some s' ∧ ok s' ∧ v s' = e i := by
  have ab (d : Fin p.length → w.O) (hd : (words C).Copy p w d) : G.Cop s p d := ⟨hd.1, hd.2, fun i => hb ▸ WithBot.bot_lt_coe _⟩
  obtain ⟨d, hd⟩ := h
  obtain ⟨e, e1, e2, e3⟩ := G.copy p s hs ⟨d, ab d hd⟩
  exact ⟨e, ⟨⟨e1.1, e1.2.1⟩, fun d hd => e2 d (ab d hd)⟩, e3⟩

/-- The program that compares names. -/
def cmp (step : N → C → Option N) (s : N) (le : N × N → Bool) (q : (List C × ℕ) × (List C × ℕ)) : Bool :=
  ((run step s (q.1.1.take (q.1.2+1))).bind fun a => (run step s (q.2.1.take (q.2.2+1))).map fun b => le (a, b)).getD false

theorem cmp_comp [Primcodable N] (h : Computable₂ step) (s : N) {le : N × N → Bool} (hl : Computable le) : Computable (cmp step s le) := by
  have tk : Computable fun q : List C × ℕ => q.1.take (q.2+1) := by
    have : Primrec fun q : List C × ℕ => ((List.range (q.2+1)).filterMap fun k => q.1[k]?) :=
      Primrec.listFilterMap (Primrec.list_range.comp (Primrec.succ.comp .snd)) (Primrec.list_getElem?.comp (Primrec.fst.comp .fst) .snd).to₂
    refine (this.of_eq fun q => ?_).to_comp
    generalize q.2 + 1 = n
    induction n with
    | zero => simp
    | succ n ih => 
      rw [List.range_succ, List.filterMap_append, ih, List.take_add_one]
      refine congrArg _ ?_
      cases h : q.1[n]? <;> simp [h]
  have r := (run_comp h s).comp tk
  refine Computable.option_getD (Computable.option_bind (r.comp .fst) ?_) (.const false)
  exact (Computable.option_map ((r.comp .snd).comp .fst) (hl.comp ((Computable.snd.comp .fst).pair .snd)).to₂).to₂

/-- **Comparison**: the program does not depend on the world. -/
theorem greedy_tests (G : Greedy w.col step ok v) {s : N} (hs : ok s) (hb : v s = ⊥) {le : N × N → Bool}
    (hle : ∀ a b, ok a → ok b → (le (a, b) = true ↔ v a ≤ v b)) : (words C).Tests (cmp step s le) w := by
  intro p q hp hq
  obtain ⟨c, c1, c2⟩ := greedy_least G hs hb hp
  obtain ⟨d, d1, d2⟩ := greedy_least G hs hb hq
  refine ⟨c, d, c1, d1, fun i j => ?_⟩
  obtain ⟨a, a1, a2, a3⟩ := c2 i
  obtain ⟨b, b1, b2, b3⟩ := d2 j
  simp only [cmp, a1, b1, Option.bind_some, Option.map_some, Option.getD_some]
  rw [hle a b a2 b2, a3, b3, WithBot.coe_le_coe]
  exact Iff.rfl

/-- **Occurrence.** -/
theorem greedy_occ (G : Greedy w.col step ok v) {s : N} (hs : ok s) (hb : v s = ⊥) (p : List C) :
    (words C).Occurs p w ↔ (run step s p).isSome ∧ ∀ n s', run step s (p.take n) = some s' → ok s' := by
  constructor
  · intro h
    obtain ⟨e, -, k⟩ := greedy_least G hs hb h
    have k' (n : ℕ) (hn : n ≤ p.length) : ∃ s', run step s (p.take n) = some s' ∧ ok s' := by
      cases n with
      | zero => exact ⟨s, rfl, hs⟩
      | succ n => obtain ⟨s', h1, h2, -⟩ := k ⟨n, hn⟩; exact ⟨s', h1, h2⟩
    have k2 (n : ℕ) : ∃ s', run step s (p.take n) = some s' ∧ ok s' := by
      rcases le_total n p.length with l | l
      · exact k' n l
      · have := k' p.length le_rfl; rwa [List.take_of_length_le le_rfl, ← List.take_of_length_le l] at this
    refine ⟨?_, fun n s' hs' => ?_⟩
    · obtain ⟨s', h, -⟩ := k2 p.length; rw [List.take_length] at h; simp [h]
    · obtain ⟨t, h, ht⟩ := k2 n; rw [hs'] at h; exact Option.some.inj h ▸ ht
  · rintro ⟨h, k⟩
    obtain ⟨d, h1, h2, -⟩ := G.occ_of p s hs k h
    exact ⟨d, h1, h2⟩

end Level

/-- Two worlds with a common program for the comparison of names agree. -/
theorem agree_of_tests {L : Level.{a, b}} {w w' : L.World} {t} (h : L.Tests t w) (h' : L.Tests t w') : L.Agree w w' := by
  intro p q hp hp' hq hq'
  obtain ⟨c, d, h1, h2, k⟩ := h p q hp hq
  obtain ⟨c', d', h1', h2', k'⟩ := h' p q hp' hq'
  exact ⟨c, d, c', d', h1, h2, h1', h2', fun i j => (k i j).symm.trans (k' i j)⟩

end LogicUnity.CrossRepo.MainBench
#print axioms LogicUnity.CrossRepo.MainBench.greedy_tests
#print axioms LogicUnity.CrossRepo.MainBench.greedy_occ
#print axioms LogicUnity.CrossRepo.MainBench.cmp_comp
