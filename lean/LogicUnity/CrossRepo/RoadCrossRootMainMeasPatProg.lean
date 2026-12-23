import LogicUnity.CrossRepo.RoadCrossRootMainMeasPatLow
import LogicUnity.CrossRepo.RoadCrossRootMainMeasMovProg

/-!
# Programs for patterns of points

A pattern is a number n of points and a list of signed facts, coded by natural numbers (`Dat`, `pat`).
* `occurs_iff`, `occurs_primrec`: whether a pattern has a copy along ω, equivalently along every infinite order.
* `occursFin_iff`, `occursFin_primrec`: whether it has a copy along an order with m elements, with m as input.
* `minCopies_iff`, `minCopies_primrec`: the list of the minimal copies along ω.
All three search a finite set of tuples of names that depends only on n (`cand`).
-/

namespace LogicUnity.CrossRepo.MainMeasPat
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (val Nm nf nlt ren)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasMov (pr_all pr_ex pr_all_lt pr_ex_lt pr_imp pr_lt pr_le pr_eq)
open RnKunenCoiterationFodor (Pt pt_zero)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

/-! ### Finite search spaces -/

section
variable {A : Type v}

/-- All lists of length k over L. -/
def words (L : List A) : ℕ → List (List A)
  | 0 => [[]]
  | k+1 => (words L k).flatMap fun w => L.map fun x => x :: w

theorem mem_words {L : List A} : ∀ {k : ℕ} {w : List A}, w ∈ words L k ↔ w.length = k ∧ ∀ x ∈ w, x ∈ L
  | 0, w => by
    simp only [words, List.mem_singleton]
    constructor
    · rintro rfl; exact ⟨rfl, fun _ h => absurd h List.not_mem_nil⟩
    · exact fun h => List.length_eq_zero_iff.mp h.1
  | k+1, w => by
    simp only [words, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨w', hw, x, hx, rfl⟩
      obtain ⟨h1, h2⟩ := mem_words.mp hw
      refine ⟨by simp [h1], fun y hy => ?_⟩
      rcases List.mem_cons.mp hy with rfl | hy
      exacts [hx, h2 y hy]
    · rintro ⟨h1, h2⟩
      cases w with
      | nil => simp at h1
      | cons x w =>
        exact ⟨w, mem_words.mpr ⟨by simpa using h1, fun y hy => h2 y (List.mem_cons_of_mem _ hy)⟩, x, h2 x List.mem_cons_self, rfl⟩

/-- All lists of length at most k over L. -/
def upto (L : List A) (k : ℕ) : List (List A) := (List.range (k+1)).flatMap (words L)

theorem mem_upto {L : List A} {k : ℕ} {w : List A} : w ∈ upto L k ↔ w.length ≤ k ∧ ∀ x ∈ w, x ∈ L := by
  simp only [upto, List.mem_flatMap, List.mem_range, mem_words]
  constructor
  · rintro ⟨j, hj, rfl, h⟩; exact ⟨by omega, h⟩
  · rintro ⟨h1, h2⟩; exact ⟨_, by omega, rfl, h2⟩

variable [Primcodable A]

theorem words_primrec : Primrec₂ (words : List A → ℕ → List (List A)) := by
  have g : Primrec₂ fun (L : List A) (x : ℕ × List (List A)) => x.2.flatMap fun w => L.map fun y => y :: w := by
    refine Primrec.list_flatMap (f := fun z : List A × (ℕ × List (List A)) => z.2.2)
      (g := fun z w => z.1.map fun y => y :: w) (Primrec.snd.comp Primrec.snd) ?_
    refine Primrec.list_map (f := fun z : (List A × (ℕ × List (List A))) × List A => z.1.1)
      (g := fun z y => y :: z.2) (Primrec.fst.comp Primrec.fst) ?_
    exact Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  refine (Primrec.nat_rec (f := fun _ : List A => ([[]] : List (List A))) (Primrec.const _) g).of_eq fun L k => ?_
  induction k with
  | zero => rfl
  | succ k ih => simp only [words, ← ih]

theorem upto_primrec : Primrec₂ (upto : List A → ℕ → List (List A)) := by
  refine Primrec.list_flatMap (f := fun z : List A × ℕ => List.range (z.2 + 1)) (g := fun z k => words z.1 k)
    (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) ?_
  exact words_primrec.comp (Primrec.fst.comp Primrec.fst) Primrec.snd

end

theorem bd_primrec : Primrec fun m : ℕ => bd 5 m := by
  have m2 (c : ℕ) : Primrec fun x : ℕ × ℕ => c * x.2 := Primrec.nat_mul.comp (Primrec.const c) Primrec.snd
  have g : Primrec fun x : ℕ × ℕ => (2 * (5 * x.2) + 1) * x.2 :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (m2 5)) (Primrec.const 1)) Primrec.snd
  refine (Primrec.nat_rec₁ (f := fun _ y : ℕ => (2 * (5 * y) + 1) * y) 1 g).of_eq fun m => ?_
  induction m with
  | zero => rfl
  | succ m ih => simp only [bd, ← ih]

theorem vb_primrec : Primrec vb := by
  have a : Primrec fun n : ℕ => n + 2 := Primrec.nat_add.comp Primrec.id (Primrec.const 2)
  exact bd_primrec.comp (Primrec.nat_mul.comp a (Primrec.nat_mul.comp a a))

theorem rb_primrec : Primrec rb := by
  have s : Primrec fun n : ℕ => n * n := Primrec.nat_mul.comp Primrec.id Primrec.id
  exact Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp s (Primrec.nat_add.comp (Primrec.nat_mul.comp Primrec.id s) Primrec.id))

/-- The terms that are used for n points. -/
def terms (n : ℕ) : List (Nm ℕ) := (List.range (n+1)).flatMap fun b => (List.range (rb n + 1)).map fun j => tm (b, j)

/-- **The search space**: tuples of names. -/
def cand (n : ℕ) : List (List (Tm ℕ)) := words (upto (terms n) (rb n * vb n)) n

theorem tm_primrec : Primrec tm := by
  have b : Primrec fun p : ℕ × ℕ => p.1 := Primrec.fst
  have r : Primrec fun p : ℕ × ℕ => (List.range p.2).map fun _ => 0 :=
    Primrec.list_map (Primrec.list_range.comp Primrec.snd) (Primrec.const 0).to₂
  have o : Primrec fun p : ℕ × ℕ => if p.1 = 0 then none else some (p.1 - 1) :=
    Primrec.ite (pr_eq b (Primrec.const 0)) (Primrec.const none)
      (Primrec.option_some.comp (Primrec.nat_sub.comp b (Primrec.const 1)))
  refine (Primrec.pair o r).of_eq fun p => ?_
  simp [tm, List.map_const']

theorem terms_primrec : Primrec terms := by
  refine Primrec.list_flatMap (f := fun n : ℕ => List.range (n+1)) (g := fun n b => (List.range (rb n + 1)).map fun j => tm (b, j))
    (Primrec.list_range.comp Primrec.succ) ?_
  refine Primrec.list_map (f := fun z : ℕ × ℕ => List.range (rb z.1 + 1)) (g := fun z j => tm (z.2, j))
    (Primrec.list_range.comp (Primrec.succ.comp (rb_primrec.comp Primrec.fst))) ?_
  exact tm_primrec.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)

theorem cand_primrec : Primrec cand :=
  words_primrec.comp (upto_primrec.comp terms_primrec (Primrec.nat_mul.comp rb_primrec vb_primrec)) Primrec.id

/-! ### Patterns as data -/

/-- The code of a fact: kind and three places. -/
abbrev Cd := ℕ × ℕ × ℕ × ℕ

/-- A pattern: the number of points, and signed facts. -/
abbrev Dat := ℕ × List (Cd × Bool)

/-- All places of the code are below n. -/
def In (n : ℕ) (c : Cd) : Prop := c.2.1 < n ∧ c.2.2.1 < n ∧ c.2.2.2 < n

instance (n : ℕ) (c : Cd) : Decidable (In n c) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

/-- The fact of a code: 0 order, 1 sum, 2 closed, otherwise 1. -/
def fact {n : ℕ} (c : Cd) (h : In n c) : Ft n :=
  if c.1 = 0 then .lt ⟨_, h.1⟩ ⟨_, h.2.1⟩ else if c.1 = 1 then .sum ⟨_, h.1⟩ ⟨_, h.2.1⟩ ⟨_, h.2.2⟩
    else if c.1 = 2 then .closed ⟨_, h.1⟩ else .one ⟨_, h.1⟩

/-- The signed facts of a pattern; codes with a place outside are ignored. -/
def pat (D : Dat) : List (Ft D.1 × Bool) := D.2.filterMap fun f => if h : In D.1 f.1 then some (fact f.1 h, f.2) else none

theorem mem_pat {D : Dat} {g : Ft D.1 × Bool} : g ∈ pat D ↔ ∃ f ∈ D.2, ∃ h : In D.1 f.1, g = (fact f.1 h, f.2) := by
  simp only [pat, List.mem_filterMap]
  refine exists_congr fun f => and_congr_right fun _ => ?_
  by_cases h : In D.1 f.1
  · simp only [h, dif_pos, Option.some.injEq, exists_true_left]; exact eq_comm
  · simp [h]

/-- The code of a fact. -/
def code {n : ℕ} : Ft n → Cd
  | .lt a b => (0, a, b, a)
  | .sum a b c => (1, a, b, c)
  | .closed a => (2, a, a, a)
  | .one a => (3, a, a, a)

/-- Every list of signed facts is the list of a pattern. -/
theorem pat_code {n : ℕ} (P : List (Ft n × Bool)) : pat (n, P.map fun f => (code f.1, f.2)) = P := by
  have key (f : Ft n) : ∃ h : In n (code f), fact (code f) h = f := by
    rcases f with ⟨a, b⟩ | ⟨a, b, c⟩ | a | a
    · exact ⟨⟨a.2, b.2, a.2⟩, rfl⟩
    · exact ⟨⟨a.2, b.2, c.2⟩, rfl⟩
    · exact ⟨⟨a.2, a.2, a.2⟩, rfl⟩
    · exact ⟨⟨a.2, a.2, a.2⟩, rfl⟩
  unfold pat
  rw [List.filterMap_map]
  conv_rhs => rw [← List.filterMap_some (l := P)]
  refine List.filterMap_congr fun f _ => ?_
  obtain ⟨h, e⟩ := key f.1
  simp only [Function.comp, h, dif_pos, e]

/-! ### The tests -/

/-- The name of a point. -/
def nmA (v : List (Tm ℕ)) (a : ℕ) : Tm ℕ := v.getD a []

/-- The test of a fact on names. -/
def Test (v : List (Tm ℕ)) (c : Cd) : Prop :=
  if c.1 = 0 then cmp (nmA v c.2.1) (nmA v c.2.2.1) = true
  else if c.1 = 1 then nrm (nmA v c.2.1 ++ nmA v c.2.2.1) = nrm (nmA v c.2.2.2)
  else if c.1 = 2 then (nrm (nmA v c.2.1)).length ≤ 1 ∧ ∀ t ∈ nrm (nmA v c.2.1), t.2 = []
  else nrm (nmA v c.2.1) = [(none, [])]

instance (v : List (Tm ℕ)) (c : Cd) : Decidable (Test v c) := by unfold Test; infer_instance

/-- The test of a pattern. -/
def IsCopy (D : Dat) (v : List (Tm ℕ)) : Prop := ∀ f ∈ D.2, In D.1 f.1 → (Test v f.1 ↔ f.2 = true)

instance (D : Dat) (v : List (Tm ℕ)) : Decidable (IsCopy D v) := by unfold IsCopy; infer_instance

/-- The pattern has a copy along ω, as a program. -/
def Occurs (D : Dat) : Prop := ∃ v ∈ cand D.1, IsCopy D v

instance (D : Dat) : Decidable (Occurs D) := by unfold Occurs; infer_instance

/-- All points lie before seed m. -/
def Before (n m : ℕ) (v : List (Tm ℕ)) : Prop := ∀ a < n, cmp (nmA v a) [(some m, [])] = true

/-- The pattern has a copy along an order with m elements, as a program. -/
def OccursFin (m : ℕ) (D : Dat) : Prop := ∃ v ∈ cand D.1, IsCopy D v ∧ Before D.1 m v

/-- v lies below w, point by point. -/
def Le (n : ℕ) (v w : List (Tm ℕ)) : Prop := ∀ a < n, cmp (nmA w a) (nmA v a) = false

instance (n : ℕ) (v w : List (Tm ℕ)) : Decidable (Le n v w) := by unfold Le; infer_instance

/-- If w is a copy below v, then v is below w. -/
def Stays (D : Dat) (v w : List (Tm ℕ)) : Prop := IsCopy D w → Le D.1 w v → Le D.1 v w

instance (D : Dat) (v w : List (Tm ℕ)) : Decidable (Stays D v w) := by unfold Stays; infer_instance

/-- v is a copy, minimal among those of a list C. -/
def IsLow (C : List (List (Tm ℕ))) (D : Dat) (v : List (Tm ℕ)) : Prop := IsCopy D v ∧ ∀ w ∈ C, Stays D v w

instance (C : List (List (Tm ℕ))) (D : Dat) (v : List (Tm ℕ)) : Decidable (IsLow C D v) :=
  @instDecidableAnd _ _ inferInstance inferInstance

/-- The minimal copies in a list. -/
def minIn (C : List (List (Tm ℕ))) (D : Dat) : List (List (Tm ℕ)) := C.filter fun v => decide (IsLow C D v)

/-- **The list of the minimal copies along ω.** -/
def minCopies (D : Dat) : List (List (Tm ℕ)) := minIn (cand D.1) D

/-! ### They are right -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {n : ℕ}

/-- The points of a tuple of names. -/
noncomputable def pts (n : ℕ) (v : List (Tm ℕ)) (a : Fin n) : (plus r h).Iter ℕ := pt r h (nmA v a)

theorem closed_name {I : Type v} [LinearOrder I] (L : Tm I) : Closed r h (pt r h L) ↔ (nrm L).length ≤ 1 ∧ ∀ t ∈ nrm L, t.2 = [] := by
  constructor
  · intro c
    rcases closed_cases r h c with e | ⟨o, e⟩
    · rw [(pt_eq_iff r h _ _).mp e]; exact ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩
    · rw [(pt_eq_iff r h _ _).mp e]
      exact ⟨le_rfl, fun t ht => by rw [show t = (o, []) from List.mem_singleton.mp ht]⟩
  · rintro ⟨h1, h2⟩
    rw [(pt_eq_iff r h L (nrm L)).mpr (nrm_idem L).symm]
    generalize nrm L = N at h1 h2
    match N, h1, h2 with
    | [], _, _ => exact closed_zero r h
    | [(o, l)], _, h2 =>
      have : l = [] := h2 _ List.mem_cons_self
      subst this
      exact closed_base r h o

theorem test_iff (v : List (Tm ℕ)) {c : Cd} (hc : In n c) : Test v c ↔ holds r h (pts r h n v) (fact c hc) := by
  unfold Test fact
  split_ifs
  · exact cmp_iff r h _ _
  · change _ ↔ iadd r h (pt r h _) (pt r h _) = pt r h _
    rw [iadd_pt, pt_eq_iff]
  · exact (closed_name r h _).symm
  · exact (pt_eq_iff r h _ [(none, [])]).symm

theorem isCopy_iff (D : Dat) (v : List (Tm ℕ)) : IsCopy D v ↔ Copy r h (pat D) (pts r h D.1 v) := by
  constructor
  · intro H g hg
    obtain ⟨f, hf, hi, rfl⟩ := mem_pat.mp hg
    exact (test_iff r h v hi).symm.trans (H f hf hi)
  · intro H f hf hi
    exact (test_iff r h v hi).trans (H _ (mem_pat.mpr ⟨f, hf, hi, rfl⟩))

/-- Low tables are in the search space. -/
theorem low_cand {G : List ((ℕ × ℕ) × (Fin n → ℕ))} (low : Low n G) : ∃ v ∈ cand n, pts r h n v = ptT r h (tabOf G) := by
  refine ⟨List.ofFn fun a => nmT (tabOf G) a, mem_words.mpr ⟨List.length_ofFn, fun w hw => ?_⟩, ?_⟩
  · obtain ⟨a, rfl⟩ := List.mem_ofFn.mp hw
    refine mem_upto.mpr ⟨?_, fun t ht => ?_⟩
    · have : ∀ G : List ((ℕ × ℕ) × (Fin n → ℕ)), (∀ y ∈ G, y.2 a ≤ vb n) → (nmT (tabOf G) a).length ≤ G.length * vb n := by
        intro G
        induction G with
        | nil => intro _; simp [nmT, tabOf]
        | cons y G ih =>
          intro H
          have := ih fun z hz => H z (List.mem_cons_of_mem _ hz)
          have e : nmT (tabOf (y :: G)) a = List.replicate (y.2 a) (tm y.1) ++ nmT (tabOf G) a := by
            simp only [nmT, tabOf, List.map_cons, List.flatMap_cons]
          rw [e, List.length_append, List.length_replicate, List.length_cons, Nat.add_mul]
          have := H y List.mem_cons_self
          omega
      exact (this G fun y hy => (low.2 y hy).2.2 a).trans (Nat.mul_le_mul_right _ low.1)
    · obtain ⟨x, hx, rfl, -⟩ := mem_nmT ht
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
      obtain ⟨h1, h2, -⟩ := low.2 y hy
      exact List.mem_flatMap.mpr ⟨y.1.1, List.mem_range.mpr (by omega), List.mem_map.mpr ⟨y.1.2, List.mem_range.mpr (by omega), rfl⟩⟩
  · funext a
    simp [pts, nmA, ptT, List.getD_eq_getElem?_getD]

/-- Below every tuple along ω there is a tuple of the search space with the same facts. -/
theorem press_cand (x : Fin n → (plus r h).Iter ℕ) : ∃ v ∈ cand n, Same r h r h x (pts r h n v) ∧ ∀ a, pts r h n v a ≤ x a := by
  obtain ⟨G, low, -, s, le⟩ := press r h x
  obtain ⟨v, hv, e⟩ := low_cand r h low
  exact ⟨v, hv, e ▸ s, e ▸ le⟩

/-- **The test for a copy along ω is right.** -/
theorem occurs_iff (D : Dat) : Occurs D ↔ ∃ x : Fin D.1 → (plus r h).Iter ℕ, Copy r h (pat D) x := by
  constructor
  · rintro ⟨v, -, H⟩; exact ⟨_, (isCopy_iff r h D v).mp H⟩
  · rintro ⟨x, H⟩
    obtain ⟨v, hv, s, -⟩ := press_cand r h x
    exact ⟨v, hv, (isCopy_iff r h D v).mpr (copy_fact r h _ _ _ s H)⟩

theorem copy_same {θ' : Cardinal.{u}} {r' : θ'.IsRegular} {h' : ℵ₀ < θ'} {I J : Type*} [LinearOrder I] [LinearOrder J]
    {P : List (Ft n × Bool)} {x : Fin n → (plus r h).Iter I} {y : Fin n → (plus r' h').Iter J} (s : Same r h r' h' x y)
    (H : Copy r h P x) : Copy r' h' P y := fun f hf => (s f.1).symm.trans (H f hf)

/-- **The same test is right for every infinite order.** -/
theorem occurs_iff_infinite {J : Type v} [LinearOrder J] [Infinite J] (D : Dat) :
    Occurs D ↔ ∃ x : Fin D.1 → (plus r h).Iter J, Copy r h (pat D) x := by
  rw [occurs_iff r h]
  constructor
  · rintro ⟨x, H⟩
    obtain ⟨y, s⟩ := same_infinite r h r h (J := J) x
    exact ⟨y, copy_same r h s H⟩
  · rintro ⟨x, H⟩
    obtain ⟨y, s⟩ := same_infinite r h r h (J := ℕ) x
    exact ⟨y, copy_same r h s H⟩

theorem le_iff (v w : List (Tm ℕ)) : Le n v w ↔ ∀ a, pts r h n v a ≤ pts r h n w a := by
  have key (a : ℕ) : cmp (nmA w a) (nmA v a) = false ↔ pt r h (nmA v a) ≤ pt r h (nmA w a) := by
    rw [← Bool.not_eq_true, cmp_iff r h, not_lt]
  exact ⟨fun H a => (key a).mp (H a a.2), fun H a ha => (key a).mpr (H ⟨a, ha⟩)⟩

/-- **The list of minimal copies is right.** -/
theorem minCopies_iff (D : Dat) (x : Fin D.1 → (plus r h).Iter ℕ) :
    IsMin r h (Copy r h (pat D)) x ↔ ∃ v ∈ minCopies D, x = pts r h D.1 v := by
  have F := copy_fact (I := ℕ) r h (pat D)
  constructor
  · intro m
    obtain ⟨v, hv, s, le⟩ := press_cand r h x
    have e := m.2 _ (F _ _ s m.1) le
    refine ⟨v, List.mem_filter.mpr ⟨hv, decide_eq_true ⟨(isCopy_iff r h D v).mpr (F _ _ s m.1), fun w _ hw l => ?_⟩⟩, e.symm⟩
    rw [le_iff r h] at l ⊢
    rw [e] at l ⊢
    rw [m.2 _ ((isCopy_iff r h D w).mp hw) l]
    exact fun _ => le_rfl
  · rintro ⟨v, hv, rfl⟩
    obtain ⟨-, hv⟩ := List.mem_filter.mp hv
    obtain ⟨c, H⟩ := of_decide_eq_true hv
    refine ⟨(isCopy_iff r h D v).mp c, fun y hy l => ?_⟩
    obtain ⟨w, hw, s, le⟩ := press_cand r h y
    have := (le_iff r h v w).mp (H w hw ((isCopy_iff r h D w).mpr (F _ _ s hy))
      ((le_iff r h w v).mpr fun a => (le a).trans (l a)))
    exact funext fun a => le_antisymm (l a) ((this a).trans (le a))

/-! ### Finite orders -/

theorem term_le_ev {I : Type v} (s : I → Pt θ) {t : Nm I} : ∀ {L : Tm I}, t ∈ L → term s t ≤ ev s L
  | [], ht => absurd ht List.not_mem_nil
  | x :: L, ht => by
    rcases List.mem_cons.mp ht with rfl | ht
    · exact le_self_add
    · exact (term_le_ev s ht).trans le_add_self

/-- A point lies before seed m iff its name uses only seeds before m. -/
theorem before_iff (L : Tm ℕ) (m : ℕ) :
    pt r h L < pt r h [(some m, [])] ↔ ∀ t ∈ L, ∀ i, t.1 = some i → i < m := by
  let F := supp (L ++ [((some m, []) : Nm ℕ)])
  obtain ⟨s, g⟩ := fine_nonempty r h F
  have o1 : ∀ t ∈ L, Over F t := fun t ht => over_supp _ (List.mem_append_left _ ht)
  have o2 : ∀ t ∈ [((some m, []) : Nm ℕ)], Over F t := fun t ht => over_supp _ (List.mem_append_right _ ht)
  have mF : m ∈ F := o2 _ List.mem_cons_self m rfl
  have gm := (g.1 m mF).1
  have em : ev s [((some m, []) : Nm ℕ)] = ω ^ (s m : Ordinal.{u}) := by
    rw [gm]; simp [ev, term, val]
  rw [lt_at r h g o1 o2, em]
  constructor
  · intro l t ht i hi
    by_contra c
    have iF := o1 t ht i hi
    have a : (s m : Ordinal.{u}) ≤ s i := by
      rcases (not_lt.mp c).eq_or_lt with e | e
      · rw [e]
      · exact (Subtype.coe_lt_coe.mpr (g.2 m mF i iF e)).le
    have b := term_le_ev s ht
    obtain ⟨o, k⟩ := t
    obtain rfl : o = some i := hi
    have d : (s i : Ordinal.{u}) ≤ term s ((some i, k) : Nm ℕ) := Ordinal.le_mul_left _ (pw_pos _)
    exact absurd l (not_lt.mpr (gm.le.trans (a.trans (d.trans b))))
  · intro H
    rw [ev_sm h g o1]
    refine sm_lt (ex_right h g) fun t ht => ?_
    have := (ex_right h g t (some m, []) (o1 t ht) (o2 _ List.mem_cons_self)).mp (by
      obtain ⟨_ | i, k⟩ := t
      · rfl
      · have := H _ ht i rfl
        simp [nlt, this])
    simpa [ex, val] using this

/-- A shift of the seeds keeps the facts. -/
theorem same_ext {I J : Type v} [LinearOrder I] [LinearOrder J] {σ : I → J} (hσ : StrictMono σ) (x : Fin n → (plus r h).Iter I) :
    Same r h r h x fun a => (plus r h).ext hσ (x a) := by
  obtain ⟨T, t, rfl⟩ := exists_table r h x
  have := (same_ren r h r h t σ fun i _ j _ l => hσ l).2
  convert this using 2
  rw [ptT, ptT, ext_name]
  congr 1
  simp only [nmT, List.map_flatMap, List.flatMap_map, List.map_replicate]

theorem pull {m : ℕ} : ∀ L : Tm ℕ, (∀ t ∈ L, ∀ i, t.1 = some i → i < m) → ∃ L' : Tm (Fin m), L'.map (ren Fin.val) = L
  | [], _ => ⟨[], rfl⟩
  | (o, k) :: L, H => by
    obtain ⟨L', e⟩ := pull L fun t ht => H t (List.mem_cons_of_mem _ ht)
    cases o with
    | none => exact ⟨(none, k) :: L', by rw [List.map_cons, e]; rfl⟩
    | some i => exact ⟨(some ⟨i, H _ List.mem_cons_self i rfl⟩, k) :: L', by rw [List.map_cons, e]; rfl⟩

/-- **The test for a copy along an order with m elements is right.** -/
theorem occursFin_iff (m : ℕ) (D : Dat) : OccursFin m D ↔ ∃ x : Fin D.1 → (plus r h).Iter (Fin m), Copy r h (pat D) x := by
  have hσ : StrictMono (Fin.val : Fin m → ℕ) := fun _ _ l => l
  constructor
  · rintro ⟨v, -, H, b⟩
    have ex (a : Fin D.1) : ∃ q : (plus r h).Iter (Fin m), (plus r h).ext hσ q = pts r h D.1 v a := by
      have l := (cmp_iff r h _ _).mp (b a a.2)
      rw [(pt_eq_iff r h (nmA v a) (nrm (nmA v a))).mpr (nrm_idem _).symm,
        before_iff r h _ m] at l
      obtain ⟨L', e⟩ := pull _ l
      refine ⟨pt r h L', ?_⟩
      rw [ext_name, e]
      exact (pt_eq_iff r h _ _).mpr (nrm_idem _)
    choose q hq using ex
    refine ⟨q, copy_same r h (r' := r) (h' := h) ?_ ((isCopy_iff r h D v).mp H)⟩
    have s := same_ext r h hσ q
    rw [show (fun a => (plus r h).ext hσ (q a)) = pts r h D.1 v from funext hq] at s
    exact fun f => (s f).symm
  · rintro ⟨x, H⟩
    have s := same_ext r h hσ x
    obtain ⟨v, hv, s', le⟩ := press_cand r h fun a => (plus r h).ext hσ (x a)
    refine ⟨v, hv, (isCopy_iff r h D v).mpr (copy_same r h (r' := r) (h' := h) (s.trans s') H), fun a ha => ?_⟩
    rw [cmp_iff r h]
    refine (le ⟨a, ha⟩).trans_lt ?_
    obtain ⟨L, e⟩ := all_named r h (x ⟨a, ha⟩)
    rw [← e, ext_name, before_iff r h _ m]
    intro t ht i hi
    obtain ⟨⟨o, k⟩, -, rfl⟩ := List.mem_map.mp ht
    cases o with
    | none => exact absurd hi (by simp [ren])
    | some j => rw [← Option.some.inj hi]; exact j.2

end

/-! ### They are primitive recursive -/

section
variable {α : Type*} [Primcodable α]

theorem nmA_primrec {v : α → List (Tm ℕ)} {a : α → ℕ} (hv : Primrec v) (ha : Primrec a) : Primrec fun x => nmA (v x) (a x) :=
  (Primrec.list_getD ([] : Tm ℕ)).comp hv ha

theorem cmp_pr : Primrec₂ (cmp : Tm ℕ → Tm ℕ → Bool) := cmp_primrec Primrec.nat_lt

theorem nrm_pr : Primrec (nrm : Tm ℕ → Tm ℕ) := nrm_primrec Primrec.nat_lt

theorem pr_iff {p q : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) : PrimrecPred fun a => (p a ↔ q a) :=
  ((pr_imp hp hq).and (pr_imp hq hp)).of_eq fun _ => iff_def.symm

theorem pr_if {p q s : α → Prop} (hp : PrimrecPred p) (hq : PrimrecPred q) (hs : PrimrecPred s) [DecidablePred p] :
    PrimrecPred fun a => if p a then q a else s a :=
  ((pr_imp hp hq).and (pr_imp hp.not hs)).of_eq fun a => by by_cases h : p a <;> simp [h]

theorem test_primrec : PrimrecRel Test := by
  have v : Primrec fun x : List (Tm ℕ) × Cd => x.1 := Primrec.fst
  have k : Primrec fun x : List (Tm ℕ) × Cd => x.2.1 := Primrec.fst.comp Primrec.snd
  have a : Primrec fun x : List (Tm ℕ) × Cd => x.2.2.1 := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have b : Primrec fun x : List (Tm ℕ) × Cd => x.2.2.2.1 := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have c : Primrec fun x : List (Tm ℕ) × Cd => x.2.2.2.2 := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have na := nmA_primrec v a
  have nb := nmA_primrec v b
  have nc := nmA_primrec v c
  have t0 : PrimrecPred fun x : List (Tm ℕ) × Cd => cmp (nmA x.1 x.2.2.1) (nmA x.1 x.2.2.2.1) = true :=
    Primrec.eq.comp (cmp_pr.comp na nb) (Primrec.const true)
  have t1 : PrimrecPred fun x : List (Tm ℕ) × Cd => nrm (nmA x.1 x.2.2.1 ++ nmA x.1 x.2.2.2.1) = nrm (nmA x.1 x.2.2.2.2) :=
    Primrec.eq.comp (nrm_pr.comp (Primrec.list_append.comp na nb)) (nrm_pr.comp nc)
  have t2 : PrimrecPred fun x : List (Tm ℕ) × Cd => (nrm (nmA x.1 x.2.2.1)).length ≤ 1 ∧ ∀ t ∈ nrm (nmA x.1 x.2.2.1), t.2 = [] :=
    (pr_le (Primrec.list_length.comp (nrm_pr.comp na)) (Primrec.const 1)).and
      (pr_all (P := fun _ (t : Nm ℕ) => t.2 = []) (nrm_pr.comp na) (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))
  have t3 : PrimrecPred fun x : List (Tm ℕ) × Cd => nrm (nmA x.1 x.2.2.1) = [(none, [])] :=
    Primrec.eq.comp (nrm_pr.comp na) (Primrec.const _)
  exact pr_if (pr_eq k (Primrec.const 0)) t0 (pr_if (pr_eq k (Primrec.const 1)) t1 (pr_if (pr_eq k (Primrec.const 2)) t2 t3))

theorem isCopy_primrec : PrimrecRel IsCopy := by
  have n : Primrec fun x : (Dat × List (Tm ℕ)) × (Cd × Bool) => x.1.1.1 := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have v : Primrec fun x : (Dat × List (Tm ℕ)) × (Cd × Bool) => x.1.2 := Primrec.snd.comp Primrec.fst
  have c : Primrec fun x : (Dat × List (Tm ℕ)) × (Cd × Bool) => x.2.1 := Primrec.fst.comp Primrec.snd
  have b : Primrec fun x : (Dat × List (Tm ℕ)) × (Cd × Bool) => x.2.2 := Primrec.snd.comp Primrec.snd
  have c1 := Primrec.snd.comp c
  have c2 := Primrec.snd.comp c1
  have i : PrimrecPred fun x : (Dat × List (Tm ℕ)) × (Cd × Bool) => In x.1.1.1 x.2.1 :=
    (pr_lt (Primrec.fst.comp c1) n).and ((pr_lt (Primrec.fst.comp c2) n).and (pr_lt (Primrec.snd.comp c2) n))
  exact pr_all (P := fun (x : Dat × List (Tm ℕ)) f => In x.1.1 f.1 → (Test x.2 f.1 ↔ f.2 = true))
    (Primrec.snd.comp Primrec.fst) (pr_imp i (pr_iff (test_primrec.comp v c) (Primrec.eq.comp b (Primrec.const true))))

/-- **Occurrence along ω is primitive recursive.** -/
theorem occurs_primrec : PrimrecPred Occurs :=
  pr_ex (P := fun D v => IsCopy D v) (cand_primrec.comp Primrec.fst) isCopy_primrec

/-- **Occurrence along an order with m elements is primitive recursive**, in m and the pattern. -/
theorem occursFin_primrec : PrimrecRel OccursFin := by
  have D : Primrec fun x : (ℕ × Dat) × List (Tm ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  have b : PrimrecPred fun x : (ℕ × Dat) × List (Tm ℕ) => Before x.1.2.1 x.1.1 x.2 := by
    refine pr_all_lt (P := fun (x : (ℕ × Dat) × List (Tm ℕ)) a => cmp (nmA x.2 a) [(some x.1.1, [])] = true) (Primrec.fst.comp D) ?_
    refine Primrec.eq.comp (cmp_pr.comp (nmA_primrec (Primrec.snd.comp Primrec.fst) Primrec.snd) ?_) (Primrec.const true)
    exact Primrec.list_cons.comp (Primrec.pair (Primrec.option_some.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
      (Primrec.const [])) (Primrec.const [])
  exact pr_ex (P := fun (x : ℕ × Dat) v => IsCopy x.2 v ∧ Before x.2.1 x.1 v) (cand_primrec.comp (Primrec.fst.comp Primrec.snd))
    ((isCopy_primrec.comp D Primrec.snd).and b)

theorem le_primrec {n : α → ℕ} {v w : α → List (Tm ℕ)} (hn : Primrec n) (hv : Primrec v) (hw : Primrec w) :
    PrimrecPred fun a => Le (n a) (v a) (w a) :=
  pr_all_lt (P := fun x a => cmp (nmA (w x) a) (nmA (v x) a) = false) hn
    (Primrec.eq.comp (cmp_pr.comp (nmA_primrec (hw.comp Primrec.fst) Primrec.snd) (nmA_primrec (hv.comp Primrec.fst) Primrec.snd))
      (Primrec.const false))

/-- **The list of the minimal copies along ω is a primitive recursive function of the pattern.** -/
theorem minCopies_primrec : Primrec minCopies := by
  have D : Primrec fun x : (List (Tm ℕ) × Dat) × List (Tm ℕ) => x.1.2 := Primrec.snd.comp Primrec.fst
  have v : Primrec fun x : (List (Tm ℕ) × Dat) × List (Tm ℕ) => x.1.1 := Primrec.fst.comp Primrec.fst
  have w : Primrec fun x : (List (Tm ℕ) × Dat) × List (Tm ℕ) => x.2 := Primrec.snd
  have s : PrimrecPred fun x : (List (Tm ℕ) × Dat) × List (Tm ℕ) => Stays x.1.2 x.1.1 x.2 :=
    pr_imp (isCopy_primrec.comp D w) (pr_imp (le_primrec (Primrec.fst.comp D) w v) (le_primrec (Primrec.fst.comp D) v w))
  have c : Primrec fun D : Dat => cand D.1 := cand_primrec.comp Primrec.fst
  have R : PrimrecRel fun (v : List (Tm ℕ)) (D : Dat) => IsLow (cand D.1) D v :=
    (isCopy_primrec.comp Primrec.snd Primrec.fst).and
      (pr_all (P := fun (x : List (Tm ℕ) × Dat) w => Stays x.2 x.1 w) (c.comp Primrec.snd) s)
  exact R.listFilter.comp c Primrec.id

end

end LogicUnity.CrossRepo.MainMeasPat
