import MeasColGreedy
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Sort

/-!
# Limit ordinals and points: names in closed form

`Has I m`: the linear order I has m elements. `Nth I j i`: exactly j elements are below i. `Good I`: if I has more than j elements, it has a
j-th element; so I is finite, or it begins with a copy of ω (`good_wo`: every well-order is good).

`Grid L P sc nl`: a linear order with "limits" L and "points" P, the next element sc x and the next limit nl x, also for x = ⊥ (then the
least element and the least limit), such that points are limits and the next limit of an element below a point is below this point.

Names are triples (j, a, b): the b-th next element of the a-th next limit of the j-th point; for j = 0 of ⊥. `grid_greedy`: they
name greedy copies. So the point with number i in the least copy of w has the name (number of points, number of limits after the last
point, number of non-limits after the last limit or point) in the first i + 1 letters. `leT`: names are compared lexicographically.
-/

namespace LogicUnity.CrossRepo.MainBench
open Set

set_option autoImplicit false

universe u v b

/-! ### Index orders -/

section Index
variable (I : Type u) [LinearOrder I]

/-- I has at least m elements. -/
def Has (m : ℕ) : Prop := ∃ f : Fin m → I, StrictMono f
variable {I} in
/-- Exactly j elements are below i. -/
def Nth (j : ℕ) (i : I) : Prop := (Iio i).Finite ∧ (Iio i).ncard = j
/-- If I has more than j elements, there is a j-th element. -/
def Good : Prop := ∀ j, Has I (j+1) → ∃ i : I, Nth j i

variable {I}

theorem Has.mono {m n : ℕ} (h : Has I n) (l : m ≤ n) : Has I m := by
  obtain ⟨f, hf⟩ := h; exact ⟨f ∘ Fin.castLE l, hf.comp (Fin.strictMono_castLE l)⟩
theorem has_zero : Has I 0 := ⟨fun i => i.elim0, fun i => i.elim0⟩

theorem has_of_finset (F : Finset I) : Has I F.card := ⟨F.orderEmbOfFin rfl, (F.orderEmbOfFin rfl).strictMono⟩
theorem has_iff {m : ℕ} : Has I m ↔ ∃ f : Fin m → I, Function.Injective f := by
  classical
  refine ⟨fun ⟨f, h⟩ => ⟨f, h.injective⟩, fun ⟨f, h⟩ => ?_⟩
  have := has_of_finset (Finset.univ.image f)
  rwa [Finset.card_image_of_injective _ h, Finset.card_univ, Fintype.card_fin] at this

theorem Nth.lt {j k : ℕ} {i i' : I} (h : Nth j i) (h' : Nth k i') (l : i < i') : j < k := by
  rw [← h.2, ← h'.2]
  exact Set.ncard_lt_ncard ⟨Iio_subset_Iio l.le, fun s => lt_irrefl _ (s (show i ∈ Iio i' from l))⟩ h'.1

theorem Nth.lt_iff {j k : ℕ} {i i' : I} (h : Nth j i) (h' : Nth k i') : j < k ↔ i < i' := by
  refine ⟨fun l => ?_, h.lt h'⟩
  rcases lt_trichotomy i i' with k1 | k1 | k1
  · exact k1
  · subst k1; have := h.2.symm.trans h'.2; omega
  · have := h'.lt h k1; omega

theorem Nth.unique {j : ℕ} {i i' : I} (h : Nth j i) (h' : Nth j i') : i = i' := by
  rcases lt_trichotomy i i' with k1 | k1 | k1
  · exact absurd (h.lt h' k1) (lt_irrefl _)
  · exact k1
  · exact absurd (h'.lt h k1) (lt_irrefl _)

/-- Above the j-th element x there is place for one more. -/
theorem Nth.has_next {j : ℕ} {i x : I} (h : Nth j i) (l : i < x) : Has I (j+2) := by
  classical
  have h1 : i ∉ h.1.toFinset := by simp
  have h2 : x ∉ insert i h.1.toFinset := by simp [l.ne', l.le]
  have := has_of_finset (insert x (insert i h.1.toFinset))
  rwa [Finset.card_insert_of_notMem h2, Finset.card_insert_of_notMem h1, ← Set.ncard_eq_toFinset_card _ h.1, h.2] at this

theorem Nth.le_next {j : ℕ} {i i' x : I} (h : Nth j i) (h' : Nth (j+1) i') (l : i < x) : i' ≤ x := by
  by_contra k
  have k := not_le.mp k
  have hx : Nth (Iio x).ncard x := ⟨h'.1.subset (Iio_subset_Iio k.le), rfl⟩
  have := h.lt hx l; have := hx.lt h' k; omega

theorem Nth.zero_le {i x : I} (h : Nth 0 i) : i ≤ x := by
  by_contra k
  have := (Set.ncard_eq_zero h.1).mp h.2
  exact absurd (show x ∈ Iio i from not_le.mp k) (this ▸ notMem_empty x)

/-- Well-orders are good. -/
theorem good_wo [wf : WellFoundedLT I] : Good I := by
  intro j
  induction j with
  | zero =>
    rintro ⟨f, -⟩
    have hT : (univ : Set I).Nonempty := ⟨f 0, trivial⟩
    have : Iio (wf.wf.min univ hT) = ∅ := Set.eq_empty_of_forall_notMem fun x hx => wf.wf.not_lt_min univ (mem_univ x) hx
    exact ⟨_, by rw [this]; exact Set.finite_empty, by rw [this]; exact Set.ncard_empty _⟩
  | succ j ih =>
    intro h
    obtain ⟨i, hi⟩ := ih (h.mono (by omega))
    have hT : (Ioi i).Nonempty := by
      by_contra e
      have e := Set.not_nonempty_iff_eq_empty.mp e
      obtain ⟨f, hf⟩ := h
      -- all of f is in Iic i
      have : (Finset.univ.image f).card ≤ (insert i (Iio i)).ncard := by
        rw [← Set.ncard_coe_finset]
        refine Set.ncard_le_ncard (fun x hx => ?_) (hi.1.insert i)
        rcases lt_trichotomy x i with l | l | l
        · exact .inr l
        · exact .inl l
        · exact absurd (show x ∈ Ioi i from l) (e ▸ notMem_empty x)
      rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin, Set.ncard_insert_of_notMem (by simp) hi.1, hi.2] at this
      omega
    have e : Iio (wf.wf.min _ hT) = insert i (Iio i) := by
      ext x
      constructor
      · intro hx
        rcases lt_trichotomy x i with l | l | l
        · exact .inr l
        · exact .inl l
        · exact absurd hx (wf.wf.not_lt_min _ l)
      · have := wf.wf.min_mem _ hT
        rintro (rfl | l)
        · exact this
        · exact lt_trans l this
    exact ⟨_, by rw [e]; exact hi.1.insert i, by rw [e, Set.ncard_insert_of_notMem (by simp) hi.1, hi.2]⟩

end Index

/-! ### The names -/

/-- Limits and points in a linear order. -/
structure Grid {O : Type b} [LinearOrder O] (L P : O → Prop) (sc nl : WithBot O → O) : Prop where
  sc1 : ∀ x, x < sc x
  sc2 : ∀ (x : WithBot O) (y : O), x < y → sc x ≤ y
  sc3 : ∀ x, ¬ L (sc x)
  nl1 : ∀ x, x < nl x
  nl2 : ∀ (x : WithBot O) (y : O), x < y → L y → nl x ≤ y
  nl3 : ∀ x, L (nl x)
  pL : ∀ y, P y → L y
  pnl : ∀ (x : WithBot O) (y : O), P y → x < y → nl x < y

open Classical in
/-- The j-th point; ⊥ for j = 0. -/
noncomputable def ptN {O : Type b} {I : Type u} [LinearOrder I] (pt : I → O) : ℕ → WithBot O
  | 0 => ⊥
  | j+1 => if h : ∃ i : I, Nth j i then (pt h.choose : WithBot O) else ⊥

section Points
variable {O : Type b} [LinearOrder O] {I : Type u} [LinearOrder I] {pt : I → O} (hp : StrictMono pt) (g : Good I)

omit [LinearOrder O] in
theorem ptN_eq {j : ℕ} {i : I} (h : Nth j i) : ptN pt (j+1) = pt i := by
  have e : ∃ i : I, Nth j i := ⟨i, h⟩
  rw [ptN, dif_pos e, e.choose_spec.unique h]

include hp g in
theorem ptN_lt {j : ℕ} {i : I} (h : Nth j i) (hj : Has I j) : ptN pt j < pt i := by
  cases j with
  | zero => exact WithBot.bot_lt_coe _
  | succ j =>
    obtain ⟨i0, h0⟩ := g j hj
    rw [ptN_eq h0]
    exact WithBot.coe_lt_coe.mpr (hp ((h0.lt_iff h).mp j.lt_succ_self))

include hp g in
/-- The next point. -/
theorem ptN_next {j : ℕ} (hj : Has I j) {x : I} (l : ptN pt j < pt x) : ∃ i, Nth j i ∧ i ≤ x ∧ Has I (j+1) := by
  cases j with
  | zero =>
    have h : Has I 1 := ⟨fun _ => x, fun a b l => absurd l (by omega)⟩
    obtain ⟨i, hi⟩ := g 0 h
    exact ⟨i, hi, hi.zero_le, h⟩
  | succ j =>
    obtain ⟨i0, h0⟩ := g j hj
    rw [ptN_eq h0, WithBot.coe_lt_coe, hp.lt_iff_lt] at l
    have h := h0.has_next l
    obtain ⟨i, hi⟩ := g (j+1) h
    exact ⟨i, hi, h0.le_next hi l, h⟩

include hp g in
theorem ptN_mono {j k : ℕ} (l : j < k) (hk : Has I k) : ∃ i, Nth j i ∧ (pt i : WithBot O) ≤ ptN pt k := by
  obtain ⟨i, hi⟩ := g j (hk.mono l)
  obtain ⟨k, rfl⟩ : ∃ k', k = k'+1 := ⟨k-1, by omega⟩
  obtain ⟨i', hi'⟩ := g k hk
  refine ⟨i, hi, ?_⟩
  rw [ptN_eq hi', WithBot.coe_le_coe, hp.le_iff_le]
  rcases Nat.lt_succ_iff_lt_or_eq.mp l with h | rfl
  · exact ((hi.lt_iff hi').mp h).le
  · exact (hi.unique hi').le
end Points

/-- Lexicographic order. -/
def leT (q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)) : Bool :=
  decide (q.1.1 < q.2.1 ∨ q.1.1 = q.2.1 ∧ (q.1.2.1 < q.2.2.1 ∨ q.1.2.1 = q.2.2.1 ∧ q.1.2.2 ≤ q.2.2.2))

theorem leT_comp : Computable leT := by
  have a : Primrec fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.1.1 := Primrec.fst.comp .fst
  have a' : Primrec fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.2.1 := Primrec.fst.comp .snd
  have b : Primrec fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.1.2.1 := Primrec.fst.comp (Primrec.snd.comp .fst)
  have b' : Primrec fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.2.2.1 := Primrec.fst.comp (Primrec.snd.comp .snd)
  have c : Primrec fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.1.2.2 := Primrec.snd.comp (Primrec.snd.comp .fst)
  have c' : Primrec fun q : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => q.2.2.2 := Primrec.snd.comp (Primrec.snd.comp .snd)
  have := (Primrec.nat_lt.comp a a').or ((Primrec.eq.comp a a').and ((Primrec.nat_lt.comp b b').or ((Primrec.eq.comp b b').and (Primrec.nat_le.comp c c'))))
  obtain ⟨_, h⟩ := this
  exact (h.to_comp).of_eq fun q => by simp only [leT]; congr

/-- The next name: colours are (limit?, point?). -/
def stepT (s : ℕ × ℕ × ℕ) (c : Bool × Bool) : Option (ℕ × ℕ × ℕ) :=
  bif c.2 then (bif c.1 then some (s.1+1, 0, 0) else none) else (bif c.1 then some (s.1, s.2.1+1, 0) else some (s.1, s.2.1, s.2.2+1))

theorem stepT_comp : Computable₂ stepT := by
  have c1 : Computable fun q : (ℕ × ℕ × ℕ) × (Bool × Bool) => q.2.1 := Computable.fst.comp .snd
  have c2 : Computable fun q : (ℕ × ℕ × ℕ) × (Bool × Bool) => q.2.2 := Computable.snd.comp .snd
  have j : Computable fun q : (ℕ × ℕ × ℕ) × (Bool × Bool) => q.1.1 := Computable.fst.comp .fst
  have a : Computable fun q : (ℕ × ℕ × ℕ) × (Bool × Bool) => q.1.2.1 := Computable.fst.comp (Computable.snd.comp .fst)
  have b : Computable fun q : (ℕ × ℕ × ℕ) × (Bool × Bool) => q.1.2.2 := Computable.snd.comp (Computable.snd.comp .fst)
  exact Computable.cond c2 (Computable.cond c1 (Computable.option_some.comp ((Computable.succ.comp j).pair (.const (0, 0)))) (.const none))
    (Computable.cond c1 (Computable.option_some.comp (j.pair ((Computable.succ.comp a).pair (.const 0))))
      (Computable.option_some.comp (j.pair (a.pair (Computable.succ.comp b)))))

section Names
variable {O : Type b} [LinearOrder O] {L P : O → Prop} {sc nl : WithBot O → O} (G : Grid L P sc nl)
variable {I : Type u} [LinearOrder I] {pt : I → O} (hp : StrictMono pt) (hP : ∀ y, P y ↔ ∃ i, y = pt i) (g : Good I)

/-- The n-th next element. -/
def scN (sc : WithBot O → O) (n : ℕ) (x : WithBot O) : WithBot O := (fun y => (sc y : WithBot O))^[n] x

omit [LinearOrder O] in
theorem scN_succ (n : ℕ) (x : WithBot O) : scN sc (n+1) x = sc (scN sc n x) := Function.iterate_succ_apply' ..

/-- **The value of the name (j, a, b)**: b steps to the next element after a steps to the next limit after the j-th point. -/
noncomputable def valT (sc nl : WithBot O → O) (pt : I → O) (s : ℕ × ℕ × ℕ) : WithBot O := scN sc s.2.2 (scN nl s.2.1 (ptN pt s.1))

theorem scN_mono (h : ∀ x, x < (sc x : WithBot O)) (x : WithBot O) : StrictMono fun n => scN sc n x :=
  strictMono_nat_of_lt_succ fun n => by rw [scN_succ]; exact h _

theorem scN_le (h : ∀ x, x < (sc x : WithBot O)) (n : ℕ) (x : WithBot O) : x ≤ scN sc n x := (scN_mono h x).monotone n.zero_le

include G in
theorem Grid.sc_lt {x : WithBot O} {y : O} (hy : L y) (l : x < y) : sc x < y := lt_of_le_of_ne (G.sc2 x y l) fun e => G.sc3 x (e ▸ hy)

include G in
theorem Grid.scN_lt {y : O} (hy : L y) (n : ℕ) {x : WithBot O} (l : x < y) : scN sc n x < y := by
  induction n with
  | zero => exact l
  | succ n ih => rw [scN_succ]; exact WithBot.coe_lt_coe.mpr (G.sc_lt hy ih)

include G in
theorem Grid.nlN_lt {y : O} (hy : P y) (n : ℕ) {x : WithBot O} (l : x < y) : scN nl n x < y := by
  induction n with
  | zero => exact l
  | succ n ih => rw [scN_succ]; exact WithBot.coe_lt_coe.mpr (G.pnl _ _ hy ih)

include G in
/-- The next limit does not depend on finitely many steps. -/
theorem Grid.nl_scN (n : ℕ) (x : WithBot O) : nl (scN sc n x) = nl x := by
  refine le_antisymm (G.nl2 _ _ (G.scN_lt (G.nl3 x) n (G.nl1 x)) (G.nl3 x)) (G.nl2 _ _ ?_ (G.nl3 _))
  exact (scN_le G.sc1 n x).trans_lt (G.nl1 _)

open Classical in
include G hp hP g in
/-- **The names name greedy copies.** -/
theorem grid_greedy : Greedy (fun x : O => (decide (L x), decide (P x))) stepT (fun s => Has I s.1) (valT sc nl pt) := by
  have vlt (s : ℕ × ℕ × ℕ) {y : O} (hy : P y) (l : ptN pt s.1 < y) : valT sc nl pt s < y := G.scN_lt (G.pL y hy) _ (G.nlN_lt hy _ l)
  have pv (s : ℕ × ℕ × ℕ) : ptN pt s.1 ≤ valT sc nl pt s := (scN_le G.nl1 _ _).trans (scN_le G.sc1 _ _)
  constructor
  · rintro ⟨j, a, b⟩ ⟨c1, c2⟩ s' hs h1 h2
    cases c1 <;> cases c2 <;> simp only [stepT, cond_true, cond_false, Option.some.injEq, reduceCtorEq] at h1 <;> subst h1
    · refine ⟨sc (valT sc nl pt (j, a, b)), scN_succ _ _, G.sc1 _, ?_, fun x l _ => G.sc2 _ _ l⟩
      have h : ¬ L (sc (valT sc nl pt (j, a, b))) := G.sc3 _
      exact Prod.ext (decide_eq_false h) (decide_eq_false fun k => h (G.pL _ k))
    · have e : nl (valT sc nl pt (j, a, b)) = nl (scN nl a (ptN pt j)) := G.nl_scN _ _
      refine ⟨nl (valT sc nl pt (j, a, b)), ?_, G.nl1 _, ?_, fun x l k => G.nl2 _ _ l (of_decide_eq_true (congrArg Prod.fst k))⟩
      · rw [e]; exact scN_succ _ _
      · exact Prod.ext (decide_eq_true (G.nl3 _)) (decide_eq_false fun k => lt_irrefl _ (G.pnl _ _ k (G.nl1 _)))
    · obtain ⟨i, hi⟩ := g j h2
      have pi : P (pt i) := (hP _).mpr ⟨i, rfl⟩
      refine ⟨pt i, ptN_eq hi, vlt _ pi (ptN_lt hp g hi hs), ?_, fun x l k => ?_⟩
      · exact Prod.ext (decide_eq_true (G.pL _ pi)) (decide_eq_true pi)
      · obtain ⟨i', rfl⟩ := (hP x).mp (of_decide_eq_true (congrArg Prod.snd k))
        obtain ⟨i2, h3, h4, -⟩ := ptN_next hp g hs ((pv _).trans_lt l)
        rw [hi.unique h3]; exact hp.monotone h4
  · rintro ⟨j, a, b⟩ ⟨c1, c2⟩ hs h x l k
    have k1 := congrArg Prod.fst k
    have k2 := congrArg Prod.snd k
    cases c1 <;> cases c2
    · exact h _ rfl hs
    · exact of_decide_eq_false k1 (G.pL _ (of_decide_eq_true k2))
    · exact h _ rfl hs
    · obtain ⟨i', rfl⟩ := (hP x).mp (of_decide_eq_true k2)
      obtain ⟨-, -, -, h3⟩ := ptN_next hp g hs ((pv _).trans_lt l)
      exact h _ rfl h3

include G hp hP g in
/-- **Names are compared lexicographically.** -/
theorem grid_le (s t : ℕ × ℕ × ℕ) (hs : Has I s.1) (ht : Has I t.1) : leT (s, t) = true ↔ valT sc nl pt s ≤ valT sc nl pt t := by
  have key (s t : ℕ × ℕ × ℕ) (ht : Has I t.1) (h : s.1 < t.1 ∨ s.1 = t.1 ∧ (s.2.1 < t.2.1 ∨ s.2.1 = t.2.1 ∧ s.2.2 < t.2.2)) :
      valT sc nl pt s < valT sc nl pt t := by
    obtain ⟨j, a, b⟩ := s
    obtain ⟨j', a', b'⟩ := t
    rcases h with h | ⟨h0, h | ⟨h', h⟩⟩
    · obtain ⟨i, hi, l⟩ := ptN_mono hp g h ht
      have pi : P (pt i) := (hP _).mpr ⟨i, rfl⟩
      have : valT sc nl pt (j, a, b) < pt i := G.scN_lt (G.pL _ pi) _ (G.nlN_lt pi _ (ptN_lt hp g hi (ht.mono (le_of_lt h))))
      exact this.trans_le (l.trans ((scN_le G.nl1 _ _).trans (scN_le G.sc1 _ _)))
    · obtain rfl : j = j' := h0
      have h1 : scN sc b (scN nl a (ptN pt j)) < nl (scN nl a (ptN pt j)) := G.scN_lt (G.nl3 _) _ (G.nl1 _)
      rw [← scN_succ] at h1
      exact h1.trans_le (((scN_mono G.nl1 _).monotone (show a + 1 ≤ a' from h)).trans (scN_le G.sc1 _ _))
    · obtain rfl : j = j' := h0
      obtain rfl : a = a' := h'
      exact scN_mono G.sc1 _ h
  rw [leT, decide_eq_true_iff]
  constructor
  · intro h
    by_cases e : s = t
    · rw [e]
    · refine (key s t ht ?_).le
      obtain ⟨j, a, b⟩ := s; obtain ⟨j', a', b'⟩ := t
      simp only [Prod.mk.injEq] at h e ⊢; omega
  · intro h
    by_contra k
    refine absurd h (not_le.mpr (key t s hs ?_))
    obtain ⟨j, a, b⟩ := s; obtain ⟨j', a', b'⟩ := t
    simp only at k ⊢; omega

end Names

/-! ### Which words have a name -/

/-- The colour (not a limit, a point) does not occur. -/
def Clean (w : List (Bool × Bool)) : Prop := ∀ c ∈ w, c ≠ (false, true)

theorem run_some (w : List (Bool × Bool)) : ∀ s, ((run stepT s w).isSome ↔ Clean w) ∧ ∀ s', run stepT s w = some s' → s'.1 = s.1 + w.countP fun c => c.2 := by
  induction w with
  | nil => intro s; simp [run_nil, Clean]
  | cons c w ih =>
    intro s
    rw [run_cons]
    obtain ⟨c1, c2⟩ := c
    have cl : Clean ((c1, c2) :: w) ↔ (c1, c2) ≠ (false, true) ∧ Clean w := by simp [Clean]
    rw [cl]
    cases c1 <;> cases c2 <;> simp only [stepT, cond_true, cond_false, Option.bind_some, Option.bind_none]
    · exact ⟨(ih _).1.trans (by simp), fun s' h => by rw [(ih _).2 s' h]; simp⟩
    · simp
    · exact ⟨(ih _).1.trans (by simp), fun s' h => by rw [(ih _).2 s' h]; simp⟩
    · exact ⟨(ih _).1.trans (by simp), fun s' h => by rw [(ih _).2 s' h]; simp; omega⟩

/-- **The program for occurrence**: N is the number of elements of the index order, `none` for infinitely many. -/
def occT (q : Option ℕ × List (Bool × Bool)) : Bool :=
  (run stepT (0, 0, 0) q.2).isSome && (q.1.elim true fun N => decide (q.2.countP (fun c => c.2) ≤ N))

theorem occT_comp : Computable occT := by
  have r : Computable fun q : Option ℕ × List (Bool × Bool) => (run stepT (0, 0, 0) q.2).isSome := Primrec.option_isSome.to_comp.comp ((run_comp stepT_comp _).comp .snd)
  have n : Computable fun q : Option ℕ × List (Bool × Bool) => q.2.countP fun c => c.2 := by
    have : Primrec fun q : Option ℕ × List (Bool × Bool) => (q.2.filter fun c => decide (c.2 = true)).length := by
      refine Primrec.list_length.comp ((Primrec.listFilter (p := fun c : Bool × Bool => c.2 = true) ?_).comp .snd)
      exact Primrec.eq.comp .snd (.const true)
    exact (this.of_eq fun q => by rw [List.countP_eq_length_filter]; simp).to_comp
  have le : Computable₂ fun (q : Option ℕ × List (Bool × Bool)) (N : ℕ) => decide (q.2.countP (fun c => c.2) ≤ N) := by
    obtain ⟨_, h⟩ := Primrec.nat_le
    exact ((h.to_comp).comp ((n.comp .fst).pair .snd)).of_eq fun _ => by congr
  have e : Computable fun q : Option ℕ × List (Bool × Bool) => (q.1.elim true fun N => decide (q.2.countP (fun c => c.2) ≤ N)) :=
    (Computable.option_casesOn .fst (.const true) le).of_eq fun q => by cases q.1 <;> rfl
  exact (Primrec.and.to_comp).comp r e

end LogicUnity.CrossRepo.MainBench
#print axioms LogicUnity.CrossRepo.MainBench.grid_greedy
#print axioms LogicUnity.CrossRepo.MainBench.grid_le
#print axioms LogicUnity.CrossRepo.MainBench.occT_comp
#print axioms LogicUnity.CrossRepo.MainBench.good_wo
