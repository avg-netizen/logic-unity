import LogicUnity.CrossRepo.RoadCrossRootMainMeasExpComp
import LogicUnity.CrossRepo.RoadCrossRootMainMeasColGrid

/-!
# Decomposed patterns in ordered sums

`Sums O`: a linear order with 0 and an addition that obeys the laws of ordinal addition that are used here. `Ind p`: p is not 0 and no sum of two
smaller elements. `isum`: the sum of a list.

* `isum_lt_iff`, `isum_eq_iff`: whether a sum of indecomposable elements is smaller than, or equal to, another depends only on the order of the
  summands, also between different structures.

Patterns are the lists of signed facts `Fx n` of `MeasExpMin`; the fact `closed a` is read as "x a has the colour Q". A pattern is `Deco` if it is
decomposed (`Full`), uses only the facts x a < x b, x a + x b = x c, "x a is indecomposable" and "x a has the colour", the last one only for
points that are indecomposable by the pattern, and decides it for them.

* `Enum`: what the pattern says about its indecomposable points: their order and colours, as a word.
* `deco_copy`: copies of the word give copies of the pattern, in every structure. `deco_least`: least copies give least copies.
-/

namespace LogicUnity.CrossRepo.MainMeasIn
open Set
open LogicUnity.CrossRepo.MainBench
open LogicUnity.CrossRepo.MainMeasExp (Fx Built Full)
open LogicUnity.CrossRepo.MainMeasPat (Ft)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe a b w

/-- An addition with the laws of the ordinals. -/
structure Sums (O : Type b) [LinearOrder O] where
  z : O
  add : O → O → O
  zle : ∀ x, z ≤ x
  add_z : ∀ x, add x z = x
  z_add : ∀ x, add z x = x
  assoc : ∀ x y t, add (add x y) t = add x (add y t)
  lt_right : ∀ x y t, y < t → add x y < add x t
  mono_left : ∀ x y t, x ≤ y → add x t ≤ add y t
  absorb : ∀ p q, (z < p ∧ ∀ u < p, ∀ v < p, add u v < p) → q < p → add q p = p

namespace Sums
variable {O : Type b} [LinearOrder O] (S : Sums O)

/-- Indecomposable. -/
def Ind (p : O) : Prop := S.z < p ∧ ∀ u < p, ∀ v < p, S.add u v < p

/-- The sum of a list. -/
def isum (l : List O) : O := l.foldr S.add S.z

theorem isum_nil : S.isum [] = S.z := rfl
theorem isum_cons (x : O) (l : List O) : S.isum (x :: l) = S.add x (S.isum l) := rfl
theorem isum_one (x : O) : S.isum [x] = x := S.add_z x
theorem isum_append (l l' : List O) : S.isum (l ++ l') = S.add (S.isum l) (S.isum l') := by
  induction l with
  | nil => exact (S.z_add _).symm
  | cons x l ih => rw [List.cons_append, isum_cons, ih, isum_cons, S.assoc]

theorem right_le (x : O) {y t : O} (h : y ≤ t) : S.add x y ≤ S.add x t := by
  rcases h.lt_or_eq with l | rfl
  · exact (S.lt_right x y t l).le
  · exact le_rfl
theorem right_lt_iff (x y t : O) : S.add x y < S.add x t ↔ y < t :=
  ⟨fun h => not_le.mp fun k => absurd h (not_lt.mpr (S.right_le x k)), S.lt_right x y t⟩
theorem le_add (x y : O) : x ≤ S.add x y := by
  have := S.right_le x (S.zle y); rwa [S.add_z] at this

theorem isum_mono {A : Type w} {p q : A → O} : ∀ {l : List A}, (∀ x ∈ l, p x ≤ q x) → S.isum (l.map p) ≤ S.isum (l.map q)
  | [], _ => le_rfl
  | x :: _, h => (S.mono_left _ _ _ (h x List.mem_cons_self)).trans (S.right_le _ (isum_mono fun y hy => h y (List.mem_cons_of_mem _ hy)))

theorem isum_below {p : O} (hp : S.Ind p) : ∀ {l : List O}, (∀ x ∈ l, x < p) → S.isum l < p
  | [], _ => hp.1
  | x :: _, h => hp.2 _ (h x List.mem_cons_self) _ (isum_below hp fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem isum_pos {x : O} (hx : S.Ind x) (l : List O) : S.z < S.isum (x :: l) := hx.1.trans_le (S.le_add x _)

/-- An indecomposable sum is one of its summands. -/
theorem isum_ind : ∀ {l : List O}, S.Ind (S.isum l) → S.isum l ∈ l
  | [], h => absurd h.1 (lt_irrefl _)
  | x :: l, h => by
    by_cases h1 : x < S.isum (x :: l)
    · have h2 : S.isum l = S.isum (x :: l) := by
        by_contra ne
        have le : S.isum l ≤ S.isum (x :: l) := by
          have := S.mono_left S.z x (S.isum l) (S.zle x); rwa [S.z_add] at this
        exact lt_irrefl _ (h.2 x h1 _ (lt_of_le_of_ne le ne))
      have := isum_ind (l := l) (h2 ▸ h)
      rw [← h2]; exact List.mem_cons_of_mem _ this
    · have := le_antisymm (S.le_add x (S.isum l)) (not_lt.mp h1)
      rw [isum_cons, ← this]; exact List.mem_cons_self
end Sums

/-! ### Sums depend on the order of the summands only -/

section Compare
variable {A : Type w}

/-- A list without increase. -/
def Down {O : Type b} [LinearOrder O] (φ : A → O) (l : List A) : Prop := l.Pairwise fun x y => φ y ≤ φ x

variable {O : Type a} [LinearOrder O] (S : Sums O) {O' : Type b} [LinearOrder O'] (S' : Sums O') {φ : A → O} {ψ : A → O'} {P : A → Prop}

theorem exists_down (h1 : ∀ x, P x → S.Ind (φ x)) (h2 : ∀ x, P x → S'.Ind (ψ x)) (H : ∀ x y, P x → P y → (φ x < φ y ↔ ψ x < ψ y)) :
    ∀ l : List A, (∀ x ∈ l, P x) → ∃ l', (∀ x ∈ l', P x) ∧ Down φ l' ∧ S.isum (l'.map φ) = S.isum (l.map φ) ∧ S'.isum (l'.map ψ) = S'.isum (l.map ψ)
  | [], _ => ⟨[], fun _ h => absurd h List.not_mem_nil, List.Pairwise.nil, rfl, rfl⟩
  | x :: l, h => by
    obtain ⟨l', k1, k2, k3, k4⟩ := exists_down h1 h2 H l fun y hy => h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    by_cases c : ∃ y ∈ l'.head?, φ x < φ y
    · -- x is absorbed
      obtain ⟨y, hy, lt⟩ := c
      obtain ⟨t, rfl⟩ : ∃ t, l' = y :: t := by cases l' with
        | nil => exact absurd hy (by simp)
        | cons y' t => exact ⟨t, by rw [show y' = y by simpa using hy]⟩
      have py := k1 y List.mem_cons_self
      refine ⟨y :: t, k1, k2, ?_, ?_⟩
      · rw [List.map_cons (f := φ) (a := x), S.isum_cons, ← k3, List.map_cons, S.isum_cons, ← S.assoc, S.absorb _ _ (h1 y py) lt]
      · rw [List.map_cons (f := ψ) (a := x), S'.isum_cons, ← k4, List.map_cons, S'.isum_cons, ← S'.assoc, S'.absorb _ _ (h2 y py) ((H x y hx py).mp lt)]
    · refine ⟨x :: l', fun y hy => ?_, ?_, ?_, ?_⟩
      · rcases List.mem_cons.mp hy with rfl | hy
        exacts [hx, k1 y hy]
      · refine List.pairwise_cons.mpr ⟨fun y hy => ?_, k2⟩
        cases l' with
        | nil => exact absurd hy List.not_mem_nil
        | cons y' t =>
          have l1 : φ y' ≤ φ x := not_lt.mp fun l => c ⟨y', by simp, l⟩
          rcases List.mem_cons.mp hy with rfl | hy
          · exact l1
          · exact ((List.pairwise_cons.mp k2).1 y hy).trans l1
      · rw [List.map_cons, List.map_cons, S.isum_cons, S.isum_cons, k3]
      · rw [List.map_cons, List.map_cons, S'.isum_cons, S'.isum_cons, k4]

theorem Sums.big {φ : A → O} {u v : A} {t t' : List A} (hv : S.Ind (φ v)) (lt : φ u < φ v)
    (dt : ∀ q ∈ t, φ q ≤ φ u) : S.isum ((u :: t).map φ) < S.isum ((v :: t').map φ) := by
  refine lt_of_lt_of_le (S.isum_below hv fun q hq => ?_) (S.le_add (φ v) _)
  obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
  rcases List.mem_cons.mp hq' with rfl | hq''
  exacts [lt, (dt q' hq'').trans_lt lt]

theorem down_lt (h1 : ∀ x, P x → S.Ind (φ x)) (h2 : ∀ x, P x → S'.Ind (ψ x)) (H : ∀ x y, P x → P y → (φ x < φ y ↔ ψ x < ψ y)) :
    ∀ l l' : List A, (∀ x ∈ l, P x) → (∀ x ∈ l', P x) → Down φ l → Down φ l' → (S.isum (l.map φ) < S.isum (l'.map φ) ↔ S'.isum (l.map ψ) < S'.isum (l'.map ψ))
  | [], [], _, _, _, _ => iff_of_false (lt_irrefl _) (lt_irrefl _)
  | [], y :: l', _, k, _, _ => iff_of_true (S.isum_pos (h1 y (k y List.mem_cons_self)) _) (S'.isum_pos (h2 y (k y List.mem_cons_self)) _)
  | x :: l, [], _, _, _, _ => iff_of_false (not_lt.mpr (S.zle _)) (not_lt.mpr (S'.zle _))
  | x :: l, y :: l', k, k', d, d' => by
    have px := k x List.mem_cons_self
    have py := k' y List.mem_cons_self
    have H' (u v) (hu : P u) (hv : P v) : φ u ≤ φ v ↔ ψ u ≤ ψ v := by rw [← not_lt, ← not_lt, H v u hv hu]
    have dx := (List.pairwise_cons.mp d).1
    have dy := (List.pairwise_cons.mp d').1
    have dx' : ∀ q ∈ l, ψ q ≤ ψ x := fun q hq => (H' q x (k q (List.mem_cons_of_mem _ hq)) px).mp (dx q hq)
    have dy' : ∀ q ∈ l', ψ q ≤ ψ y := fun q hq => (H' q y (k' q (List.mem_cons_of_mem _ hq)) py).mp (dy q hq)
    rcases lt_trichotomy (φ x) (φ y) with lt | e | lt
    · exact iff_of_true (S.big (h1 y py) lt dx) (S'.big (h2 y py) ((H x y px py).mp lt) dx')
    · have e' : ψ x = ψ y := le_antisymm ((H' x y px py).mp e.le) ((H' y x py px).mp e.ge)
      rw [List.map_cons, List.map_cons, List.map_cons, List.map_cons, S.isum_cons, S.isum_cons, S'.isum_cons, S'.isum_cons, e, e', S.right_lt_iff,
        S'.right_lt_iff]
      exact down_lt h1 h2 H l l' (fun q hq => k q (List.mem_cons_of_mem _ hq)) (fun q hq => k' q (List.mem_cons_of_mem _ hq))
        (List.pairwise_cons.mp d).2 (List.pairwise_cons.mp d').2
    · exact iff_of_false (S.big (h1 x px) lt dy).asymm (S'.big (h2 x px) ((H y x py px).mp lt) dy').asymm

/-- **The order of two sums of indecomposable elements depends only on the order of the summands.** -/
theorem isum_lt_iff (h1 : ∀ x, P x → S.Ind (φ x)) (h2 : ∀ x, P x → S'.Ind (ψ x)) (H : ∀ x y, P x → P y → (φ x < φ y ↔ ψ x < ψ y))
    {l l' : List A} (hl : ∀ x ∈ l, P x) (hl' : ∀ x ∈ l', P x) : S.isum (l.map φ) < S.isum (l'.map φ) ↔ S'.isum (l.map ψ) < S'.isum (l'.map ψ) := by
  obtain ⟨n, a1, a2, a3, a4⟩ := exists_down S S' h1 h2 H l hl
  obtain ⟨n', b1, b2, b3, b4⟩ := exists_down S S' h1 h2 H l' hl'
  rw [← a3, ← a4, ← b3, ← b4]
  exact down_lt S S' h1 h2 H n n' a1 b1 a2 b2

theorem isum_eq_iff (h1 : ∀ x, P x → S.Ind (φ x)) (h2 : ∀ x, P x → S'.Ind (ψ x)) (H : ∀ x y, P x → P y → (φ x < φ y ↔ ψ x < ψ y))
    {l l' : List A} (hl : ∀ x ∈ l, P x) (hl' : ∀ x ∈ l', P x) : S.isum (l.map φ) = S.isum (l'.map φ) ↔ S'.isum (l.map ψ) = S'.isum (l'.map ψ) := by
  have a := isum_lt_iff S S' h1 h2 H hl hl'
  have b := isum_lt_iff S S' h1 h2 H hl' hl
  simp only [le_antisymm_iff, ← not_lt, a, b]
end Compare

/-! ### Decomposed patterns -/

section Patterns
variable {n : ℕ}

/-- The fact holds of the points x; Q is the colour. -/
def aholds {O : Type b} [LinearOrder O] (S : Sums O) (Q : O → Prop) (x : Fin n → O) : Fx n → Prop
  | .base (.lt a b) => x a < x b
  | .base (.sum a b c) => S.add (x a) (x b) = x c
  | .base (.closed a) => Q (x a)
  | .base (.one _) => False
  | .ind a => S.Ind (x a)
  | .mul _ _ _ => False

/-- A copy of the pattern. All its indecomposable points are taken from G. -/
def ACop {O : Type b} [LinearOrder O] (S : Sums O) (Q G : O → Prop) (P : List (Fx n × Bool)) (x : Fin n → O) : Prop :=
  (∀ f ∈ P, aholds S Q x f.1 ↔ f.2 = true) ∧ ∀ a, (.ind a, true) ∈ P → G (x a)

/-- **Decomposed patterns with a colour.** -/
structure Deco (P : List (Fx n × Bool)) : Prop where
  full : Full P
  lang : ∀ f ∈ P, match f.1 with
    | .base (.closed a) => (.ind a, true) ∈ P
    | .base (.one _) => False
    | .mul _ _ _ => False
    | _ => True
  col : ∀ a, (.ind a, true) ∈ P → ∃ c, (.base (.closed a), c) ∈ P

/-- The summands of a point. -/
theorem built_word {P : List (Fx n × Bool)} {a : Fin n} (B : Built P a) : ∃ l : List (Fin n), (∀ e ∈ l, (.ind e, true) ∈ P) ∧
    ∀ {O : Type b} [LinearOrder O] (S : Sums O) (Q G : O → Prop) (x : Fin n → O), ACop S Q G P x → x a = S.isum (l.map x) := by
  induction B with
  | zero a m =>
    refine ⟨[], fun _ h => absurd h List.not_mem_nil, fun S Q G x H => ?_⟩
    have e : S.add (x a) (x a) = x a := (H.1 _ m).mpr rfl
    by_contra ne
    have := S.lt_right (x a) S.z (x a) (lt_of_le_of_ne (S.zle _) (Ne.symm ne))
    rw [e, S.add_z] at this
    exact lt_irrefl _ this
  | ind a m => exact ⟨[a], fun e he => by rw [List.mem_singleton.mp he]; exact m, fun S Q G x _ => (S.isum_one _).symm⟩
  | sum a b c m _ _ iha ihb =>
    obtain ⟨l, h1, h2⟩ := iha
    obtain ⟨l', h3, h4⟩ := ihb
    refine ⟨l ++ l', fun e he => (List.mem_append.mp he).elim (h1 e) (h3 e), fun S Q G x H => ?_⟩
    have e : S.add (x a) (x b) = x c := (H.1 _ m).mpr rfl
    rw [← e, List.map_append, S.isum_append, h2 S Q G x H, h4 S Q G x H]

section Two
variable {P : List (Fx n × Bool)} (D : Deco P) {O : Type a} [LinearOrder O] {S : Sums O} {Q G : O → Prop} {O' : Type b} [LinearOrder O'] {S' : Sums O'}
  {Q' G' : O' → Prop} {x : Fin n → O} (hx : ACop S Q G P x)
include D hx

/-- The order and the colours of the indecomposable points are the same in all copies. -/
theorem same_order {y : Fin n → O'} (hy : ACop S' Q' G' P y) {e f : Fin n} (he : (.ind e, true) ∈ P) (hf : (.ind f, true) ∈ P) : x e < x f ↔ y e < y f := by
  by_cases ne : e = f
  · subst ne; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  obtain ⟨c, hc⟩ := D.full.2 e f ne he hf
  exact (hx.1 _ hc).trans (hy.1 _ hc).symm
theorem same_col {y : Fin n → O'} (hy : ACop S' Q' G' P y) {e : Fin n} (he : (.ind e, true) ∈ P) : Q (x e) ↔ Q' (y e) := by
  obtain ⟨c, hc⟩ := D.col e he
  exact (hx.1 _ hc).trans (hy.1 _ hc).symm

/-- **Transport**: new values for the indecomposable points, with the same order and colours, give a copy. -/
theorem transport {y : Fin n → O'} (i1 : ∀ e, (.ind e, true) ∈ P → S'.Ind (y e) ∧ G' (y e))
    (i2 : ∀ e f, (.ind e, true) ∈ P → (.ind f, true) ∈ P → (x e < x f ↔ y e < y f)) (i3 : ∀ e, (.ind e, true) ∈ P → (Q (x e) ↔ Q' (y e)))
    {W : Fin n → List (Fin n)} (w1 : ∀ a, ∀ e ∈ W a, (.ind e, true) ∈ P) (w2 : ∀ a, x a = S.isum ((W a).map x)) :
    ACop S' Q' G' P (fun a => S'.isum ((W a).map y)) ∧ ∀ e, (.ind e, true) ∈ P → S'.isum ((W e).map y) = y e := by
  have h1 : ∀ e, (.ind e, true) ∈ P → S.Ind (x e) := fun e he => (hx.1 _ he).mpr rfl
  have h2 : ∀ e, (.ind e, true) ∈ P → S'.Ind (y e) := fun e he => (i1 e he).1
  have lt {l l' : List (Fin n)} (a : ∀ e ∈ l, (.ind e, true) ∈ P) (b : ∀ e ∈ l', (.ind e, true) ∈ P) := isum_lt_iff S S' h1 h2 i2 a b
  have eq {l l' : List (Fin n)} (a : ∀ e ∈ l, (.ind e, true) ∈ P) (b : ∀ e ∈ l', (.ind e, true) ∈ P) := isum_eq_iff S S' h1 h2 i2 a b
  have sg {e} (he : (.ind e, true) ∈ P) : ∀ f ∈ [e], (.ind f, true) ∈ P := fun f hf => by rw [List.mem_singleton.mp hf]; exact he
  have ye {e} (he : (.ind e, true) ∈ P) : S'.isum ((W e).map y) = y e := by
    have := (eq (w1 e) (sg he)).mp (by rw [← w2]; exact (S.isum_one _).symm)
    rwa [List.map_cons, List.map_nil, S'.isum_one] at this
  have single (a) {e} (he : (.ind e, true) ∈ P) : S'.isum ((W a).map y) = y e ↔ x a = x e := by
    have := eq (w1 a) (sg he)
    rw [List.map_cons, List.map_nil, List.map_cons, List.map_nil, S.isum_one, S'.isum_one, ← w2] at this
    exact this.symm
  refine ⟨⟨?_, fun a ha => ?_⟩, fun e he => ye he⟩
  · rintro ⟨f, c⟩ hf
    refine Iff.trans ?_ (hx.1 _ hf)
    have L := D.lang _ hf
    rcases f with (⟨a, b⟩ | ⟨a, b, d⟩ | a | a) | a | ⟨j, a, b⟩
    · change S'.isum _ < S'.isum _ ↔ x a < x b
      rw [w2 a, w2 b]; exact (lt (w1 a) (w1 b)).symm
    · change S'.add (S'.isum _) (S'.isum _) = S'.isum _ ↔ S.add (x a) (x b) = x d
      have := eq (l := W a ++ W b) (l' := W d) (fun e he => (List.mem_append.mp he).elim (w1 a e) (w1 b e)) (w1 d)
      rw [List.map_append, List.map_append, S.isum_append, S'.isum_append, ← w2, ← w2, ← w2] at this
      exact this.symm
    · change Q' (S'.isum _) ↔ Q (x a)
      have ha : (.ind a, true) ∈ P := L
      rw [ye ha]; exact (i3 a ha).symm
    · exact absurd L id
    · change S'.Ind (S'.isum _) ↔ S.Ind (x a)
      constructor
      · intro i
        obtain ⟨e, he, k⟩ := List.mem_map.mp (S'.isum_ind i)
        have he := w1 a e he
        rw [(single a he).mp k.symm]; exact h1 e he
      · intro i
        rw [w2 a] at i
        obtain ⟨e, he, k⟩ := List.mem_map.mp (S.isum_ind i)
        have he := w1 a e he
        rw [← w2 a] at k
        rw [(single a he).mpr k.symm]; exact h2 e he
    · exact absurd L id
  · change G' (S'.isum _); rw [ye ha]; exact (i1 a ha).2
end Two

/-! ### The word of a pattern -/

/-- The indecomposable elements in G, as a coloured order. -/
noncomputable def indW {O : Type b} [LinearOrder O] (S : Sums O) (Q G : O → Prop) : CW.{b} Bool :=
  { O := {p : O // S.Ind p ∧ G p}, col := fun p => @decide (Q p.1) (Classical.dec _) }

/-- The indecomposable points of P in increasing order: e has the place ix e, the place i has the point ei i; w gives the colours. -/
structure Enum (P : List (Fx n × Bool)) (w : List Bool) (ix : Fin n → Fin w.length) (ei : Fin w.length → Fin n) : Prop where
  mem : ∀ i, (.ind (ei i), true) ∈ P
  inv : ∀ i, ix (ei i) = i
  ord : ∀ e f, (.ind e, true) ∈ P → (.ind f, true) ∈ P → ∀ c, (.base (.lt e f), c) ∈ P → (ix e < ix f ↔ c = true)
  col : ∀ e, (.ind e, true) ∈ P → ∀ c, (.base (.closed e), c) ∈ P → w.get (ix e) = c

/-- If a pattern without indecomposable points has points, there is no function ix; so a word and functions are only asked for otherwise. -/
def Pure (P : List (Fx n × Bool)) : Prop := ∀ e, (.ind e, true) ∉ P

section Word
variable {P : List (Fx n × Bool)} (D : Deco P) {O : Type a} [LinearOrder O] {S : Sums O} {Q G : O → Prop} {x : Fin n → O} (hx : ACop S Q G P x)
include D hx

theorem exists_enum (ne : ¬ Pure P) : ∃ w ix ei, Enum P w ix ei := by
  classical
  rw [Pure] at ne; push Not at ne
  obtain ⟨e₀, he₀⟩ := ne
  let F : Finset O := (Finset.univ.filter fun e => (.ind e, true) ∈ P).image x
  have mF {e} (he : (.ind e, true) ∈ P) : x e ∈ F := Finset.mem_image.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩
  let en : Fin F.card ≃o F := F.orderIsoOfFin rfl
  let w : List Bool := List.ofFn fun i : Fin F.card => decide (Q (en i).1)
  have len : w.length = F.card := List.length_ofFn
  let ix (e : Fin n) : Fin w.length := if he : (.ind e, true) ∈ P then (en.symm ⟨x e, mF he⟩).cast len.symm else (en.symm ⟨x e₀, mF he₀⟩).cast len.symm
  have hix {e} (he : (.ind e, true) ∈ P) : (en ((ix e).cast len)).1 = x e := by simp [ix, he]
  have ex (i : Fin w.length) : ∃ e, (.ind e, true) ∈ P ∧ x e = (en (i.cast len)).1 := by
    obtain ⟨e, he, k⟩ := Finset.mem_image.mp (en (i.cast len)).2
    exact ⟨e, (Finset.mem_filter.mp he).2, k⟩
  choose ei h1 h2 using ex
  refine ⟨w, ix, ei, h1, fun i => ?_, fun e f he hf c hc => ?_, fun e he c hc => ?_⟩
  · have := (hix (h1 i)).trans (h2 i)
    have := en.injective (Subtype.ext this)
    exact Fin.ext (by simpa [Fin.ext_iff] using this)
  · refine Iff.trans ?_ (hx.1 _ hc)
    change _ ↔ x e < x f
    rw [← hix he, ← hix hf]
    exact (en.lt_iff_lt (x := (ix e).cast len) (y := (ix f).cast len)).symm
  · have k : Q (x e) ↔ c = true := hx.1 _ hc
    have : w.get (ix e) = decide (Q (x e)) := by
      rw [← hix he]; simp [w]; rfl
    rw [this, Bool.eq_iff_iff, decide_eq_true_iff, k]

variable {w : List Bool} {ix : Fin n → Fin w.length} {ei : Fin w.length → Fin n} (E : Enum P w ix ei)
include E

theorem enum_lt {e f} (he : (.ind e, true) ∈ P) (hf : (.ind f, true) ∈ P) : x e < x f ↔ ix e < ix f := by
  by_cases ne : e = f
  · subst ne; exact iff_of_false (lt_irrefl _) (lt_irrefl _)
  obtain ⟨c, hc⟩ := D.full.2 e f ne he hf
  exact (hx.1 _ hc).trans (E.ord e f he hf c hc).symm
theorem enum_eq {e} (he : (.ind e, true) ∈ P) : x (ei (ix e)) = x e := by
  have a := enum_lt D hx E he (E.mem (ix e))
  have b := enum_lt D hx E (E.mem (ix e)) he
  rw [E.inv] at a b
  exact le_antisymm (not_lt.mp fun l => lt_irrefl _ (a.mp l)) (not_lt.mp fun l => lt_irrefl _ (b.mp l))

/-- A copy of the pattern contains a copy of the word. -/
theorem word_copy : (words Bool).Copy w (indW S Q G) fun i => ⟨x (ei i), (hx.1 _ (E.mem i)).mpr rfl, hx.2 _ (E.mem i)⟩ := by
  refine ⟨fun i j l => ?_, fun i => ?_⟩
  · have := (enum_lt D hx E (E.mem i) (E.mem j)).mpr (by rw [E.inv, E.inv]; exact l)
    exact this
  · obtain ⟨c, hc⟩ := D.col _ (E.mem i)
    have k := E.col _ (E.mem i) c hc
    rw [E.inv] at k
    refine Eq.trans ?_ k.symm
    classical
    exact Bool.eq_iff_iff.mpr ((@decide_eq_true_iff _ (Classical.dec _)).trans (hx.1 _ hc))

variable {W : Fin n → List (Fin n)} (w1 : ∀ a, ∀ e ∈ W a, (.ind e, true) ∈ P) (w2 : ∀ a, x a = S.isum ((W a).map x))
include w1 w2

/-- **Copies of the word give copies of the pattern**, in every structure. -/
theorem deco_copy {O' : Type b} [LinearOrder O'] {S' : Sums O'} {Q' G' : O' → Prop} {d : Fin w.length → (indW S' Q' G').O}
    (hd : (words Bool).Copy w (indW S' Q' G') d) :
    ACop S' Q' G' P (fun a => S'.isum ((W a).map fun e => (d (ix e)).1)) ∧ ∀ e, (.ind e, true) ∈ P → S'.isum ((W e).map fun e => (d (ix e)).1) = (d (ix e)).1 := by
  have mono : StrictMono d := hd.1
  refine transport D hx (y := fun e => (d (ix e)).1) (fun e _ => (d (ix e)).2) (fun e f he hf => ?_) (fun e he => ?_) w1 w2
  · exact (enum_lt D hx E he hf).trans (mono.lt_iff_lt (a := ix e) (b := ix f)).symm
  · obtain ⟨c, hc⟩ := D.col _ he
    have k := (hd.2 (ix e)).trans (E.col _ he c hc)
    refine (hx.1 _ hc).trans ?_
    classical
    exact (Bool.eq_iff_iff.mp k).symm.trans (@decide_eq_true_iff _ (Classical.dec _))
end Word

/-- **Least copies of the word give least copies of the pattern.** -/
theorem deco_least {P : List (Fx n × Bool)} (D : Deco P)
    {w : List Bool} {ix : Fin n → Fin w.length} {ei : Fin w.length → Fin n} (E : Enum P w ix ei) {W : Fin n → List (Fin n)}
    (w1 : ∀ a, ∀ e ∈ W a, (.ind e, true) ∈ P)
    (w3 : ∀ {O : Type b} [LinearOrder O] (S : Sums O) (Q G : O → Prop) (x : Fin n → O), ACop S Q G P x → ∀ a, x a = S.isum ((W a).map x))
    {O' : Type b} [LinearOrder O'] {S' : Sums O'} {Q' G' : O' → Prop} {d : Fin w.length → (indW S' Q' G').O}
    (hd : (words Bool).LeastCopy w (indW S' Q' G') d) (y : Fin n → O') (hy : ACop S' Q' G' P y) :
    ∀ a, S'.isum ((W a).map fun e => (d (ix e)).1) ≤ y a := by
  intro a
  rw [w3 S' Q' G' y hy a]
  refine S'.isum_mono fun e he => ?_
  have he := w1 a e he
  have := hd.2 _ (word_copy D hy E) (ix e)
  rw [← enum_eq D hy E he]
  exact this
/-- **A pattern is a word with a list of places for each point**, the same in all structures: the pattern occurs iff the word occurs, and a least copy d of the
word gives the least copy of the pattern, by sums of the values of d. -/
theorem deco_main {P : List (Fx n × Bool)} (D : Deco P) {O₀ : Type b} [LinearOrder O₀] {S₀ : Sums O₀} {Q₀ G₀ : O₀ → Prop} {x₀ : Fin n → O₀} (h₀ : ACop S₀ Q₀ G₀ P x₀) :
    ∃ (w : List Bool) (N : Fin n → List (Fin w.length)), (∀ i, w.get i = true → ∃ a, (.base (.closed a), true) ∈ P) ∧ ∀ {O : Type b} [LinearOrder O] (S : Sums O) (Q G : O → Prop),
      ((∃ y, ACop S Q G P y) ↔ (words Bool).Occurs w (indW S Q G)) ∧
      ∀ d : Fin w.length → (indW S Q G).O, (words Bool).LeastCopy w (indW S Q G) d →
        ACop S Q G P (fun a => S.isum ((N a).map fun i => (d i).1)) ∧ ∀ y, ACop S Q G P y → ∀ a, S.isum ((N a).map fun i => (d i).1) ≤ y a := by
  choose W w1 w2 using fun a => built_word.{b} (D.full.1 a)
  by_cases pu : Pure P
  · -- all points are 0
    have e (a) : W a = [] := List.eq_nil_iff_forall_not_mem.mpr fun e he => pu e (w1 a e he)
    refine ⟨[], fun _ => [], fun i => i.elim0, fun {O} _ S Q G => ?_⟩
    have t := (transport D h₀ (S' := S) (Q' := Q) (G' := G) (y := fun _ => S.z) (fun e he => (pu e he).elim) (fun e _ he => (pu e he).elim) (fun e he => (pu e he).elim)
      w1 fun a => w2 a S₀ Q₀ G₀ x₀ h₀).1
    have t : ACop S Q G P fun _ => S.isum ([].map fun i : Fin ([] : List Bool).length => S.z) := by
      convert t using 2 with a; rw [e a]; rfl
    refine ⟨iff_of_true ⟨_, t⟩ ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩, fun d _ => ⟨t, fun y hy a => S.zle _⟩⟩
  · obtain ⟨w, ix, ei, E⟩ := exists_enum D h₀ pu
    refine ⟨w, fun a => (W a).map ix, fun i hi => ?_, fun {O} _ S Q G => ⟨⟨fun ⟨y, hy⟩ => ⟨_, word_copy D hy E⟩, fun ⟨d, hd⟩ => ⟨_, (deco_copy D h₀ E w1 (fun a => w2 a S₀ Q₀ G₀ x₀ h₀) hd).1⟩⟩, fun d hd => ?_⟩⟩
    · obtain ⟨c, hc⟩ := D.col _ (E.mem i)
      have := E.col _ (E.mem i) c hc
      rw [E.inv, hi] at this
      exact ⟨_, this ▸ hc⟩
    simp only [List.map_map]
    exact ⟨(deco_copy D h₀ E w1 (fun a => w2 a S₀ Q₀ G₀ x₀ h₀) hd.1).1, fun y hy => deco_least D E w1 (fun S Q G x hx a => w2 a S Q G x hx) hd y hy⟩
end Patterns

end LogicUnity.CrossRepo.MainMeasIn
#print axioms LogicUnity.CrossRepo.MainMeasIn.deco_main
#print axioms LogicUnity.CrossRepo.MainMeasIn.deco_copy
#print axioms LogicUnity.CrossRepo.MainMeasIn.exists_enum
