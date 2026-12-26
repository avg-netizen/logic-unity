import Finite
import LogicUnity.CrossRepo.RoadFreeExtLaws

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Structures on numbers, and one insertion.** A structure `Sr α` has points, their order, relation 1 from a point to a list of points (a number),
relation 2 and good points. α is ℕ or the numbers of a model M; the class `Ops α` has the operations on lists and pairs. A task Q is a number: a point d, a list of
new points in increasing order, relations between them and to parameters, and a set μ of new points that are related to d. `Ins S Q` is the structure after the
insertion of the new points directly below d.

Main theorem here (`ins_true`), for ℕ: if S satisfies the laws `LwF`, is linearly ordered and allows Q, then `Ins S Q` satisfies all laws. It comes from
`RoadFree.ins_laws` of our library. -/
namespace QiOutside.Pat

open LogicUnity.CrossRepo

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ### 1. Structures and tasks, for ℕ and for a model -/

class Ops (α : Type) where
  lt : α → α → Prop
  ln : α → α
  gt : α → α → α
  /-- the list with one entry -/
  sg : α → α
  pr : α → α → α
  /-- x is in the list c -/
  mem : α → α → Prop
  /-- entry number i -/
  cp : ℕ → α → α

structure Sr (α : Type) where
  E : α → Prop
  lt : α → α → Prop
  R1 : α → α → Prop
  R2 : α → α → Prop
  G : α → Prop

section defs
variable {α : Type} [o : Ops α]

/-- Lexicographic order: the first difference. -/
def LL (r : α → α → Prop) (c c' : α) : Prop :=
  ∃ i, (∀ j, o.lt j i → o.gt c j = o.gt c' j) ∧ o.lt i (o.ln c') ∧ (i = o.ln c ∨ (o.lt i (o.ln c) ∧ r (o.gt c i) (o.gt c' i)))
def LE (r : α → α → Prop) (c c' : α) : Prop := c = c' ∨ LL r c c'

/-- Sums: non-increasing lists of points. -/
def PT (S : Sr α) (c : α) : Prop :=
  (∀ i, o.lt i (o.ln c) → S.E (o.gt c i)) ∧ ∀ i j, o.lt j (o.ln c) → o.lt i j → o.gt c j = o.gt c i ∨ S.lt (o.gt c j) (o.gt c i)

structure LinS (S : Sr α) : Prop where
  s : ∀ x y, S.lt x y → S.E x ∧ S.E y
  irr : ∀ x, ¬ S.lt x x
  tr : ∀ x y z, S.lt x y → S.lt y z → S.lt x z
  tot : ∀ x y, S.E x → S.E y → x = y ∨ S.lt x y ∨ S.lt y x

/-- The laws. -/
structure Lw (S : Sr α) : Prop where
  s1 : ∀ x l, S.R1 x l → S.E x ∧ PT S l ∧ LL S.lt (o.sg x) l
  s2 : ∀ x y, S.R2 x y → S.E x ∧ S.E y ∧ S.lt x y
  btw : ∀ x l t, S.R1 x t → PT S l → LL S.lt (o.sg x) l → LE S.lt l t → S.R1 x l
  sub : ∀ x y, S.R2 x y → S.R1 x (o.sg y)
  tr1 : ∀ x y l, S.R1 x (o.sg y) → S.R1 y l → S.R1 x l
  tr2 : ∀ x y z, S.R2 x y → S.R2 y z → S.R2 x z
  mix : ∀ x y z, S.R2 x z → S.R1 y (o.sg z) → S.lt x y → S.R2 x y

/-- The laws in a form that holds in each part: relation 1 is given only for some lists. -/
structure LwF (S : Sr α) : Prop where
  s1 : ∀ x l, S.R1 x l → S.E x ∧ PT S l ∧ LL S.lt (o.sg x) l
  s2 : ∀ x y, S.R2 x y → S.E x ∧ S.E y ∧ S.lt x y
  sub : ∀ x y, S.R2 x y → S.R1 x (o.sg y)
  tr1 : ∀ x y t l, S.R1 x t → S.lt x y → LE S.lt (o.sg y) t → S.R1 y l → S.R1 x l
  tr2 : ∀ x y z, S.R2 x y → S.R2 y z → S.R2 x z
  mix : ∀ x y z t, S.R2 x z → S.R1 y t → LE S.lt (o.sg z) t → S.lt x y → S.lt y z → S.R2 x y

/-! A task: entry 0 is d, entry 1 the list of the new points, entries 2 to 4 are lists of pairs, entry 5 is μ. -/
def nw (Q x : α) : Prop := o.mem x (o.cp 1 Q)
def ql (Q x y : α) : Prop := ∃ i j, o.lt i j ∧ o.lt j (o.ln (o.cp 1 Q)) ∧ o.gt (o.cp 1 Q) i = x ∧ o.gt (o.cp 1 Q) j = y
def p1 (Q x t : α) : Prop := o.mem (o.pr x t) (o.cp 2 Q)
def p2 (Q x y : α) : Prop := o.mem (o.pr x y) (o.cp 3 Q)
def px (Q x y : α) : Prop := o.mem (o.pr x y) (o.cp 4 Q)
def mu (Q x : α) : Prop := o.mem x (o.cp 5 Q)
def vi (S : Sr α) (Q x i : α) : Prop := ∃ y, (y = x ∨ S.R2 x y) ∧ px Q y i

/-- The points and the order after the insertion. -/
def InsE (S : Sr α) (Q x : α) : Prop := S.E x ∨ nw Q x
def InsL (S : Sr α) (Q x y : α) : Prop := S.lt x y ∨ (nw Q y ∧ S.lt x (o.cp 0 Q)) ∨ (nw Q x ∧ (y = o.cp 0 Q ∨ S.lt (o.cp 0 Q) y)) ∨ ql Q x y
def InsP (S : Sr α) (Q c : α) : Prop :=
  (∀ i, o.lt i (o.ln c) → InsE S Q (o.gt c i)) ∧ ∀ i j, o.lt j (o.ln c) → o.lt i j → o.gt c j = o.gt c i ∨ InsL S Q (o.gt c j) (o.gt c i)

/-- **The insertion.** -/
def Ins (S : Sr α) (Q : α) : Sr α where
  E := InsE S Q
  lt := InsL S Q
  R1 x l := InsP S Q l ∧ LL (InsL S Q) (o.sg x) l ∧ ((S.E x ∧ ∃ t, S.R1 x t ∧ LE (InsL S Q) l t) ∨
    (nw Q x ∧ ((∃ t, p1 Q x t ∧ LE (InsL S Q) l t) ∨
      (mu Q x ∧ (LE (InsL S Q) l (o.sg (o.cp 0 Q)) ∨ ∃ t, S.R1 (o.cp 0 Q) t ∧ LE (InsL S Q) l t)))))
  R2 x y := S.R2 x y ∨ (nw Q y ∧ vi S Q x y) ∨ p2 Q x y
  G := S.G

/-- The task Q is allowed over S (`Clo` and `Fit` of `RoadFreeExtLaws`). -/
structure Ok (S : Sr α) (Q : α) : Prop where
  hd : S.E (o.cp 0 Q)
  new : ∀ x, nw Q x → ¬ S.E x
  inj : ∀ i j, o.lt i j → o.lt j (o.ln (o.cp 1 Q)) → o.gt (o.cp 1 Q) i ≠ o.gt (o.cp 1 Q) j
  s1 : ∀ x t, p1 Q x t → nw Q x ∧ InsP S Q t ∧ LL (InsL S Q) (o.sg x) t
  par : ∀ x t i, p1 Q x t → o.lt i (o.ln t) → nw Q (o.gt t i) ∨ S.lt (o.gt t i) (o.cp 0 Q)
  s2 : ∀ x y, p2 Q x y → ql Q x y ∧ ∃ t, p1 Q x t ∧ LE (InsL S Q) (o.sg y) t
  sx : ∀ x y, px Q x y → nw Q y ∧ S.R2 x (o.cp 0 Q)
  sm : ∀ x, mu Q x → nw Q x
  c2 : ∀ x y t t', p1 Q x t → p1 Q y t' → ql Q x y → LE (InsL S Q) (o.sg y) t → ∃ u, p1 Q x u ∧ LE (InsL S Q) t' u
  c4 : ∀ x y z, p2 Q x y → p2 Q y z → p2 Q x z
  c5 : ∀ x y z t, p2 Q x z → ql Q x y → ql Q y z → p1 Q y t → LE (InsL S Q) (o.sg z) t → p2 Q x y
  c7 : ∀ x y z, px Q x y → p2 Q y z → vi S Q x z
  c8 : ∀ x y z t, px Q x z → ql Q y z → p1 Q y t → LE (InsL S Q) (o.sg z) t → vi S Q x y
  f9 : ∀ x y t, mu Q y → ql Q x y → p1 Q x t → LE (InsL S Q) (o.sg y) t → mu Q x
  f10 : ∀ x y, mu Q y → S.R2 x (o.cp 0 Q) → vi S Q x y
  f5 : ∀ x y z, p2 Q x z → ql Q x y → ql Q y z → mu Q y → p2 Q x y

end defs

/-! ### 2. On ℕ: lists as numbers -/

/-- x is an entry of c. -/
def me (x c : ℕ) : Prop := x ∈ L c
def sgl (x : ℕ) : ℕ := Encodable.encode [x]

instance : Ops ℕ := ⟨(· < ·), ln, gt, sgl, Nat.pair, me, fun i c => gt c i⟩

theorem L_sg (x : ℕ) : L (sgl x) = [x] := L_encode _

theorem me_iff {x c : ℕ} : me x c ↔ ∃ i, i < ln c ∧ gt c i = x := by
  unfold me ln gt
  rw [List.mem_iff_getElem]
  exact ⟨fun ⟨i, h, e⟩ => ⟨i, h, by rw [List.getD_eq_getElem _ _ h, e]⟩, fun ⟨i, h, e⟩ => ⟨i, h, by rwa [List.getD_eq_getElem _ _ h] at e⟩⟩

/-! ### 3. On ℕ: the points as a linear order -/

/-- The numbers, ordered as the points of T. -/
structure Pnt (T : Sr ℕ) where
  v : ℕ

section points
variable {T : Sr ℕ}

theorem Pnt.ext' {a b : Pnt T} (h : a.v = b.v) : a = b := by cases a; cases b; cases h; rfl

/-- Points first, in their order; then the other numbers. -/
def PLt (T : Sr ℕ) (a b : ℕ) : Prop := T.lt a b ∨ (T.E a ∧ ¬ T.E b) ∨ (¬ T.E a ∧ ¬ T.E b ∧ a < b)

open Classical in
@[reducible] noncomputable def pntOrder (H : LinS T) : LinearOrder (Pnt T) where
  le a b := a = b ∨ PLt T a.v b.v
  lt a b := PLt T a.v b.v
  le_refl a := .inl rfl
  le_trans a b c h g := by
    rcases h with rfl | h
    · exact g
    rcases g with rfl | g
    · exact .inr h
    right
    have s := H.s; have t := H.tr
    rcases h with h | h | h <;> rcases g with g | g | g
    · exact .inl (t _ _ _ h g)
    · exact .inr (.inl ⟨(s _ _ h).1, g.2⟩)
    · exact absurd (s _ _ h).2 g.1
    · exact absurd (s _ _ g).1 h.2
    · exact absurd g.1 h.2
    · exact .inr (.inl ⟨h.1, g.2.1⟩)
    · exact absurd (s _ _ g).1 h.2.1
    · exact absurd g.1 h.2.1
    · exact .inr (.inr ⟨h.1, g.2.1, h.2.2.trans g.2.2⟩)
  lt_iff_le_not_ge a b := by
    have key : ∀ a b : ℕ, PLt T a b → PLt T b a → False := by
      intro a b h g
      have s := H.s; have t := H.tr
      rcases h with h | h | h <;> rcases g with g | g | g
      · exact H.irr _ (t _ _ _ h g)
      · exact g.2 (s _ _ h).1
      · exact g.1 (s _ _ h).2
      · exact h.2 (s _ _ g).1
      · exact h.2 g.1
      · exact g.2.1 h.1
      · exact h.1 (s _ _ g).2
      · exact h.2.1 g.1
      · exact absurd h.2.2 (not_lt.2 g.2.2.le)
    have irr : ∀ a, ¬ PLt T a a := fun a h => key a a h h
    exact ⟨fun h => ⟨.inr h, fun g => g.elim (fun e => irr _ (e ▸ h)) (key _ _ h)⟩, fun ⟨h, g⟩ => h.resolve_left fun e => g (.inl e.symm)⟩
  le_antisymm a b h g := by
    rcases h with h | h
    · exact h
    rcases g with g | g
    · exact g.symm
    exfalso
    have s := H.s; have t := H.tr
    rcases h with h | h | h <;> rcases g with g | g | g
    · exact H.irr _ (t _ _ _ h g)
    · exact g.2 (s _ _ h).1
    · exact g.1 (s _ _ h).2
    · exact h.2 (s _ _ g).1
    · exact h.2 g.1
    · exact g.2.1 h.1
    · exact h.1 (s _ _ g).2
    · exact h.2.1 g.1
    · exact absurd h.2.2 (not_lt.2 g.2.2.le)
  le_total a b := by
    by_cases ha : T.E a.v <;> by_cases hb : T.E b.v
    · rcases H.tot _ _ ha hb with h | h | h
      · exact .inl (.inl (Pnt.ext' h))
      · exact .inl (.inr (.inl h))
      · exact .inr (.inr (.inl h))
    · exact .inl (.inr (.inr (.inl ⟨ha, hb⟩)))
    · exact .inr (.inr (.inr (.inl ⟨hb, ha⟩)))
    · rcases lt_trichotomy a.v b.v with h | h | h
      · exact .inl (.inr (.inr (.inr ⟨ha, hb, h⟩)))
      · exact .inl (.inl (Pnt.ext' h))
      · exact .inr (.inr (.inr (.inr ⟨hb, ha, h⟩)))
  toDecidableLE := Classical.decRel _

class Lin (T : Sr ℕ) : Prop where
  out : LinS T
noncomputable instance [h : Lin T] : LinearOrder (Pnt T) := pntOrder h.out

/-- The list with the number c, as a list of points. -/
def tl (T : Sr ℕ) (c : ℕ) : List (Pnt T) := (L c).map Pnt.mk

theorem tl_surj (l : List (Pnt T)) : ∃ c, tl T c = l := ⟨Encodable.encode (l.map Pnt.v), by
  unfold tl; rw [L_encode, List.map_map]; exact List.map_id' l⟩
theorem tl_inj {c d : ℕ} (h : tl T c = tl T d) : c = d := by
  have := congrArg (List.map Pnt.v) h
  unfold tl at this
  rw [List.map_map, List.map_map, show Pnt.v ∘ (Pnt.mk : ℕ → Pnt T) = id from rfl, List.map_id, List.map_id] at this
  exact (Denumerable.eqv (List ℕ)).symm.injective this
theorem tl_sg (x : ℕ) : tl T (Ops.sg x) = [⟨x⟩] := by show (L (sgl x)).map _ = _; rw [L_sg]; rfl
theorem mem_tl {a : Pnt T} {c : ℕ} : a ∈ tl T c ↔ me a.v c := by
  unfold tl me
  rw [List.mem_map]
  exact ⟨fun ⟨x, h, e⟩ => by rw [← e]; exact h, fun h => ⟨_, h, rfl⟩⟩

/-- Lexicographic order by the first difference. -/
theorem lex_iff {A : Type*} [LinearOrder A] (z : A) : ∀ l l' : List A, l < l' ↔ ∃ i, (∀ j, j < i → l.getD j z = l'.getD j z) ∧ i < l'.length ∧
    (i = l.length ∨ (i < l.length ∧ l.getD i z < l'.getD i z))
  | [], [] => by simp
  | [], b :: l' => by simp only [List.nil_lt_cons, true_iff]; exact ⟨0, by simp, by simp, .inl rfl⟩
  | a :: l, [] => by simp
  | a :: l, b :: l' => by
    rw [List.cons_lt_cons_iff, lex_iff z l l']
    constructor
    · rintro (h | ⟨rfl, i, h1, h2, h3⟩)
      · exact ⟨0, by simp, by simp, .inr ⟨by simp, by simpa using h⟩⟩
      · refine ⟨i + 1, fun j hj => ?_, by simpa using h2, h3.imp (by simp) (by simp)⟩
        cases j with
        | zero => rfl
        | succ j => simpa using h1 j (by omega)
    · rintro ⟨i, h1, h2, h3⟩
      cases i with
      | zero =>
        rcases h3 with h3 | ⟨-, h3⟩
        · simp at h3
        · exact .inl (by simpa using h3)
      | succ i =>
        refine .inr ⟨by simpa using h1 0 (by omega), i, fun j hj => ?_, by simpa using h2, h3.imp (by simp) (by simp)⟩
        simpa using h1 (j + 1) (by omega)

/-- All entries are points. -/
def Pts (T : Sr ℕ) (c : ℕ) : Prop := ∀ i, i < ln c → T.E (gt c i)

theorem Pts.mem {c : ℕ} (h : Pts T c) {a : Pnt T} (ha : a ∈ tl T c) : T.E a.v := by
  obtain ⟨i, h1, h2⟩ := me_iff.1 (mem_tl.1 ha)
  exact h2 ▸ h i h1
theorem ent_sg {x : ℕ} (h : T.E x) : Pts T (sgl x) := by
  intro i hi; unfold ln gt at *; rw [L_sg] at *
  have : i = 0 := by simpa using hi
  subst this; exact h

theorem tl_getD (c i : ℕ) : (tl T c).getD i ⟨0⟩ = ⟨gt c i⟩ := by
  unfold tl gt
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (L c)[i]? <;> rfl

variable [H : Lin T]

theorem lt_iff {a b : ℕ} (ha : T.E a) (hb : T.E b) : (⟨a⟩ : Pnt T) < ⟨b⟩ ↔ T.lt a b :=
  ⟨fun h => h.elim id fun h => h.elim (fun h => absurd hb h.2) fun h => absurd ha h.1, .inl⟩

theorem LL_iff {c c' : ℕ} (h : Pts T c) (h' : Pts T c') : LL T.lt c c' ↔ tl T c < tl T c' := by
  rw [lex_iff ⟨0⟩]
  simp only [tl_getD]
  have e : ∀ c, (tl T c).length = ln c := fun c => List.length_map _
  rw [e, e]
  refine exists_congr fun i => and_congr (forall_congr' fun j => imp_congr Iff.rfl ⟨fun h => congrArg _ h, fun h => congrArg Pnt.v h⟩) (and_congr_right fun h1 =>
    or_congr Iff.rfl (and_congr_right fun h2 => (lt_iff (h _ h2) (h' _ h1)).symm))

theorem LE_iff {c c' : ℕ} (h : Pts T c) (h' : Pts T c') : LE T.lt c c' ↔ tl T c ≤ tl T c' := by
  rw [le_iff_eq_or_lt, ← LL_iff h h']
  exact or_congr ⟨fun e => e ▸ rfl, tl_inj⟩ Iff.rfl

theorem PT_iff {c : ℕ} : PT T c ↔ RoadFree.Pt {a : Pnt T | T.E a.v} (tl T c) := by
  have e : (tl T c).length = ln c := List.length_map _
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun a ha => Pts.mem h1 ha, List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_⟩
    have g : ∀ i (h : i < (tl T c).length), (tl T c)[i] = ⟨gt c i⟩ := fun i h => by rw [← tl_getD, List.getD_eq_getElem _ _ h]
    rw [g, g]
    exact (h2 i j (show j < ln c from e ▸ hj) hij).imp (fun h => congrArg _ h) .inl
  · rintro ⟨h1, h2⟩
    have g1 : Pts T c := fun i hi => h1 ⟨gt c i⟩ (mem_tl.2 (me_iff.2 ⟨i, hi, rfl⟩))
    refine ⟨g1, fun i j hj hij => ?_⟩
    have g : ∀ i (h : i < (tl T c).length), (tl T c)[i] = ⟨gt c i⟩ := fun i h => by rw [← tl_getD, List.getD_eq_getElem _ _ h]
    have := List.pairwise_iff_getElem.1 h2 i j (e ▸ lt_trans hij hj) (e ▸ hj) hij
    rw [g, g] at this
    exact this.imp (fun h => congrArg Pnt.v h) (lt_iff (g1 _ hj) (g1 _ (lt_trans hij hj))).1

end points

/-! ### 4. On ℕ: the insertion is that of `RoadFree` -/

/-- Only the order of the entries counts. -/
theorem LL_mono {α : Type} [o : Ops α] {r r' : α → α → Prop} {c c' : α} (h : ∀ i, o.lt i (o.ln c) → o.lt i (o.ln c') → r (o.gt c i) (o.gt c' i) → r' (o.gt c i) (o.gt c' i))
    (g : LL r c c') : LL r' c c' := by
  obtain ⟨i, h1, h2, h3⟩ := g
  exact ⟨i, h1, h2, h3.imp_right fun h3 => ⟨h3.1, h i h3.1 h2 h3.2⟩⟩
theorem LE_mono {α : Type} [o : Ops α] {r r' : α → α → Prop} {c c' : α} (h : ∀ i, o.lt i (o.ln c) → o.lt i (o.ln c') → r (o.gt c i) (o.gt c' i) → r' (o.gt c i) (o.gt c' i))
    (g : LE r c c') : LE r' c c' := g.imp_right (LL_mono h)

section bridge
variable {S : Sr ℕ} {Q : ℕ}

theorem nw_iff {x : ℕ} : nw Q x ↔ ∃ i, i < ln (gt Q 1) ∧ gt (gt Q 1) i = x := me_iff
theorem ql_nw {x y : ℕ} (h : ql Q x y) : nw Q x ∧ nw Q y := by
  obtain ⟨i, j, h1, h2, h3, h4⟩ := h
  exact ⟨nw_iff.2 ⟨i, lt_trans h1 h2, h3⟩, nw_iff.2 ⟨j, h2, h4⟩⟩

theorem ins_lin (hL : LinS S) (hO : Ok S Q) : LinS (Ins S Q) := by
  have hn := hO.new
  have hd := hO.hd
  have hs := hL.s
  have qt : ∀ x y z, ql Q x y → ql Q y z → ql Q x z := by
    rintro x y z ⟨i, j, h1, h2, h3, h4⟩ ⟨i', j', h1', h2', h3', h4'⟩
    have : j = i' := by
      rcases lt_trichotomy j i' with h | h | h
      · exact absurd (h4.trans h3'.symm) (hO.inj _ _ h (lt_trans h1' h2'))
      · exact h
      · exact absurd (h3'.trans h4.symm) (hO.inj _ _ h h2)
    subst this
    exact ⟨i, j', lt_trans h1 h1', h2', h3, h4'⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro x y (h | ⟨h, g⟩ | ⟨h, g⟩ | h)
    · exact ⟨.inl (hs _ _ h).1, .inl (hs _ _ h).2⟩
    · exact ⟨.inl (hs _ _ g).1, .inr h⟩
    · exact ⟨.inr h, .inl (g.elim (fun e => e ▸ hd) fun g => (hs _ _ g).2)⟩
    · exact ⟨.inr (ql_nw h).1, .inr (ql_nw h).2⟩
  · rintro x (h | ⟨h, g⟩ | ⟨h, g⟩ | h)
    · exact hL.irr _ h
    · exact hn _ h (hs _ _ g).1
    · exact hn _ h (g.elim (fun e => e ▸ hd) fun g => (hs _ _ g).2)
    · obtain ⟨i, j, h1, h2, h3, h4⟩ := h
      exact hO.inj _ _ h1 h2 (h3.trans h4.symm)
  · rintro x y z (h | ⟨h, g⟩ | ⟨h, g⟩ | h) (h' | ⟨h', g'⟩ | ⟨h', g'⟩ | h')
    · exact .inl (hL.tr _ _ _ h h')
    · exact .inr (.inl ⟨h', hL.tr _ _ _ h g'⟩)
    · exact absurd (hs _ _ h).2 (hn _ h')
    · exact absurd (hs _ _ h).2 (hn _ (ql_nw h').1)
    · exact absurd (hs _ _ h').1 (hn _ h)
    · exact absurd (hs _ _ g').1 (hn _ h)
    · exact .inl (g'.elim (fun e => e ▸ g) fun g' => hL.tr _ _ _ g g')
    · exact .inr (.inl ⟨(ql_nw h').2, g⟩)
    · exact .inr (.inr (.inl ⟨h, .inr (g.elim (fun e => e ▸ h') fun g => hL.tr _ _ _ g h')⟩))
    · exact absurd (g.elim (fun e => e ▸ g') fun g => hL.tr _ _ _ g g') (hL.irr _)
    · exact absurd (g.elim (fun e => e ▸ hd) fun g => (hs _ _ g).2) (hn _ h')
    · exact absurd (g.elim (fun e => e ▸ hd) fun g => (hs _ _ g).2) (hn _ (ql_nw h').1)
    · exact absurd (hs _ _ h').1 (hn _ (ql_nw h).2)
    · exact absurd (hs _ _ g').1 (hn _ (ql_nw h).2)
    · exact .inr (.inr (.inl ⟨(ql_nw h).1, g'⟩))
    · exact .inr (.inr (.inr (qt _ _ _ h h')))
  · rintro x y (h | h) (g | g)
    · exact (hL.tot _ _ h g).imp_right (Or.imp .inl .inl)
    · rcases hL.tot _ _ h hd with e | e | e
      · exact .inr (.inr (.inr (.inr (.inl ⟨g, .inl e⟩))))
      · exact .inr (.inl (.inr (.inl ⟨g, e⟩)))
      · exact .inr (.inr (.inr (.inr (.inl ⟨g, .inr e⟩))))
    · rcases hL.tot _ _ g hd with e | e | e
      · exact .inr (.inl (.inr (.inr (.inl ⟨h, .inl e⟩))))
      · exact .inr (.inr (.inr (.inl ⟨h, e⟩)))
      · exact .inr (.inl (.inr (.inr (.inl ⟨h, .inr e⟩))))
    · obtain ⟨i, h1, h2⟩ := nw_iff.1 h
      obtain ⟨j, h3, h4⟩ := nw_iff.1 g
      rcases lt_trichotomy i j with e | e | e
      · exact .inr (.inl (.inr (.inr (.inr ⟨i, j, e, h3, h2, h4⟩))))
      · exact .inl (by rw [← h2, ← h4, e])
      · exact .inr (.inr (.inr (.inr (.inr ⟨j, i, e, h1, h4, h2⟩))))

variable (S Q)
abbrev PQ := Pnt (Ins S Q)
/-- The new points. -/
def pw (i : Fin (ln (gt Q 1))) : PQ S Q := ⟨gt (gt Q 1) i⟩
open Classical in
/-- A point is new or a parameter. -/
noncomputable def cv (a : PQ S Q) : PQ S Q ⊕ₗ Fin (ln (gt Q 1)) :=
  if h : ∃ i, pw S Q i = a then RoadFree.ir h.choose else RoadFree.il a

theorem ev_cv (a : PQ S Q) : RoadFree.ev id (pw S Q) (cv S Q a) = a := by
  unfold cv; split_ifs with h
  · exact h.choose_spec
  · rfl
theorem map_cv (l : List (PQ S Q)) : (l.map (cv S Q)).map (RoadFree.ev id (pw S Q)) = l := by
  rw [List.map_map]; exact (List.map_congr_left fun a _ => ev_cv S Q a).trans (List.map_id l)
variable {S Q}
theorem pw_iff {a : PQ S Q} : nw Q a.v ↔ ∃ i, pw S Q i = a := by
  rw [nw_iff]
  exact ⟨fun ⟨i, h, e⟩ => ⟨⟨i, h⟩, Pnt.ext' e⟩, fun ⟨i, e⟩ => ⟨i, i.2, congrArg Pnt.v e⟩⟩
theorem cv_old {a : PQ S Q} (h : ¬ nw Q a.v) : cv S Q a = RoadFree.il a := dif_neg fun g => h (pw_iff.2 g)

variable (S Q) in
/-- The structure with all relations 1 that follow. -/
def KS [Lin (Ins S Q)] : RoadFree.Str (PQ S Q) where
  E := {a | S.E a.v}
  R1 a l := RoadFree.Pt {a : PQ S Q | S.E a.v} l ∧ [a] < l ∧ ∃ t, S.R1 a.v t ∧ l ≤ tl _ t
  R2 a b := S.R2 a.v b.v
  G := {a | S.G a.v}

theorem fin1 : {p : Fin (ln (gt Q 1)) × List (PQ S Q ⊕ₗ Fin (ln (gt Q 1))) | ∃ t, p1 Q (pw S Q p.1).v t ∧ p.2 = (tl _ t).map (cv S Q)}.Finite := by
  refine ((Set.finite_univ (α := Fin (ln (gt Q 1)))).prod ((L (gt Q 2)).toFinset.finite_toSet.image fun z => (tl _ z.unpair.2).map (cv S Q))).subset ?_
  rintro ⟨i, l⟩ ⟨t, h, rfl⟩
  exact ⟨trivial, Nat.pair _ t, by rw [Finset.mem_coe, List.mem_toFinset]; exact h, by simp⟩
theorem finx : {p : PQ S Q × Fin (ln (gt Q 1)) | px Q p.1.v (pw S Q p.2).v}.Finite := by
  refine (((L (gt Q 4)).toFinset.finite_toSet.image fun z => (⟨z.unpair.1⟩ : PQ S Q)).prod (Set.finite_univ (α := Fin (ln (gt Q 1))))).subset ?_
  rintro ⟨x, i⟩ h
  exact ⟨⟨Nat.pair x.v _, by rw [Finset.mem_coe, List.mem_toFinset]; exact h, by simp⟩, trivial⟩

open Classical in
variable (S Q) in
noncomputable def PT' : RoadFree.Tm (PQ S Q) where
  n := ln (gt Q 1)
  P1 := (fin1 (S := S)).toFinset
  P2 := Finset.univ.filter fun p => p2 Q (pw S Q p.1).v (pw S Q p.2).v
  Px := (finx (S := S)).toFinset
open Classical in
variable (S Q) in
noncomputable def mT : Finset (Fin (PT' S Q).n) := Finset.univ.filter fun i => mu Q (pw S Q i).v

theorem m1 {i t} : (i, t) ∈ (PT' S Q).P1 ↔ ∃ c, p1 Q (pw S Q i).v c ∧ t = (tl _ c).map (cv S Q) := Set.Finite.mem_toFinset _
theorem m2 {i j} : (i, j) ∈ (PT' S Q).P2 ↔ p2 Q (pw S Q i).v (pw S Q j).v := by
  classical exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
theorem mx {x i} : (x, i) ∈ (PT' S Q).Px ↔ px Q x.v (pw S Q i).v := Set.Finite.mem_toFinset _
theorem mm {i} : i ∈ mT S Q ↔ mu Q (pw S Q i).v := by
  classical exact Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

theorem oldE {S : Sr ℕ} {Q x : ℕ} (h : S.E x) : (Ins S Q).E x := .inl h

variable (S Q) in
/-- d -/
abbrev dd : PQ S Q := ⟨gt Q 0⟩

section
variable [H : Lin (Ins S Q)] (hS : LwF S) (hL : LinS S) (hO : Ok S Q)
include hO

theorem pw_new (i) : nw Q (pw S Q i).v := pw_iff.2 ⟨i, rfl⟩
theorem pw_E (i) : (Ins S Q).E (pw S Q i).v := .inr (pw_iff.2 ⟨i, rfl⟩)

theorem pw_mono : StrictMono (pw S Q) := fun i j h => .inl (.inr (.inr (.inr ⟨i, j, h, j.2, rfl, rfl⟩)))
theorem ql_iff {i j} : ql Q (pw S Q i).v (pw S Q j).v ↔ i < j := by
  refine ⟨fun h => ?_, fun h => ⟨i, j, h, j.2, rfl, rfl⟩⟩
  have : pw S Q i < pw S Q j := .inl (.inr (.inr (.inr h)))
  exact (pw_mono hO).lt_iff_lt.1 this
theorem cv_new (i) : cv S Q (pw S Q i) = RoadFree.ir i := by
  have h : ∃ j, pw S Q j = pw S Q i := ⟨i, rfl⟩
  have e : cv S Q (pw S Q i) = RoadFree.ir h.choose := dif_pos h
  rw [e, (pw_mono hO).injective h.choose_spec]

/-- For old points the order is that of S. -/
theorem lt_old {x y : ℕ} (hx : S.E x) (hy : S.E y) : (Ins S Q).lt x y ↔ S.lt x y := by
  refine ⟨?_, .inl⟩
  rintro (h | ⟨h, -⟩ | ⟨h, -⟩ | h)
  · exact h
  · exact absurd hy (hO.new _ h)
  · exact absurd hx (hO.new _ h)
  · exact absurd hx (hO.new _ (ql_nw h).1)
theorem pos_ : RoadFree.Pos (KS S Q) (dd S Q) (pw S Q) :=
  ⟨pw_mono hO, fun i => .inl (.inr (.inr (.inl ⟨pw_new hO i, .inl rfl⟩))), fun e he h i => .inl (.inr (.inl ⟨pw_new hO i,
    (lt_old hO he hO.hd).1 ((lt_iff (oldE he) (oldE hO.hd)).1 h)⟩))⟩

include hL
theorem cv_mono : ∀ x ∈ {a : PQ S Q | nw Q a.v ∨ S.lt a.v (gt Q 0)}, ∀ y ∈ {a : PQ S Q | nw Q a.v ∨ S.lt a.v (gt Q 0)}, x < y → cv S Q x < cv S Q y := by
  rintro x (hx | hx) y (hy | hy) h
  · obtain ⟨i, rfl⟩ := pw_iff.1 hx
    obtain ⟨j, rfl⟩ := pw_iff.1 hy
    rw [cv_new hO, cv_new hO]
    exact Sum.Lex.inr_lt_inr_iff.2 ((pw_mono hO).lt_iff_lt.1 h)
  · obtain ⟨i, rfl⟩ := pw_iff.1 hx
    exact absurd h (lt_asymm ((pos_ hO).gt y (hL.s _ _ hy).1 ((lt_iff (oldE (hL.s _ _ hy).1) (oldE hO.hd)).2 (.inl hy)) i))
  · obtain ⟨j, rfl⟩ := pw_iff.1 hy
    rw [cv_new hO, cv_old fun h => hO.new _ h (hL.s _ _ hx).1]
    exact Sum.Lex.inl_lt_inr _ _
  · rw [cv_old fun h => hO.new _ h (hL.s _ _ hx).1, cv_old fun h => hO.new _ h (hL.s _ _ hy).1]
    exact Sum.Lex.inl_lt_inl_iff.2 h
omit hL

theorem ent1 {x t : ℕ} (h : p1 Q x t) : Pts (Ins S Q) t := (hO.s1 _ _ h).2.1.1
theorem par1 {x t : ℕ} (h : p1 Q x t) : ∀ a ∈ tl (Ins S Q) t, a ∈ {a : PQ S Q | nw Q a.v ∨ S.lt a.v (gt Q 0)} := by
  intro a ha
  obtain ⟨i, h1, h2⟩ := me_iff.1 (mem_tl.1 ha)
  have := hO.par _ _ _ h h1
  rwa [show Ops.gt t i = a.v from h2] at this

include hL in
theorem le1 {j} {x t : ℕ} (h : p1 Q x t) : [RoadFree.ir j] ≤ (tl (Ins S Q) t).map (cv S Q) ↔ LE (Ins S Q).lt (sgl (pw S Q j).v) t := by
  rw [LE_iff (ent_sg (pw_E hO j)) (ent1 hO h), ← RoadFree.map_le_iff (cv_mono hL hO) (l := tl _ (sgl (pw S Q j).v)) (l' := tl _ t) ?_ (par1 hO h)]
  · rw [show tl (Ins S Q) (sgl (pw S Q j).v) = [pw S Q j] from tl_sg _, List.map_singleton, cv_new hO]
  · rw [show tl (Ins S Q) (sgl (pw S Q j).v) = [pw S Q j] from tl_sg _]
    intro e he; rw [List.mem_singleton.1 he]; exact .inl (pw_new hO j)

theorem via_iff {x : PQ S Q} {i} : RoadFree.Via (KS S Q) (PT' S Q) x i ↔ vi S Q x.v (pw S Q i).v :=
  ⟨fun ⟨y, h, g⟩ => ⟨y.v, h.imp_left (congrArg Pnt.v), mx.1 g⟩, fun ⟨y, h, g⟩ => ⟨⟨y⟩, h.imp_left Pnt.ext', mx.2 g⟩⟩

theorem le_old {c c' : ℕ} (h : Pts S c) (h' : Pts S c') : tl (Ins S Q) c ≤ tl _ c' ↔ LE S.lt c c' := by
  rw [← LE_iff (T := Ins S Q) (fun i hi => oldE (h i hi)) (fun i hi => oldE (h' i hi))]
  exact ⟨LE_mono fun i h1 h2 => (lt_old hO (h i h1) (h' i h2)).1, LE_mono fun i h1 h2 => .inl⟩
theorem ltl_old {c c' : ℕ} (h : Pts S c) (h' : Pts S c') : tl (Ins S Q) c < tl _ c' ↔ LL S.lt c c' := by
  rw [← LL_iff (T := Ins S Q) (fun i hi => oldE (h i hi)) (fun i hi => oldE (h' i hi))]
  exact ⟨LL_mono fun i h1 h2 => (lt_old hO (h i h1) (h' i h2)).1, LL_mono fun i h1 h2 => .inl⟩
theorem pt_old {c : ℕ} (h : PT S c) : RoadFree.Pt {a : PQ S Q | S.E a.v} (tl _ c) := by
  have g : PT (Ins S Q) c := ⟨fun i hi => .inl (h.1 i hi), fun i j hj hij => (h.2 i j hj hij).imp_right .inl⟩
  refine ⟨fun a ha => ?_, (PT_iff.1 g).2⟩
  obtain ⟨i, h1, h2⟩ := me_iff.1 (mem_tl.1 ha)
  have := h.1 i h1
  rwa [show Ops.gt c i = a.v from h2] at this

include hS in
/-- From a relation of S one of K. -/
theorem r1_of {x t : ℕ} (h : S.R1 x t) : (KS S Q).R1 ⟨x⟩ (tl _ t) := by
  obtain ⟨h1, h2, h3⟩ := hS.s1 _ _ h
  refine ⟨pt_old hO h2, ?_, t, h, le_rfl⟩
  have := (ltl_old hO (ent_sg h1) h2.1).2 h3
  rwa [show tl (Ins S Q) (sgl x) = [⟨x⟩] from tl_sg _] at this

theorem sg_le {y t : ℕ} (hy : S.E y) (ht : Pts S t) : [(⟨y⟩ : PQ S Q)] ≤ tl _ t ↔ LE S.lt (sgl y) t := by
  rw [← le_old hO (ent_sg hy) ht, show tl (Ins S Q) (sgl y) = [⟨y⟩] from tl_sg _]
theorem lt_KE {x y : PQ S Q} (hx : S.E x.v) (hy : S.E y.v) : x < y ↔ S.lt x.v y.v := (lt_iff (oldE hx) (oldE hy)).trans (lt_old hO hx hy)

include hS in
theorem K_laws : RoadFree.Laws (KS S Q) := by
  have e1 : ∀ {x l}, S.R1 x l → Pts S l := fun h => (hS.s1 _ _ h).2.1.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro x l ⟨h1, h2, t, h3, -⟩
    exact ⟨(hS.s1 _ _ h3).1, h1, h2⟩
  · intro x y h
    obtain ⟨h1, h2, h3⟩ := hS.s2 _ _ h
    exact ⟨h1, h2, (lt_KE hO h1 h2).2 h3⟩
  · rintro x l t ⟨-, -, t', h, h'⟩ h2 h3 h4
    exact ⟨h2, h3, t', h, h4.trans h'⟩
  · intro x y h
    have := r1_of hS hO (hS.sub _ _ h)
    rwa [show tl (Ins S Q) (Ops.sg y.v) = [y] from tl_sg _] at this
  · rintro x y l ⟨h1, h2, t, h3, h4⟩ ⟨h5, h6, t', h7, h8⟩
    have hy := (hS.s1 _ _ h7).1
    have hx := (hS.s1 _ _ h3).1
    exact ⟨h5, h2.trans h6, t', hS.tr1 _ _ _ _ h3 ((lt_KE hO hx hy).1 (RoadFree.single_lt_single.1 h2)) ((sg_le hO hy (e1 h3)).1 h4) h7, h8⟩
  · exact fun h g => hS.tr2 _ _ _ h g
  · rintro x y z h ⟨h1, h2, t, h3, h4⟩ h5
    obtain ⟨hx, hz, -⟩ := hS.s2 _ _ h
    have hy := (hS.s1 _ _ h3).1
    exact hS.mix _ _ _ _ h h3 ((sg_le hO hz (e1 h3)).1 h4) ((lt_KE hO hx hy).1 h5) ((lt_KE hO hy hz).1 (RoadFree.single_lt_single.1 h2))

include hL in
theorem par_iff {x : PQ S Q} (hS : LwF S) (h : (PT' S Q).Par x) : S.lt x.v (gt Q 0) := by
  rcases h with ⟨i, h⟩ | ⟨i, t, h, g⟩
  · exact (hS.s2 _ _ (hO.sx _ _ (mx.1 h)).2).2.2
  · obtain ⟨c, h1, rfl⟩ := m1.1 h
    obtain ⟨a, ha, e⟩ := List.mem_map.1 g
    rcases par1 hO h1 a ha with h2 | h2
    · obtain ⟨j, rfl⟩ := pw_iff.1 h2
      rw [cv_new hO] at e; cases e
    · rw [cv_old fun h => hO.new _ h (hL.s _ _ h2).1] at e
      cases e; exact h2

include hS hL in
theorem K_clo : RoadFree.Clo (KS S Q) (PT' S Q) := by
  have l1 := @le1 S Q H hL hO
  refine ⟨fun x h => (hL.s _ _ (par_iff hL hO hS h)).1, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro i t h
    obtain ⟨c, h1, rfl⟩ := m1.1 h
    obtain ⟨-, h2, h3⟩ := hO.s1 _ _ h1
    constructor
    · exact List.pairwise_map.2 (((PT_iff (T := Ins S Q) (c := c)).1 h2).2.imp_of_mem fun {a b} ha hb hab =>
        (show b ≤ a from hab).lt_or_eq.elim (fun h => (cv_mono hL hO _ (par1 hO h1 _ hb) _ (par1 hO h1 _ ha) h).le) fun h => (congrArg _ h).le)
    · have := (LL_iff (ent_sg (pw_E hO i)) (ent1 hO h1)).1 h3
      rw [show tl (Ins S Q) (sgl (pw S Q i).v) = [pw S Q i] from tl_sg _] at this
      have := RoadFree.map_lt_on (cv_mono hL hO) (l := [pw S Q i]) (by
        intro e he; rw [List.mem_singleton.1 he]; exact .inl (pw_new hO i)) (par1 hO h1) this
      rwa [List.map_singleton, cv_new hO] at this
  · rintro i j t t' h h' hij hle
    obtain ⟨c, h1, rfl⟩ := m1.1 h
    obtain ⟨c', h1', rfl⟩ := m1.1 h'
    obtain ⟨u, h2, h3⟩ := hO.c2 _ _ _ _ h1 h1' ((ql_iff hO).2 hij) ((l1 h1).1 hle)
    exact ⟨_, m1.2 ⟨u, h2, rfl⟩, (RoadFree.map_le_iff (cv_mono hL hO) (par1 hO h1') (par1 hO h2)).2 ((LE_iff (ent1 hO h1') (ent1 hO h2)).1 h3)⟩
  · intro i j h
    obtain ⟨h1, t, h2, h3⟩ := hO.s2 _ _ (m2.1 h)
    exact ⟨(ql_iff hO).1 h1, _, m1.2 ⟨t, h2, rfl⟩, (l1 h2).2 h3⟩
  · exact fun h g => m2.2 (hO.c4 _ _ _ (m2.1 h) (m2.1 g))
  · intro i j k t h h1 h2 h3 h4
    obtain ⟨c, h5, rfl⟩ := m1.1 h3
    exact m2.2 (hO.c5 _ _ _ _ (m2.1 h) ((ql_iff hO).2 h1) ((ql_iff hO).2 h2) h5 ((l1 h5).1 h4))
  · exact fun h g => (via_iff hO).2 (hO.c7 _ _ _ (mx.1 h) (m2.1 g))
  · intro x i j t h h1 h2 h3
    obtain ⟨c, h5, rfl⟩ := m1.1 h2
    exact (via_iff hO).2 (hO.c8 _ _ _ _ (mx.1 h) ((ql_iff hO).2 h1) h5 ((l1 h5).1 h3))

include hS hL in
theorem K_fit : RoadFree.Fit (KS S Q) (dd S Q) (PT' S Q) (mT S Q) := by
  refine ⟨hO.hd, fun x h => .inl (.inl (par_iff hL hO hS h)), fun h => (hO.sx _ _ (mx.1 h)).2, ?_, ?_, ?_⟩
  · intro i j t h h1 h2 h3
    obtain ⟨c, h5, rfl⟩ := m1.1 h2
    exact mm.2 (hO.f9 _ _ _ (mm.1 h) ((ql_iff hO).2 h1) h5 ((le1 hL hO h5).1 h3))
  · exact fun h g => (via_iff hO).2 (hO.f10 _ _ (mm.1 h) g)
  · exact fun h h1 h2 h3 => m2.2 (hO.f5 _ _ _ (m2.1 h) ((ql_iff hO).2 h1) ((ql_iff hO).2 h2) (mm.1 h3))

/-- The insertion of `RoadFree`. -/
noncomputable abbrev IK (S : Sr ℕ) (Q : ℕ) [Lin (Ins S Q)] := RoadFree.ins (KS S Q) (dd S Q) (PT' S Q) (mT S Q) (pw S Q)

omit hO in
theorem E_eq : (KS S Q).E ∪ Set.range (pw S Q) = {a | (Ins S Q).E a.v} := by
  ext a
  exact or_congr Iff.rfl pw_iff.symm

include hS in
theorem R1_iff {x l : ℕ} : (IK S Q).R1 ⟨x⟩ (tl _ l) ↔ (Ins S Q).R1 x l := by
  show (RoadFree.Pt ((KS S Q).E ∪ Set.range (pw S Q)) _ ∧ _ ∧ _) ↔ _
  rw [E_eq, ← PT_iff]
  refine and_congr_right fun hl => ?_
  have e1 : ∀ {x t}, S.R1 x t → Pts (Ins S Q) t := fun h i hi => .inl ((hS.s1 _ _ h).2.1.1 i hi)
  have key : ∀ x, (∃ t, (KS S Q).R1 ⟨x⟩ t ∧ tl _ l ≤ t) ↔ ∃ t, S.R1 x t ∧ LE (Ins S Q).lt l t := fun x =>
    ⟨fun ⟨t, ⟨_, _, t', h, h'⟩, g⟩ => ⟨t', h, (LE_iff hl.1 (e1 h)).2 (g.trans h')⟩, fun ⟨t, h, g⟩ => ⟨_, r1_of hS hO h, (LE_iff hl.1 (e1 h)).1 g⟩⟩
  have hd : tl (Ins S Q) l ≤ [dd S Q] ↔ LE (Ins S Q).lt l (sgl (gt Q 0)) := by
    have := (LE_iff hl.1 (ent_sg (x := gt Q 0) (oldE hO.hd))).symm
    rwa [show tl (Ins S Q) (sgl (gt Q 0)) = [dd S Q] from tl_sg _] at this
  have fst : (Ins S Q).E x → ([(⟨x⟩ : PQ S Q)] < tl _ l ↔ LL (Ins S Q).lt (sgl x) l) := fun h => by
    rw [LL_iff (ent_sg h) hl.1, show tl (Ins S Q) (sgl x) = [⟨x⟩] from tl_sg _]
  have snd : ((⟨x⟩ : PQ S Q) ∈ (KS S Q).E ∧ (∃ t, (KS S Q).R1 ⟨x⟩ t ∧ tl _ l ≤ t) ∨ ∃ i, (⟨x⟩ : PQ S Q) = pw S Q i ∧
      ((∃ t, (i, t) ∈ (PT' S Q).P1 ∧ tl _ l ≤ t.map (RoadFree.ev id (pw S Q))) ∨ (i ∈ mT S Q ∧ (tl _ l ≤ [dd S Q] ∨ ∃ t, (KS S Q).R1 (dd S Q) t ∧ tl _ l ≤ t)))) ↔
      ((S.E x ∧ ∃ t, S.R1 x t ∧ LE (InsL S Q) l t) ∨ (nw Q x ∧ ((∃ t, p1 Q x t ∧ LE (InsL S Q) l t) ∨
        (mu Q x ∧ (LE (InsL S Q) l (sgl (gt Q 0)) ∨ ∃ t, S.R1 (gt Q 0) t ∧ LE (InsL S Q) l t))))) := by
    refine or_congr (and_congr Iff.rfl (key x)) ?_
    have in1 : ∀ i, (∃ t, (i, t) ∈ (PT' S Q).P1 ∧ tl _ l ≤ t.map (RoadFree.ev id (pw S Q))) ↔ ∃ t, p1 Q (pw S Q i).v t ∧ LE (InsL S Q) l t := fun i => by
      constructor
      · rintro ⟨t, h, g⟩
        obtain ⟨c, h1, rfl⟩ := m1.1 h
        rw [map_cv] at g
        exact ⟨c, h1, (LE_iff hl.1 (ent1 hO h1)).2 g⟩
      · rintro ⟨c, h1, g⟩
        exact ⟨_, m1.2 ⟨c, h1, rfl⟩, by rw [map_cv]; exact (LE_iff hl.1 (ent1 hO h1)).1 g⟩
    constructor
    · rintro ⟨i, e, h⟩
      obtain rfl : x = (pw S Q i).v := congrArg Pnt.v e
      exact ⟨pw_new hO i, h.imp (in1 i).1 (And.imp mm.1 (Or.imp hd.1 (key _).1))⟩
    · rintro ⟨h, g⟩
      obtain ⟨i, e⟩ := pw_iff.1 (show nw Q (⟨x⟩ : PQ S Q).v from h)
      obtain rfl : (pw S Q i).v = x := congrArg Pnt.v e
      exact ⟨i, rfl, g.imp (in1 i).2 (And.imp mm.2 (Or.imp hd.2 (key _).2))⟩
  constructor
  · rintro ⟨h1, h2⟩
    have h2 := snd.1 h2
    exact ⟨(fst (h2.imp And.left And.left)).1 h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(fst (h2.imp And.left And.left)).2 h1, snd.2 h2⟩

theorem R2_iff {x y : ℕ} : (IK S Q).R2 ⟨x⟩ ⟨y⟩ ↔ (Ins S Q).R2 x y := by
  refine or_congr Iff.rfl (or_congr ⟨?_, ?_⟩ ⟨?_, fun h => ?_⟩)
  · rintro ⟨i, e, h⟩
    obtain rfl : y = (pw S Q i).v := congrArg Pnt.v e
    exact ⟨pw_new hO i, (via_iff hO).1 h⟩
  · rintro ⟨h, g⟩
    obtain ⟨i, e⟩ := pw_iff.1 (show nw Q (⟨y⟩ : PQ S Q).v from h)
    exact ⟨i, e.symm, (via_iff hO).2 (show vi S Q x (pw S Q i).v by rw [e]; exact g)⟩
  · rintro ⟨i, j, e, e', h⟩
    have := m2.1 h
    rwa [← e, ← e'] at this
  · obtain ⟨h1, h2⟩ := ql_nw (hO.s2 _ _ h).1
    obtain ⟨i, e⟩ := pw_iff.1 (show nw Q (⟨x⟩ : PQ S Q).v from h1)
    obtain ⟨j, e'⟩ := pw_iff.1 (show nw Q (⟨y⟩ : PQ S Q).v from h2)
    exact ⟨i, j, e.symm, e'.symm, m2.2 (by rw [e, e']; exact h)⟩

end

/-- **An insertion keeps the laws, on ℕ.** -/
theorem ins_true (hS : LwF S) (hL : LinS S) (hO : Ok S Q) : LinS (Ins S Q) ∧ Lw (Ins S Q) := by
  haveI : Lin (Ins S Q) := ⟨ins_lin hL hO⟩
  have L := RoadFree.ins_laws (K_laws hS hO) (K_clo hS hL hO) (K_fit hS hL hO) (pos_ hO)
  have r1 := fun x l => R1_iff (x := x) (l := l) hS hO
  have r2 := fun x y => R2_iff (x := x) (y := y) hO
  have hsg : ∀ y, tl (Ins S Q) (sgl y) = [⟨y⟩] := fun y => tl_sg y
  have s1 : ∀ x l, (Ins S Q).R1 x l → (Ins S Q).E x ∧ PT (Ins S Q) l ∧ LL (Ins S Q).lt (sgl x) l := fun x l h =>
    ⟨h.2.2.imp And.left And.left, h.1, h.2.1⟩
  have s2 : ∀ x y, (Ins S Q).R2 x y → (Ins S Q).E x ∧ (Ins S Q).E y ∧ (Ins S Q).lt x y := fun x y h => by
    obtain ⟨h1, h2, h3⟩ := L.s2 ((r2 _ _).2 h)
    have h1 : (Ins S Q).E x := by have : (⟨x⟩ : PQ S Q) ∈ (KS S Q).E ∪ Set.range (pw S Q) := h1; rwa [E_eq] at this
    have h2 : (Ins S Q).E y := by have : (⟨y⟩ : PQ S Q) ∈ (KS S Q).E ∪ Set.range (pw S Q) := h2; rwa [E_eq] at this
    exact ⟨h1, h2, (lt_iff h1 h2).1 h3⟩
  refine ⟨ins_lin hL hO, s1, s2, ?_, ?_, ?_, ?_, ?_⟩
  · intro x l t h h1 h2 h3
    have g := s1 _ _ h
    refine (r1 _ _).1 (L.btw ((r1 _ _).2 h) ?_ ?_ ((LE_iff h1.1 g.2.1.1).1 h3))
    · show RoadFree.Pt ((KS S Q).E ∪ Set.range (pw S Q)) _
      rw [E_eq]; exact PT_iff.1 h1
    · rw [← hsg]; exact (LL_iff (ent_sg g.1) h1.1).1 h2
  · intro x y h
    have := L.sub ((r2 _ _).2 h)
    rw [← hsg] at this
    exact (r1 _ _).1 this
  · intro x y l h g
    have h := (r1 _ _).2 h
    rw [show tl (Ins S Q) (Ops.sg y) = [⟨y⟩] from tl_sg _] at h
    exact (r1 _ _).1 (L.tr1 h ((r1 _ _).2 g))
  · exact fun x y z h g => (r2 _ _).1 (L.tr2 ((r2 _ _).2 h) ((r2 _ _).2 g))
  · intro x y z h g e
    have g := (r1 _ _).2 g
    rw [show tl (Ins S Q) (Ops.sg z) = [⟨z⟩] from tl_sg _] at g
    exact (r2 _ _).1 (L.mix ((r2 _ _).2 h) g (show PLt (Ins S Q) x y from .inl e))

end bridge

#print axioms ins_true
end QiOutside.Pat
