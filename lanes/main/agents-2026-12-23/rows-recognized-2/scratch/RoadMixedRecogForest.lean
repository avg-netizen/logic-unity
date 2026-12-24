import LogicUnity.CrossRepo.RoadMixedRowsDef
import RoadMixedRecogWord

/-!
# Recognized Mixed tapes, part 2: forests with marked exponent items, and the comparison of sums

`FF`: ordered forests; each node has a label of `RoadMixedRowsDef` and a mark: true for an exponent item of its parent. `Inc m F G`: F goes into G; order, labels and "below" are kept in both directions, a direct
row goes to a child of the image of its parent, and an exponent item of s goes to an exponent item of the image of s or below one. The mode m says where the roots of G stand: at the children of the image of the
parent of F (`top`), below an exponent item of the image (`exp`), or elsewhere (`oth`).
* `iv k S`: the value of a list k of links, from S on: an unmarked item adds, a marked one multiplies by a power of ω. `su`: the sum of the values of the trees. **`iv_le`** (Lemma E*).
* `Vl P S F E`: F is a list of kid blocks, of rows with the content of a kid (P gives their values), and of links as exponents, and leads from S to E. **`sums`** (claim T): if F goes into J, the sum of F is at most
  that of J, if this holds for the contents of the kids in J.
-/

set_option autoImplicit false

namespace LogicUnity.CrossRepo.MixedRecog
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.MixedRows (Lab)
open Ordinal

inductive FF | nil | cons (l : Lab) (x : Bool) (k r : FF) deriving DecidableEq, Repr
namespace FF
def app : FF → FF → FF | nil, G => G | cons l x k r, G => cons l x k (r.app G)
instance : Append FF := ⟨app⟩
@[simp] theorem nil_app (G : FF) : nil ++ G = G := rfl
@[simp] theorem cons_app (l : Lab) (x : Bool) (k r G : FF) : cons l x k r ++ G = cons l x k (r ++ G) := rfl
@[simp] theorem app_nil : ∀ F : FF, F ++ nil = F | nil => rfl | cons l x k r => by rw [cons_app, app_nil r]
@[simp] theorem app_assoc : ∀ F G H : FF, F ++ G ++ H = F ++ (G ++ H) | nil, _, _ => rfl | cons l x k r, G, H => by simp only [cons_app, app_assoc r]
/-- The label x occurs. -/
def Has (y : Lab) : FF → Prop | nil => False | cons l _ k r => l = y ∨ Has y k ∨ Has y r
@[simp] theorem has_app (y : Lab) : ∀ F G : FF, Has y (F ++ G) ↔ Has y F ∨ Has y G
  | nil, G => by simp [Has]
  | cons l x k r, G => by simp only [cons_app, Has, has_app y r G, or_assoc]
/-- The number of roots with the label x. -/
def top (y : Lab) : FF → ℕ | nil => 0 | cons l _ _ r => (if l = y then 1 else 0) + top y r
@[simp] theorem top_app (y : Lab) : ∀ F G : FF, top y (F ++ G) = top y F + top y G
  | nil, G => by simp [top]
  | cons l x k r, G => by simp only [cons_app, top, top_app y r G, Nat.add_assoc]
/-- No root is marked. -/
def Unf : FF → Prop | nil => True | cons _ x _ r => x = false ∧ Unf r
@[simp] theorem unf_app : ∀ F G : FF, Unf (F ++ G) ↔ Unf F ∧ Unf G
  | nil, G => by simp [Unf]
  | cons l x k r, G => by simp only [cons_app, Unf, unf_app r G, and_assoc]
/-- No node is marked. -/
def Clr : FF → Prop | nil => True | cons _ x k r => x = false ∧ Clr k ∧ Clr r
@[simp] theorem clr_app : ∀ F G : FF, Clr (F ++ G) ↔ Clr F ∧ Clr G
  | nil, G => by simp [Clr]
  | cons l x k r, G => by simp only [cons_app, Clr, clr_app r G, and_assoc]
/-- The roots become exponent items. -/
def mark : FF → FF | nil => nil | cons l _ k r => cons l true k (mark r)
end FF
open FF

inductive Md | top | exp | oth deriving DecidableEq
/-- The mode below a node with the mark x. -/
def Md.sub : Md → Bool → Md | .top, true => .exp | .top, false => .oth | m, _ => m
@[simp] theorem sub_exp (x : Bool) : Md.exp.sub x = .exp := rfl
@[simp] theorem sub_oth (x : Bool) : Md.oth.sub x = .oth := rfl
theorem sub_top (m : Md) (x : Bool) : m.sub x ≠ .top := by cases m <;> cases x <;> simp [Md.sub]

inductive Inc : Md → FF → FF → Prop
  | nil (m : Md) (G : FF) : Inc m .nil G
  | mat {m : Md} {l : Lab} {x y : Bool} {k r k' r' : FF} : (l.dir = true → m = .top) → (x = true → m.sub y = .exp) → Inc .top k k' → Inc m r r' → Inc m (.cons l x k r) (.cons l y k' r')
  | down {m : Md} {l : Lab} {y : Bool} {X Y Z k r : FF} : Z = X ++ Y → Inc (m.sub y) X k → Inc m Y r → Inc m Z (.cons l y k r)

namespace Inc
theorem skip {m : Md} {l : Lab} {y : Bool} {F k r : FF} (h : Inc m F r) : Inc m F (.cons l y k r) := .down (X := .nil) rfl (.nil _ _) h
theorem under {m : Md} {l : Lab} {y : Bool} {F k r : FF} (h : Inc (m.sub y) F k) : Inc m F (.cons l y k r) := .down (app_nil F).symm h (.nil _ _)
theorem weak {F G : FF} {m : Md} (h : Inc m F G) : m = .oth → ∀ m', Inc m' F G := by
  induction h with
  | nil => exact fun _ _ => .nil _ _
  | mat a b h _ _ i =>
    intro e m'; subst e
    exact .mat (fun d => by cases a d) (fun c => by cases b c) h (i rfl m')
  | down e h _ i j => intro q m'; subst q; exact .down e (i rfl _) (j rfl m')
theorem left {m : Md} {F G : FF} (h : Inc m F G) : ∀ H : FF, Inc m F (H ++ G) | .nil => h | .cons _ _ _ r => skip (left h r)
theorem app {m : Md} {F G F' G' : FF} (h : Inc m F G) (h' : Inc m F' G') : Inc m (F ++ F') (G ++ G') := by
  induction h with
  | nil m G => exact h'.left G
  | mat a b h _ _ i => exact .mat a b h (i h')
  | down e h _ _ i => exact .down (by rw [e, app_assoc]) h (i h')
theorem right {m : Md} {F G : FF} (h : Inc m F G) (H : FF) : Inc m F (G ++ H) := by simpa using h.app (.nil m H)
theorem refl : ∀ F : FF, Inc .top F F | .nil => .nil _ _ | .cons _ x k r => .mat (fun _ => rfl) (fun h => by rw [h]; rfl) (refl k) (refl r)
theorem has {m : Md} {F G : FF} (h : Inc m F G) {x : Lab} : Has x F → Has x G := by
  induction h with
  | nil => exact False.elim
  | mat _ _ _ _ i i' => exact Or.imp id (Or.imp i i')
  | down e _ _ i i' => subst e; rw [has_app]; exact fun a => .inr (a.imp i i')
theorem not_nil {m : Md} {l : Lab} {x : Bool} {k r : FF} : ¬ Inc m (.cons l x k r) .nil := nofun
/-- A target in two parts. -/
theorem tgt {m : Md} : ∀ {G H F : FF}, Inc m F (G ++ H) → ∃ X Y, F = X ++ Y ∧ Inc m X G ∧ Inc m Y H
  | .nil, _, F, h => ⟨.nil, F, rfl, .nil _ _, h⟩
  | .cons l y k r, H, F, h => by
    cases h with
    | nil => exact ⟨.nil, .nil, rfl, .nil _ _, .nil _ _⟩
    | mat a b h h' =>
      obtain ⟨X, Y, rfl, i, j⟩ := tgt h'
      exact ⟨.cons _ _ _ X, Y, rfl, .mat a b h i, j⟩
    | down e h h' =>
      obtain ⟨X, Y, rfl, i, j⟩ := tgt h'
      exact ⟨_ ++ X, Y, by rw [e, app_assoc], .down rfl h i, j⟩
theorem split : ∀ {X Y F G : FF}, X ++ Y = F ++ G → (∃ M, X = F ++ M ∧ G = M ++ Y) ∨ ∃ M, F = X ++ M ∧ Y = M ++ G
  | .nil, Y, F, G, h => .inr ⟨F, rfl, h⟩
  | .cons l x k r, Y, .nil, G, h => .inl ⟨.cons l x k r, rfl, h.symm⟩
  | .cons l x k r, Y, .cons l' x' k' r', G, h => by
    simp only [cons_app, FF.cons.injEq] at h
    obtain ⟨rfl, rfl, rfl, h⟩ := h
    rcases split h with ⟨M, rfl, e⟩ | ⟨M, rfl, e⟩
    · exact .inl ⟨M, rfl, e⟩
    · exact .inr ⟨M, rfl, e⟩
theorem parts {m : Md} {Z G : FF} (h : Inc m Z G) : ∀ F F' : FF, Z = F ++ F' → Inc m F G ∧ Inc m F' G := by
  induction h with
  | nil m G => intro F F' e; cases F <;> cases F' <;> first | exact ⟨.nil _ _, .nil _ _⟩ | cases e
  | @mat m l x y k r k' r' a b h h' _ i =>
    intro F F' e
    cases F with
    | nil => subst e; exact ⟨.nil _ _, .mat a b h h'⟩
    | cons l₁ x₁ k₁ r₁ =>
      simp only [cons_app, FF.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, e⟩ := e
      exact ⟨.mat a b h (i _ _ e).1, skip (i _ _ e).2⟩
  | down e h h' i i' =>
    intro F F' e'
    rcases split (e.symm.trans e') with ⟨M, a, b⟩ | ⟨M, a, b⟩
    · exact ⟨under (i _ _ a).1, .down b (i _ _ a).2 h'⟩
    · exact ⟨.down a h (i' _ _ b).1, skip (i' _ _ b).2⟩
theorem fst {m : Md} {F F' G : FF} (h : Inc m (F ++ F') G) : Inc m F G := (h.parts _ _ rfl).1
theorem snd {m : Md} {F F' G : FF} (h : Inc m (F ++ F') G) : Inc m F' G := (h.parts _ _ rfl).2
/-- One tree. -/
theorem one {m : Md} {l l' : Lab} {x y : Bool} {k k' r' : FF} (h : Inc m (.cons l x k .nil) (.cons l' y k' r')) :
    (l = l' ∧ Inc .top k k') ∨ Inc (m.sub y) (.cons l x k .nil) k' ∨ Inc m (.cons l x k .nil) r' := by
  cases h with
  | mat _ _ h _ => exact .inl ⟨rfl, h⟩
  | @down _ _ _ X Y _ _ _ e h h' =>
    cases X with
    | nil => rw [nil_app] at e; subst e; exact .inr (.inr h')
    | cons l₁ x₁ k₁ r₁ =>
      simp only [cons_app, FF.cons.injEq] at e
      obtain ⟨rfl, rfl, rfl, e⟩ := e
      cases r₁ with
      | nil => exact .inr (.inl h)
      | cons => cases e
theorem one_app {m : Md} {l : Lab} {x : Bool} {k G H : FF} (h : Inc m (.cons l x k .nil) (G ++ H)) : Inc m (.cons l x k .nil) G ∨ Inc m (.cons l x k .nil) H := by
  obtain ⟨X, Y, e, i, j⟩ := tgt h
  cases X with
  | nil => rw [nil_app] at e; subst e; exact .inr j
  | cons l₁ x₁ k₁ r₁ =>
    simp only [cons_app, FF.cons.injEq] at e
    obtain ⟨rfl, rfl, rfl, e⟩ := e
    cases r₁ with
    | nil => exact .inl i
    | cons => cases e
theorem top_le {m : Md} {F G : FF} (h : Inc m F G) {x : Lab} (d : x.dir = true) : top x F ≤ top x G ∧ (m ≠ .top → top x F = 0) := by
  induction h with
  | nil => exact ⟨Nat.zero_le _, fun _ => rfl⟩
  | @mat m l _ _ k r k' r' a _ _ _ _ i =>
    refine ⟨by simp only [top]; have := i.1; omega, fun e => ?_⟩
    have : l ≠ x := by rintro rfl; exact e (a d)
    simp [top, this, i.2 e]
  | down e _ _ i i' =>
    subst e
    have := i.2 (sub_top _ _)
    refine ⟨by simp only [top, top_app]; have := i'.1; omega, fun e => ?_⟩
    simp [this, i'.2 e]
/-- Outside the exponent items no marked root can stand. -/
theorem unf {m : Md} {F G : FF} (h : Inc m F G) : (m = .oth ∨ m = .top ∧ Clr G) → Unf F := by
  induction h with
  | nil => exact fun _ => trivial
  | @mat m l x y k r k' r' _ b _ _ _ i =>
    intro e
    refine ⟨?_, i (e.imp id fun e => ⟨e.1, e.2.2.2⟩)⟩
    rcases e with rfl | ⟨rfl, c⟩
    · cases x <;> simp_all
    · have := c.1; subst this; cases x <;> simp_all [Md.sub]
  | down e _ _ i j =>
    intro q
    subst e
    rw [unf_app]
    refine ⟨i ?_, j (q.imp id fun e => ⟨e.1, e.2.2.2⟩)⟩
    rcases q with rfl | ⟨rfl, c⟩
    · exact .inl rfl
    · rw [c.1]; exact .inl rfl
end Inc

/-! ### Links -/

noncomputable def iv : FF → K → K
  | .nil, S => S
  | .cons _ x k r, S => iv r (if x then S * ω ^ iv k 1 else S + iv k 1)
noncomputable def su : FF → K | .nil => 0 | .cons _ _ k r => iv k 1 + su r
theorem iv_app : ∀ (F G : FF) (S : K), iv (F ++ G) S = iv G (iv F S)
  | .nil, _, _ => rfl
  | .cons _ _ _ r, G, S => by rw [cons_app, iv, iv, iv_app r G]
theorem su_app : ∀ F G : FF, su (F ++ G) = su F + su G
  | .nil, G => by simp [su]
  | .cons _ _ _ r, G => by rw [cons_app, su, su, su_app r G, add_assoc]
theorem one_pow (c : K) : 1 ≤ ω ^ c := Order.one_le_iff_ne_zero.mpr (opow_ne_zero _ omega0_ne_zero)
theorem le_pow (S c : K) : S ≤ S * ω ^ c := le_mul_of_one_le_right bot_le (one_pow c)
theorem le_iv : ∀ (F : FF) (S : K), S ≤ iv F S
  | .nil, _ => le_rfl
  | .cons _ x k r, S => by
    refine le_trans ?_ (le_iv r _)
    cases x
    · exact le_self_add
    · exact le_pow _ _
theorem iv_unf : ∀ {F : FF} (S : K), Unf F → iv F S = S + su F
  | .nil, S, _ => (add_zero S).symm
  | .cons _ x k r, S, h => by obtain ⟨rfl, h⟩ := h; rw [iv, iv_unf _ h, su]; simp [add_assoc]
theorem iv_mark : ∀ (F : FF) (S : K), iv (mark F) S = S * ω ^ su F
  | .nil, S => by simp [mark, iv, su]
  | .cons _ x k r, S => by rw [mark, iv, iv_mark r, su, opow_add, ← mul_assoc]; rfl
theorem iv_pow : ∀ (F : FF) {S : K}, 1 ≤ S → iv F S ≤ S * ω ^ su F
  | .nil, S, _ => by simp [iv, su]
  | .cons _ x k r, S, h => by
    have a : (if x then S * ω ^ iv k 1 else S + iv k 1) ≤ S * ω ^ iv k 1 := by
      cases x
      · exact add_le_pow h
      · exact le_rfl
    have b : 1 ≤ (if x then S * ω ^ iv k 1 else S + iv k 1) := by
      cases x
      · exact h.trans le_self_add
      · exact h.trans (le_pow _ _)
    rw [iv, su, opow_add, ← mul_assoc]
    exact (iv_pow r b).trans (mul_le_mul' a le_rfl)
/-- **Lemma E\***, for lists of items, and for sums of trees at any place. -/
theorem iv_le {m : Md} {F G : FF} (h : Inc m F G) : (m = .top → ∀ {S S' : K}, 1 ≤ S → S ≤ S' → iv F S ≤ iv G S') ∧ ∀ {C S' : K}, 1 ≤ S' → C ≤ S' → C + su F ≤ iv G S' := by
  induction h with
  | nil m G => exact ⟨fun _ _ _ _ h => h.trans (le_iv _ _), fun _ h => by rw [su, add_zero]; exact h.trans (le_iv _ _)⟩
  | @mat m l x y k r k' r' _ b _ _ i j =>
    have i := i.1 rfl le_rfl (le_refl (1 : K))
    have st {C S' : K} (h : 1 ≤ S') (l : C ≤ S') : C + iv k 1 ≤ if y then S' * ω ^ iv k' 1 else S' + iv k' 1 := by
      cases y
      · exact add_le_add l i
      · exact (add_le_add l i).trans (add_le_pow h)
    have o {S' : K} (h : 1 ≤ S') : 1 ≤ if y then S' * ω ^ iv k' 1 else S' + iv k' 1 := (h.trans le_self_add).trans (st h le_rfl)
    constructor
    · rintro rfl S S' h l
      rw [iv, iv]
      cases x with
      | false => exact j.1 rfl (h.trans le_self_add) (st (h.trans l) l)
      | true =>
        have b : y = true := by cases y <;> simp_all [Md.sub]
        subst b
        exact j.1 rfl (h.trans (le_pow _ _)) (mul_le_mul' l (opow_le_opow_right omega0_pos i))
    · intro C S' h l
      rw [iv, su, ← add_assoc]
      exact j.2 (o h) (st h l)
  | @down m l y X Y Z k r e h _ i j =>
    subst e
    have iX := i.2 (C := 0) (le_refl (1 : K)) bot_le
    rw [zero_add] at iX
    have st {C S' : K} (hS : 1 ≤ S') (l : C ≤ S') : C + su X ≤ if y then S' * ω ^ iv k 1 else S' + iv k 1 := by
      cases y
      · exact add_le_add l iX
      · exact (add_le_add l iX).trans (add_le_pow hS)
    have o {S' : K} (h : 1 ≤ S') : 1 ≤ if y then S' * ω ^ iv k 1 else S' + iv k 1 := (h.trans le_self_add).trans (st h le_rfl)
    constructor
    · rintro rfl S S' q l
      rw [iv, iv_app]
      refine j.1 rfl (q.trans (le_iv _ _)) ?_
      cases y with
      | false => rw [iv_unf _ (h.unf (.inl rfl))]; exact st (q.trans l) l
      | true => exact (iv_pow X q).trans (mul_le_mul' l (opow_le_opow_right omega0_pos iX))
    · intro C S' h l
      rw [iv, su_app, ← add_assoc]
      exact j.2 (o h) (st h l)

/-! ### Blocks -/

/-- The pads of the level j. -/
def pad : ℕ → FF
  | 0 => .cons .n false .nil (.cons .b false .nil (.cons .n false .nil (.cons .c false .nil (.cons .n false .nil .nil))))
  | k+1 => pad k ++ .cons .c false .nil (.cons .n false .nil (.cons .b false .nil (.cons .n false .nil (.cons .c false .nil (.cons .n false .nil .nil)))))
theorem pad_clr : ∀ j, Clr (pad j) | 0 => by simp [pad, Clr] | k+1 => by simp [pad, Clr, pad_clr k]
theorem pad_has {x : Lab} (hn : x ≠ .n) (hb : x ≠ .b) (hc : x ≠ .c) : ∀ j, ¬ Has x (pad j)
  | 0 => by simp [pad, Has, hn.symm, hb.symm, hc.symm]
  | k+1 => by simp [pad, Has, pad_has hn hb hc k, hn.symm, hb.symm, hc.symm]
theorem pad_top : ∀ j, top .c (pad j) = 2 * j + 1 | 0 => rfl | k+1 => by simp [pad, top, pad_top k]; omega
/-- Links only. -/
def Lk (F : FF) : Prop := ¬ Has .a F ∧ ¬ Has .k F

/-- **A list of items, from S to E.** P c κ: c is the content of a kid with the value κ. -/
inductive Vl (P : FF → K → Prop) : K → FF → K → Prop
  | nil (S : K) : Vl P S .nil S
  | src {S κ E : K} {c r : FF} : P c κ → Vl P (S + κ) r E → Vl P S (.cons .n false c r) E
  | kid {S e E : K} {j : ℕ} {I r : FF} : Vl P 0 I e → Vl P (S + e) r E → Vl P S (.cons .k false (pad j ++ I) r) E
  | lnk {S E : K} {k r : FF} : Lk k → Vl P (S * ω ^ iv k 1) r E → Vl P S (.cons .n true k r) E

namespace Vl
variable {P Q : FF → K → Prop}
theorem mono (h : ∀ c κ, P c κ → Q c κ) {S E : K} {F : FF} (v : Vl P S F E) : Vl Q S F E := by
  induction v with
  | nil S => exact .nil S
  | src a _ i => exact .src (h _ _ a) i
  | kid _ _ i j => exact .kid i j
  | lnk a _ i => exact .lnk a i
theorem le {S E : K} {F : FF} (v : Vl P S F E) : S ≤ E := by
  induction v with
  | nil S => exact le_rfl
  | src _ _ i => exact le_self_add.trans i
  | kid _ _ _ i => exact le_self_add.trans i
  | lnk _ _ i => exact (le_pow _ _).trans i
theorem app {S M E : K} {F G : FF} (v : Vl P S F M) (w : Vl P M G E) : Vl P S (F ++ G) E := by
  induction v with
  | nil S => exact w
  | src a _ i => exact .src a (i w)
  | kid a _ _ i => exact .kid a (i w)
  | lnk a _ i => exact .lnk a (i w)
theorem split : ∀ {F G : FF} {S E : K}, Vl P S (F ++ G) E → ∃ M, Vl P S F M ∧ Vl P M G E
  | .nil, _, S, _, v => ⟨S, .nil S, v⟩
  | .cons l x k r, G, S, E, v => by
    rw [cons_app] at v
    cases v with
    | src a v => obtain ⟨M, i, j⟩ := split v; exact ⟨M, .src a i, j⟩
    | kid a v => obtain ⟨M, i, j⟩ := split v; exact ⟨M, .kid a i, j⟩
    | lnk a v => obtain ⟨M, i, j⟩ := split v; exact ⟨M, .lnk a i, j⟩
/-- Without marked roots the items are added. -/
theorem add {S E : K} {F : FF} (v : Vl P S F E) : Unf F → ∃ e, E = S + e ∧ ∀ S', Vl P S' F (S' + e) := by
  induction v with
  | nil S => exact fun _ => ⟨0, (add_zero S).symm, fun S' => by rw [add_zero]; exact .nil S'⟩
  | src a _ i => intro u; obtain ⟨e, rfl, h⟩ := i u.2; exact ⟨_, add_assoc _ _ _, fun S' => .src a (by rw [← add_assoc]; exact h _)⟩
  | kid a _ _ i => intro u; obtain ⟨e, rfl, h⟩ := i u.2; exact ⟨_, add_assoc _ _ _, fun S' => .kid a (by rw [← add_assoc]; exact h _)⟩
  | lnk _ _ _ => exact fun u => by cases u.1
/-- A list that goes into links consists of links. -/
theorem link {S E : K} {F : FF} (hP : ∀ c κ, P c κ → Has .a c) (v : Vl P S F E) : Lk F → E = S * ω ^ su F ∧ (Unf F → F = .nil) := by
  induction v with
  | nil S => exact fun _ => ⟨by simp [su], fun _ => rfl⟩
  | src a _ _ => exact fun u => (u.1 (by simp [Has, hP _ _ a])).elim
  | kid _ _ _ _ => exact fun u => (u.2 (by simp [Has])).elim
  | lnk a _ i => exact fun u => ⟨by rw [(i ⟨fun q => u.1 (by simp [Has, q]), fun q => u.2 (by simp [Has, q])⟩).1, su, opow_add, mul_assoc], fun u => by cases u.1⟩
/-- Nothing goes to the pads. -/
theorem strip {S E : K} {F I : FF} {j : ℕ} {m : Md} (hP : ∀ c κ, P c κ → Has .a c) (v : Vl P S F E) (u : m = .top ∨ Unf F) (h : Inc m F (pad j ++ I)) : Inc m F I := by
  obtain ⟨X, Y, rfl, a, b⟩ := h.tgt
  suffices X = .nil by subst this; exact b
  obtain ⟨M, w, -⟩ := v.split
  have uX : Unf X := u.elim (fun e => a.unf (.inr ⟨e, pad_clr j⟩)) fun u => ((unf_app _ _).mp u).1
  exact (w.link hP ⟨fun q => pad_has (by simp) (by simp) (by simp) j (a.has q), fun q => pad_has (by simp) (by simp) (by simp) j (a.has q)⟩).2 uX

/-- **Claim (T)**: the sum of F is at most that of J, if F goes into J and the claims hold for the contents of the kids of J. -/
theorem sums (hP : ∀ c κ, P c κ → Has .a c) {S' E' : K} {J : FF} (w : Vl Q S' J E')
    (H : ∀ c' κ', Q c' κ' → (∀ c κ, P c κ → Inc .top c c' → κ ≤ κ') ∧ ∀ m F E, Unf F → Vl P 0 F E → Inc m F c' → E ≤ κ') :
    ∀ {m : Md} {F : FF} {S E : K}, Vl P S F E → (m = .top ∨ Unf F) → Inc m F J → S ≤ S' → E ≤ E' := by
  -- a part X that goes below an unmarked item
  have low {m : Md} {X Y : FF} {l : Lab} {k : FF} (u : m = .top ∨ Unf (X ++ Y)) (h : Inc (m.sub false) X k) : Unf X := by
    rcases u with rfl | u
    · exact h.unf (.inl rfl)
    · exact ((unf_app _ _).mp u).1
  induction w with
  | nil S =>
    intro m F S E v u h l
    cases h with
    | nil => cases v; exact l
  | @src S' κ' E' c' r' q w ih =>
    intro m F S E v u h l
    have le := (Vl.src q w).le
    generalize e₀ : (FF.cons .n false c' r') = J at h
    cases h with
    | nil => cases v; exact l.trans le
    | mat a b h h' =>
      cases e₀
      cases v with
      | src p v => exact ih v (u.imp id fun u => u.2) h' (add_le_add l ((H _ _ q).1 _ _ p h))
      | lnk p v =>
        rcases u with rfl | u
        · cases b rfl
        · cases u.1
    | @down _ _ _ X Y _ _ _ e h h' =>
      cases e₀; subst e
      obtain ⟨M, v, v'⟩ := v.split
      have uX := low (l := .n) u h
      obtain ⟨e, rfl, f⟩ := v.add uX
      have f := f 0
      rw [zero_add] at f
      exact ih v' (u.imp id fun u => ((unf_app _ _).mp u).2) h' (add_le_add l ((H _ _ q).2 _ _ _ uX f h))
  | @kid S' e' E' j I' r' w₀ w i ih =>
    intro m F S E v u h l
    have le := (Vl.kid (j := j) w₀ w).le
    generalize e₀ : (FF.cons .k false (pad j ++ I') r') = J at h
    cases h with
    | nil => cases v; exact l.trans le
    | mat a b h h' =>
      cases e₀
      cases v with
      | kid p v => exact ih v (u.imp id fun u => u.2) h' (add_le_add l (i p (.inl rfl) (p.strip hP (.inl rfl) h.snd) le_rfl))
    | @down _ _ _ X Y _ _ _ e h h' =>
      cases e₀; subst e
      obtain ⟨M, v, v'⟩ := v.split
      have uX := low (l := .k) u h
      obtain ⟨e, rfl, f⟩ := v.add uX
      have f := f 0
      rw [zero_add] at f
      exact ih v' (u.imp id fun u => ((unf_app _ _).mp u).2) h' (add_le_add l (i f (.inr uX) (f.strip hP (.inr uX) h) le_rfl))
  | @lnk S' E' k' r' q w ih =>
    intro m F S E v u h l
    have le := (Vl.lnk q w).le
    generalize e₀ : (FF.cons .n true k' r') = J at h
    cases h with
    | nil => cases v; exact l.trans le
    | mat a b h h' =>
      cases e₀
      cases v with
      | src p v => exact (q.1 (h.has (hP _ _ p))).elim
      | lnk p v => exact ih v (u.imp id fun u => u.2) h' (mul_le_mul' l (opow_le_opow_right omega0_pos ((iv_le h).1 rfl le_rfl le_rfl)))
    | @down _ _ _ X Y _ _ _ e h h' =>
      cases e₀; subst e
      obtain ⟨M, v, v'⟩ := v.split
      obtain ⟨rfl, -⟩ := v.link hP ⟨fun c => q.1 (h.has c), fun c => q.2 (h.has c)⟩
      have := (iv_le h).2 (C := 0) (le_refl (1 : K)) bot_le
      rw [zero_add] at this
      exact ih v' (u.imp id fun u => ((unf_app _ _).mp u).2) h' (mul_le_mul' l (opow_le_opow_right omega0_pos this))
end Vl
#print axioms Vl.sums
end LogicUnity.CrossRepo.MixedRecog
