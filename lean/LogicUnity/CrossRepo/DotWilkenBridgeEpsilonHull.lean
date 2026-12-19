import Mathlib.SetTheory.Ordinal.Principal

namespace LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHull
open Ordinal Order
open scoped Ordinal
abbrev O := Ordinal.{0}
noncomputable section
set_option maxHeartbeats 850000

inductive Code where
  | low : O → Code
  | mark : Code
  | cons : Code → Code → Code

def atBase (a : O) : Code → O
  | .low x => x
  | .mark => a
  | .cons l r => (ω:O)^(atBase a l)+atBase a r

def high : Code → Prop
  | .low _ => False
  | _ => True

def head : Code → Code
  | .cons l _ => l
  | t => t

/-- Both bases must exceed the finitely many fixed lower coefficients.
The only syntactic distinction above them is a single named epsilon. -/
inductive Fits (a k : O) : Code → Prop where
  | low {x} (X : x<k) : Fits a k (.low x)
  | mark : Fits a k .mark
  | cons {l r} (L : Fits a k l) (R : Fits a k r) (h : high l)
      (ord : high r → atBase a (head r) ≤ atBase a l) : Fits a k (.cons l r)

theorem head_fits {a k : O} {x : Code} (X : Fits a k x) : Fits a k (head x) := by
  cases X with
  | low h => exact .low h
  | mark => exact .mark
  | cons L R h ord => exact L

theorem eval_high {a k : O} (E : (ω:O)^a=a) {x : Code} (X : Fits a k x) (H : high x) :
    a≤atBase a x := by
  induction X with
  | low _ => exact False.elim H
  | mark => exact le_rfl
  | cons L R hl _ ih _ =>
    simpa only [E,atBase] using
      ((isNormal_opow one_lt_omega0).monotone (ih hl)).trans
        (le_self_add : (ω:O)^atBase a _ ≤ (ω:O)^atBase a _+atBase a _)

theorem shape_high {a k : O} (E : (ω:O)^a=a) (K : k≤a) {x : Code}
    (X : Fits a k x) (H : high x) :
    (ω:O)^atBase a (head x) ≤ atBase a x ∧
      atBase a x < (ω:O)^(atBase a (head x)+1) := by
  induction X with
  | low _ => exact False.elim H
  | mark =>
    change (ω:O)^a≤a ∧ a<(ω:O)^(a+1)
    rw [E,opow_add_one,E]
    exact ⟨le_rfl,by simpa only [mul_one] using
      mul_lt_mul_of_pos_left one_lt_omega0 (by rw [←E]; exact opow_pos _ omega0_pos)⟩
  | @cons l r L R h ord ihL ihR =>
    let e := atBase a l
    let p : O := (ω:O)^e
    have le : a≤e := eval_high E L h
    have P : p<(ω:O)^(e+1) :=
      (isNormal_opow one_lt_omega0).strictMono (lt_add_one _)
    have R' : atBase a r<(ω:O)^(e+1) := by
      by_cases H : high r
      · exact (ihR H).2.trans_le ((isNormal_opow one_lt_omega0).monotone
          (add_le_add (ord H) le_rfl))
      · cases r with
        | low x =>
          cases R with
          | low M =>
            exact (M.trans_le (K.trans le)).trans_le
              ((Ordinal.right_le_opow e one_lt_omega0).trans P.le)
        | mark => exact False.elim (H trivial)
        | cons _ _ => exact False.elim (H trivial)
    exact ⟨le_self_add,(isPrincipal_add_omega0_opow _) P R'⟩

def tail : Code → Code
  | .cons _ r => r
  | _ => .low 0

def weight : Code → Nat
  | .cons l r => weight l + weight r + 1
  | _ => 1

theorem tail_fits {a k : O} {x : Code} (X : Fits a k x) (K : 0<k) : Fits a k (tail x) := by
  cases X with
  | low _ => exact .low K
  | mark => exact .low K
  | cons _ R _ _ => exact R

theorem high_sum {a : O} (A : (ω:O)^a=a) {x : Code} (H : high x) :
    atBase a x=(ω:O)^atBase a (head x)+atBase a (tail x) := by
  cases x with
  | low _ => exact False.elim H
  | mark => simpa only [atBase,head,tail,add_zero] using A.symm
  | cons _ _ => rfl

theorem high_compare {a k : O} (A : (ω:O)^a=a) (K : k≤a) {x y : Code}
    (X : Fits a k x) (Y : Fits a k y) (HX : high x) (HY : high y) :
    atBase a x<atBase a y ↔
      atBase a (head x)<atBase a (head y) ∨
      (atBase a (head x)=atBase a (head y) ∧ atBase a (tail x)<atBase a (tail y)) := by
  let e := atBase a (head x)
  let f := atBase a (head y)
  have U : e < f → atBase a x < atBase a y := fun l =>
    (shape_high A K X HX).2.trans_le
      (((isNormal_opow one_lt_omega0).monotone (add_one_le_of_lt l)).trans (shape_high A K Y HY).1)
  have V : f < e → atBase a y < atBase a x := fun l =>
    (shape_high A K Y HY).2.trans_le
      (((isNormal_opow one_lt_omega0).monotone (add_one_le_of_lt l)).trans (shape_high A K X HX).1)
  rcases lt_trichotomy e f with L|Q|L
  · exact ⟨fun _ => Or.inl L,U ∘ fun _ => L⟩
  · change atBase a x<atBase a y ↔ e<f ∨ (e=f ∧ _)
    simp only [Q,lt_self_iff_false,false_or,true_and]
    rw [high_sum A HX,high_sum A HY]
    change (ω:O)^e+atBase a (tail x)<(ω:O)^f+atBase a (tail y) ↔ _
    rw [Q,add_lt_add_iff_left]
  · exact ⟨fun t=>False.elim ((V L).not_ge t.le),
      fun w=>False.elim (w.elim (fun t=>L.not_ge t.le) (fun q=>L.ne q.1.symm))⟩

theorem compare_at_both {a b k : O} (A : (ω:O)^a=a) (B : (ω:O)^b=b)
    (K0 : 0<k) (KA : k≤a) (KB : k≤b) :
    ∀ {x y : Code}, Fits a k x → Fits a k y → Fits b k x → Fits b k y →
      (atBase a x<atBase a y ↔ atBase b x<atBase b y) := by
  suffices F : ∀ n : Nat, ∀ x y : Code, weight x+weight y=n →
      Fits a k x → Fits a k y → Fits b k x → Fits b k y →
      (atBase a x<atBase a y ↔ atBase b x<atBase b y) by
    intro x y XA YA XB YB
    exact F _ x y rfl XA YA XB YB
  intro n
  induction n using Nat.strong_induction_on with
  | h n IH =>
    intro x y N XA YA XB YB
    have aux (HX : high x) (HY : high y)
        (H : weight (head x)+weight (head y)<n)
        (T : weight (tail x)+weight (tail y)<n) :
        atBase a x<atBase a y ↔ atBase b x<atBase b y := by
      have F := IH _ H _ _ rfl (head_fits XA) (head_fits YA) (head_fits XB) (head_fits YB)
      have R := IH _ T _ _ rfl (tail_fits XA K0) (tail_fits YA K0) (tail_fits XB K0) (tail_fits YB K0)
      have G := IH _ (by omega : weight (head y)+weight (head x)<n) _ _ rfl
        (head_fits YA) (head_fits XA) (head_fits YB) (head_fits XB)
      have E : atBase a (head x)=atBase a (head y) ↔ atBase b (head x)=atBase b (head y) := by
        rw [eq_iff_le_not_lt,eq_iff_le_not_lt,←not_lt,←not_lt,F,G]
      rw [high_compare A KA XA YA HX HY,high_compare B KB XB YB HX HY,F,E,R]
    have pos (t) : 0<weight t := by cases t <;> simp [weight]
    cases x with
    | low c =>
      cases XA with
      | low L =>
        cases y with
        | low => rfl
        | mark | cons =>
          exact iff_of_true ((L.trans_le KA).trans_le (eval_high A YA trivial))
            ((L.trans_le KB).trans_le (eval_high B YB trivial))
    | mark =>
      cases y with
      | low d =>
        cases YA with
        | low L =>
          exact iff_of_false ((L.trans_le KA).trans_le (eval_high A XA trivial)).not_gt
            ((L.trans_le KB).trans_le (eval_high B XB trivial)).not_gt
      | mark => simp [atBase]
      | cons l r =>
        have p := pos l
        have q := pos r
        apply aux trivial trivial <;> simp [head,tail,weight] at N ⊢ <;> omega
    | cons l r =>
      cases y with
      | low d =>
        cases YA with
        | low L =>
          exact iff_of_false ((L.trans_le KA).trans_le (eval_high A XA trivial)).not_gt
            ((L.trans_le KB).trans_le (eval_high B XB trivial)).not_gt
      | mark =>
        have p := pos l
        have q := pos r
        apply aux trivial trivial <;> simp [head,tail,weight] at N ⊢ <;> omega
      | cons L R =>
        apply aux trivial trivial <;> simp [head,tail,weight] at N ⊢ <;> omega

theorem moves {a b k : O} (A : (ω:O)^a=a) (B : (ω:O)^b=b)
    (K0 : 0<k) (KA : k≤a) (KB : k≤b) {x : Code} (X : Fits a k x) : Fits b k x := by
  induction X with
  | low X => exact .low X
  | mark => exact .mark
  | cons L R H N IL IR =>
    refine .cons IL IR H ?_
    intro R'
    refine le_of_not_gt ?_
    intro L'
    exact (N R').not_gt ((compare_at_both A B K0 KA KB L (head_fits R) IL (head_fits IR)).2 L')

#print axioms compare_at_both
#print axioms moves
#print axioms eval_high
#print axioms shape_high
end
end LogicUnity.CrossRepo.DotWilkenBridgeEpsilonHull
