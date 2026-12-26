import Mathlib

/-!
# Buchholz's normal terms with indices from any well-order: calls stay normal and pass everything smaller

`T ι`: rows of children, each with an index from `ι` and contents; the first child is the greatest. Order: lexicographic, index first. `Nrm`: the rows
fall, and the contents of a child of index `k` lie above all contents of points of index `≥ k` that are reached in them through such points (`Gb`).
`Call`: the calls of the hydra with labels (`FoothillLabels.St`) with greatest reach: a leaf of label `κ` becomes nested copies for any `i < κ`.

* `call_lt`: calls fall. `call_nrm`: **calls of normal terms with ground index 0 give normal terms.**
* `pass`: **each smaller normal term is passed by one call.** So the rank of a normal term is the order type below it, with no choice of
  fundamental sequences, and limits among the indices need no clause of their own.
-/

namespace LogicUnity.CrossRepo.RoadFootIndex

inductive T (ι : Type*) | nil | cons (k : ι) (X R : T ι)
namespace T
variable {ι : Type*} [LinearOrder ι]
def Lt : T ι → T ι → Prop
  | _, nil => False
  | nil, cons _ _ _ => True
  | cons k X R, cons k' X' R' => k < k' ∨ k = k' ∧ (Lt X X' ∨ X = X' ∧ Lt R R')
theorem lt_irr : ∀ a : T ι, ¬ Lt a a
  | nil => id
  | cons k X R => by
    rintro (h | ⟨_, h | ⟨_, h⟩⟩)
    exacts [lt_irrefl _ h, lt_irr _ h, lt_irr _ h]
theorem lt_tr : ∀ {a b c : T ι}, Lt a b → Lt b c → Lt a c
  | _, _, nil, _, h => by simp [Lt] at h
  | _, nil, cons _ _ _, h, _ => by simp [Lt] at h
  | nil, cons _ _ _, cons _ _ _, _, _ => trivial
  | cons k X R, cons k' X' R', cons k'' X'' R'', h, g => by
    rcases h with h | ⟨rfl, h⟩ <;> rcases g with g | ⟨rfl, g⟩
    · exact .inl (h.trans g)
    · exact .inl h
    · exact .inl g
    · refine .inr ⟨rfl, ?_⟩
      rcases h with h | ⟨rfl, h⟩ <;> rcases g with g | ⟨rfl, g⟩
      · exact .inl (lt_tr h g)
      · exact .inl h
      · exact .inl g
      · exact .inr ⟨rfl, lt_tr h g⟩
theorem lt_tot : ∀ a b : T ι, Lt a b ∨ a = b ∨ Lt b a
  | nil, nil => .inr (.inl rfl)
  | nil, cons _ _ _ => .inl trivial
  | cons _ _ _, nil => .inr (.inr trivial)
  | cons k X R, cons k' X' R' => by
    rcases lt_trichotomy k k' with h | rfl | h
    · exact .inl (.inl h)
    · rcases lt_tot X X' with h | rfl | h
      · exact .inl (.inr ⟨rfl, .inl h⟩)
      · rcases lt_tot R R' with h | rfl | h
        · exact .inl (.inr ⟨rfl, .inr ⟨rfl, h⟩⟩)
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inr ⟨rfl, .inr ⟨rfl, h⟩⟩))
      · exact .inr (.inr (.inr ⟨rfl, .inl h⟩))
    · exact .inr (.inr (.inl h))
noncomputable instance : LinearOrder (T ι) where
  le a b := a = b ∨ Lt a b
  lt := Lt
  le_refl a := .inl rfl
  le_trans a b c := by
    rintro (rfl | h) (rfl | g)
    · exact .inl rfl
    · exact .inr g
    · exact .inr h
    · exact .inr (lt_tr h g)
  lt_iff_le_not_ge a b := by
    constructor
    · intro h
      refine ⟨.inr h, ?_⟩
      rintro (rfl | g)
      · exact lt_irr _ h
      · exact lt_irr _ (lt_tr h g)
    · rintro ⟨rfl | h, g⟩
      · exact absurd (.inl rfl) g
      · exact h
  le_antisymm a b := by
    rintro (rfl | h) (g | g)
    · rfl
    · rfl
    · exact g.symm
    · exact absurd (lt_tr h g) (lt_irr _)
  le_total a b := by
    rcases lt_tot a b with h | rfl | h
    · exact .inl (.inr h)
    · exact .inl (.inl rfl)
    · exact .inr (.inr h)
  toDecidableLE := Classical.decRel _
end T
open T
section plain
variable {ι : Type*}
def ap : T ι → T ι → T ι | nil, y => y | cons k X R, y => cons k X (ap R y)
def one (k : ι) (X : T ι) : T ι := cons k X nil
theorem ap_nil (x : T ι) : ap x nil = x := by
  induction x with
  | nil => rfl
  | cons k X R _ ih => simp [ap, ih]
theorem ap_as (x y z : T ι) : ap (ap x y) z = ap x (ap y z) := by
  induction x with
  | nil => rfl
  | cons k X R _ ih => simp [ap, ih]
theorem ap_ne (P : T ι) {y} (h : y ≠ nil) : ap P y ≠ nil := by cases P <;> simp [ap, h]
abbrev Cx (ι : Type*) := List (T ι × ι)
def pl : Cx ι → T ι → T ι | [], X => X | (P, k) :: C, X => pl C (ap P (one k X))
theorem pl_app : ∀ (A B : Cx ι) (X), pl (A ++ B) X = pl B (pl A X)
  | [], _, _ => rfl
  | (_, _) :: A, B, _ => pl_app A B _
def it (S : T ι) (i : ι) (A : Cx ι) : ℕ → T ι | 0 => S | n + 1 => ap S (one i (pl A (it S i A n)))
def rp (P : T ι) (j : ι) (S : T ι) : ℕ → T ι | 0 => ap P (one j S) | n + 1 => ap (rp P j S n) (one j S)
def cp (j : ι) (S : T ι) : ℕ → T ι | 0 => nil | n + 1 => cons j S (cp j S n)
theorem cp_one (j : ι) (S n) : ap (cp j S n) (one j S) = cp j S (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cp, ap, ih]; rfl
theorem rp_eq (P : T ι) (j S n) : rp P j S n = ap P (cons j S (cp j S n)) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rp, ih, ap_as]; congr 1; exact cp_one j S (n + 1)
theorem last (x : T ι) : x = nil ∨ ∃ S k X, x = ap S (one k X) := by
  induction x with
  | nil => exact .inl rfl
  | cons k X R _ ih =>
    rcases ih with rfl | ⟨S, k', X', rfl⟩
    · exact .inr ⟨nil, k, X, rfl⟩
    · exact .inr ⟨cons k X S, k', X', rfl⟩
def sz : T ι → ℕ | nil => 0 | cons _ X R => sz X + sz R + 1
theorem sz_ap (x y : T ι) : sz (ap x y) = sz x + sz y := by
  induction x with
  | nil => simp [ap, sz]
  | cons k X R _ ih => simp [ap, sz, ih]; omega
theorem leaf : ∀ n (x : T ι), sz x ≤ n → x ≠ nil → ∃ C S κ, x = pl C (ap S (one κ nil))
  | 0, nil, _, h => absurd rfl h
  | 0, cons _ _ _, h, _ => by simp [sz] at h
  | n + 1, x, h, hx => by
    rcases last x with rfl | ⟨S, k, X, rfl⟩
    · exact absurd rfl hx
    by_cases e : X = nil
    · subst e; exact ⟨[], S, k, rfl⟩
    · obtain ⟨C, S', κ, rfl⟩ := leaf n X (by simp [sz_ap, one, sz] at h; omega) e
      exact ⟨C ++ [(S, k)], S', κ, by rw [pl_app]; rfl⟩
/-- `Al C x W`: along the way `C` in `x` (with more points behind) one comes to the row `W`. -/
inductive Al : Cx ι → T ι → T ι → Prop
  | nil (x) : Al [] x x
  | cons {C x P j W R} : Al C x (ap P (cons j W R)) → Al ((P, j) :: C) x W
theorem Al.self : ∀ (C : Cx ι) (W), Al C (pl C W) W
  | [], W => .nil W
  | (_, _) :: C, _ => .cons (Al.self C _)
theorem Al.split : ∀ (A : Cx ι) {B x W}, Al (A ++ B) x W → ∃ U, Al B x U ∧ Al A U W
  | [], _, _, W, h => ⟨W, h, .nil W⟩
  | (_, _) :: A, _, _, _, .cons h => by
    obtain ⟨U, h1, h2⟩ := Al.split A h
    exact ⟨U, h1, .cons h2⟩
theorem Al.sz {C : Cx ι} {x W} (h : Al C x W) : sz W ≤ sz x := by
  induction h with
  | nil => exact le_rfl
  | cons _ ih => simp [sz_ap, RoadFootIndex.sz] at ih; omega
end plain

variable {ι : Type*} [LinearOrder ι]
theorem cons_lt {k X R k' X' R'} : (cons k X R : T ι) < cons k' X' R' ↔ k < k' ∨ k = k' ∧ (X < X' ∨ X = X' ∧ R < R') := Iff.rfl
theorem nil_lt {k X R} : (nil : T ι) < cons k X R := trivial
theorem not_lt_nil (x : T ι) : ¬ x < nil := fun h => by cases x <;> exact h
theorem nil_le (x : T ι) : nil ≤ x := not_lt.1 (not_lt_nil x)
theorem ap_lt (P : T ι) {x y} : ap P x < ap P y ↔ x < y := by
  induction P with
  | nil => rfl
  | cons k X R _ ih => simp [ap, cons_lt, ih]
theorem ap_le (P : T ι) {x y} : ap P x ≤ ap P y ↔ x ≤ y := by rw [← not_lt, ap_lt, not_lt]
theorem le_ap (P x : T ι) : P ≤ ap P x := by
  conv_lhs => rw [← ap_nil P]
  exact (ap_le P).2 (nil_le x)
theorem cmp (P : T ι) : ∀ x, (∀ z, x < ap P z) ∨ (∃ z, x = ap P z) ∨ ∀ z, ap P z < x := by
  induction P with
  | nil => exact fun x => .inr (.inl ⟨x, rfl⟩)
  | cons k X R _ ih =>
    intro x
    cases x with
    | nil => exact .inl fun z => nil_lt
    | cons k' X' R' =>
      rcases lt_trichotomy k' k with h | rfl | h
      · exact .inl fun z => cons_lt.2 (.inl h)
      · rcases lt_trichotomy X' X with h | rfl | h
        · exact .inl fun z => cons_lt.2 (.inr ⟨rfl, .inl h⟩)
        · rcases ih R' with h | ⟨z, rfl⟩ | h
          · exact .inl fun z => cons_lt.2 (.inr ⟨rfl, .inr ⟨rfl, h z⟩⟩)
          · exact .inr (.inl ⟨z, rfl⟩)
          · exact .inr (.inr fun z => cons_lt.2 (.inr ⟨rfl, .inr ⟨rfl, h z⟩⟩))
        · exact .inr (.inr fun z => cons_lt.2 (.inr ⟨rfl, .inl h⟩))
      · exact .inr (.inr fun z => cons_lt.2 (.inl h))
theorem btw {P x y c : T ι} (h : ap P x ≤ c) (h' : c ≤ ap P y) : ∃ z, c = ap P z ∧ x ≤ z ∧ z ≤ y := by
  rcases cmp P c with g | ⟨z, rfl⟩ | g
  · exact absurd (g x) h.not_gt
  · exact ⟨z, rfl, (ap_le P).1 h, (ap_le P).1 h'⟩
  · exact absurd (g y) h'.not_gt
theorem row {P x : T ι} {j W R} (h : x < ap P (cons j W R)) : (∀ X, x < ap P (one j X)) ∨
    ∃ W' R', x = ap P (cons j W' R') ∧ (W' < W ∨ W' = W ∧ R' < R) := by
  rcases cmp P x with g | ⟨z, rfl⟩ | g
  · exact .inl fun X => g _
  · rw [ap_lt] at h
    cases z with
    | nil => exact .inl fun X => (ap_lt P).2 nil_lt
    | cons k X' R' =>
      rcases cons_lt.1 h with h | ⟨rfl, h⟩
      · exact .inl fun X => (ap_lt P).2 (cons_lt.2 (.inl h))
      · exact .inr ⟨X', R', rfl, h.resolve_left (lt_irrefl _) |>.2⟩
  · exact absurd (g _) h.not_gt
theorem one_lt {P : T ι} {j X Y R} (h : X < Y) : ap P (cons j X R) < ap P (one j Y) := (ap_lt P).2 (cons_lt.2 (.inr ⟨rfl, .inl h⟩))
theorem pl_lt : ∀ (C : Cx ι) {X Y}, X < Y → pl C X < pl C Y
  | [], _, _, h => h
  | (_, _) :: C, _, _, h => pl_lt C (one_lt h)
theorem pl_le (C : Cx ι) {X Y} (h : X ≤ Y) : pl C X ≤ pl C Y := by
  rcases h.eq_or_lt with rfl | h
  exacts [le_rfl, (pl_lt C h).le]

theorem Al.lt {C : Cx ι} {x V X} (a : Al C x V) : V < X → x < pl C X := by
  induction a generalizing X with
  | nil => exact id
  | cons _ ih => exact fun h => ih (one_lt h)
theorem along : ∀ (C : Cx ι) {x W}, x < pl C W → (∀ X, x < pl C X) ∨ ∃ W', Al C x W' ∧ W' < W
  | [], x, _, h => .inr ⟨x, .nil x, h⟩
  | (P, j) :: C, x, W, h => by
    rcases along C h with h | ⟨V, a, h⟩
    · exact .inl fun X => h _
    · rcases row h with g | ⟨W', R', rfl, g⟩
      · exact .inl fun X => a.lt (g X)
      · exact .inr ⟨W', .cons a, g.resolve_right fun q => not_lt_nil _ q.2⟩
theorem Al.le {C : Cx ι} {U W} (a : Al C U W) {x} (h : x ≤ U) : (∀ X, x < pl C X) ∨ ∃ W', Al C x W' ∧ W' ≤ W := by
  induction a generalizing x with
  | nil => exact .inr ⟨x, .nil x, h⟩
  | @cons C U P j W R a ih =>
    rcases ih h with h | ⟨V, a', h⟩
    · exact .inl fun X => h _
    · rcases h.eq_or_lt with rfl | h
      · exact .inr ⟨W, .cons a', le_rfl⟩
      rcases row h with g | ⟨W', R', rfl, g⟩
      · exact .inl fun X => a'.lt (g X)
      · exact .inr ⟨W', .cons a', g.elim le_of_lt fun q => q.1.le⟩

/-- The contents of points of index `≥ k` that are reached through such points. -/
def Gb (k : ι) : T ι → Set (T ι)
  | nil => ∅
  | cons j X R => {g | (k ≤ j ∧ (g = X ∨ g ∈ Gb k X)) ∨ g ∈ Gb k R}
theorem gb_cons {k j : ι} {X R g} : g ∈ Gb k (cons j X R) ↔ (k ≤ j ∧ (g = X ∨ g ∈ Gb k X)) ∨ g ∈ Gb k R := Iff.rfl
theorem gb_nil {k : ι} {g} : ¬ g ∈ Gb k nil := id
theorem gb_ap {k : ι} {g} (P Q : T ι) : g ∈ Gb k (ap P Q) ↔ g ∈ Gb k P ∨ g ∈ Gb k Q := by
  induction P with
  | nil => simp [ap, gb_nil]
  | cons j X R _ ih => rw [ap, gb_cons, ih, gb_cons, or_assoc]
theorem gb_tr {k : ι} {g h} (hh : h ∈ Gb k g) : ∀ {x}, g ∈ Gb k x → h ∈ Gb k x := by
  intro x
  induction x with
  | nil => exact id
  | cons j X R i1 i2 =>
    rintro (⟨a, rfl | b⟩ | b)
    · exact .inl ⟨a, .inr hh⟩
    · exact .inl ⟨a, .inr (i1 b)⟩
    · exact .inr (i2 b)
theorem gb_sz {k : ι} {g} : ∀ {x}, g ∈ Gb k x → sz g < sz x := by
  intro x
  induction x with
  | nil => exact fun h => h.elim
  | cons j X R i1 i2 =>
    rintro (⟨_, rfl | b⟩ | b)
    · simp only [sz]; omega
    · have := i1 b; simp only [sz]; omega
    · have := i2 b; simp only [sz]; omega
theorem gb_anti {k l : ι} (h : l ≤ k) {g} : ∀ {x}, g ∈ Gb k x → g ∈ Gb l x := by
  intro x
  induction x with
  | nil => exact id
  | cons j X R i1 i2 =>
    rintro (⟨a, b⟩ | b)
    · exact .inl ⟨h.trans a, b.imp_right i1⟩
    · exact .inr (i2 b)
theorem Al.gb {k : ι} {C x W} (a : Al C x W) (h : ∀ f ∈ C, k ≤ f.2) {g} (hg : g ∈ Gb k W) : g ∈ Gb k x := by
  induction a with
  | nil => exact hg
  | cons _ ih =>
    exact ih (fun f hf => h f (by simp [hf])) ((gb_ap _ _).2 (.inr (.inl ⟨h (_, _) (List.mem_cons_self), .inr hg⟩)))

/-- The head of `R` is at most the child `(k, X)`. -/
def Hd (k : ι) (X : T ι) : T ι → Prop | nil => True | cons k' X' _ => k' < k ∨ k' = k ∧ X' ≤ X
def Nrm : T ι → Prop | nil => True | cons k X R => Nrm X ∧ (∀ g ∈ Gb k X, g < X) ∧ Hd k X R ∧ Nrm R
theorem nrm_r : ∀ {P Q : T ι}, Nrm (ap P Q) → Nrm Q
  | nil, _, h => h
  | cons _ _ R, _, h => nrm_r (P := R) h.2.2.2
theorem nrm_l : ∀ {P Q : T ι}, Nrm (ap P Q) → Nrm P
  | nil, _, _ => trivial
  | cons _ _ nil, _, h => ⟨h.1, h.2.1, trivial, trivial⟩
  | cons _ _ (cons a b c), _, h => ⟨h.1, h.2.1, h.2.2.1, nrm_l (P := cons a b c) h.2.2.2⟩
theorem nrm_put : ∀ {P : T ι} {j V R j' V' R'}, Nrm (ap P (cons j V R)) → (j' < j ∨ j' = j ∧ V' ≤ V) → Nrm (cons j' V' R') →
    Nrm (ap P (cons j' V' R'))
  | nil, _, _, _, _, _, _, _, _, h => h
  | cons k X nil, j, V, _, j', V', _, h, q, h' => by
    refine ⟨h.1, h.2.1, ?_, h'⟩
    rcases h.2.2.1 with a | ⟨rfl, a⟩ <;> rcases q with q | ⟨rfl, q⟩
    exacts [.inl (q.trans a), .inl a, .inl q, .inr ⟨rfl, q.trans a⟩]
  | cons k X (cons a b c), _, _, _, _, _, _, h, q, h' => ⟨h.1, h.2.1, h.2.2.1, nrm_put (P := cons a b c) h.2.2.2 q h'⟩
theorem nrm_pl : ∀ (C : Cx ι) {X}, Nrm (pl C X) → Nrm X
  | [], _, h => h
  | (_, _) :: C, _, h => (nrm_r (nrm_pl C h)).1
theorem Al.nrm {C : Cx ι} {x W} (a : Al C x W) (h : Nrm x) : Nrm W := by
  induction a with
  | nil => exact h
  | cons _ ih => exact (nrm_r (ih h)).1
theorem Al.ok {C : Cx ι} {x W P j} (a : Al ((P, j) :: C) x W) (h : Nrm x) : ∀ g ∈ Gb j W, g < W := by
  cases a with
  | cons a => exact (nrm_r (a.nrm h)).2.1

/-! ### Calls of normal terms are normal -/

/-- Each `h` in `Gb k x` is below `c` or below something in `Gb k c`. -/
def Dm (k : ι) (x c : T ι) : Prop := ∀ h ∈ Gb k x, h < c ∨ ∃ h' ∈ Gb k c, h ≤ h'
theorem cons_ge {Z W : T ι} (h : Z ≤ W) {j R} : one j Z ≤ cons j W R := by
  rcases h.eq_or_lt with rfl | h
  · exact not_lt.1 fun q => by
      rcases cons_lt.1 q with q | ⟨_, q | ⟨_, q⟩⟩
      exacts [lt_irrefl _ q, lt_irrefl _ q, not_lt_nil _ q]
  · exact (cons_lt.2 (.inr ⟨rfl, .inl h⟩)).le
theorem Al.ge {C : Cx ι} {c W} (a : Al C c W) {Z} (h : Z ≤ W) : pl C Z ≤ c := by
  induction a generalizing Z with
  | nil => exact h
  | cons _ ih => exact ih ((ap_le _).2 (cons_ge h))
/-- The same with a fixed target. -/
theorem Al.dmt {k : ι} {C c W} (a : Al C c W) (hC : ∀ f ∈ C, k ≤ f.2) {Z} (h : Z ≤ W) (d : Dm k Z c) : Dm k (pl C Z) c := by
  induction a generalizing Z with
  | nil => exact d
  | @cons C c P j W R a ih =>
    have hC' : ∀ f ∈ C, k ≤ f.2 := fun f hf => hC f (by simp [hf])
    refine ih hC' ((ap_le P).2 (cons_ge h)) (fun g hg => ?_)
    rcases (gb_ap _ _).1 hg with q | ⟨l, rfl | q⟩ | q
    · exact .inr ⟨g, a.gb hC' ((gb_ap _ _).2 (.inl q)), le_rfl⟩
    · exact .inr ⟨W, a.gb hC' ((gb_ap _ _).2 (.inr (.inl ⟨l, .inl rfl⟩))), h⟩
    · exact d g q
    · exact q.elim
theorem Al.dm {k : ι} {C c W} (a : Al C c W) {Z} (h : Z ≤ W) (d : Dm k Z W) : Dm k (pl C Z) c := by
  induction a generalizing Z with
  | nil => exact d
  | @cons C c P j W R _ ih =>
    refine ih ((ap_le P).2 ?_) fun g hg => ?_
    · exact cons_ge h
    · right
      rcases (gb_ap _ _).1 hg with q | ⟨a, rfl | q⟩ | q
      · exact ⟨g, (gb_ap _ _).2 (.inl q), le_rfl⟩
      · exact ⟨W, (gb_ap _ _).2 (.inr (.inl ⟨a, .inl rfl⟩)), h⟩
      · rcases d g q with q | ⟨h', q, q'⟩
        · exact ⟨W, (gb_ap _ _).2 (.inr (.inl ⟨a, .inl rfl⟩)), q.le⟩
        · exact ⟨h', (gb_ap _ _).2 (.inr (.inl ⟨a, .inr q⟩)), q'⟩
      · exact q.elim
theorem desc {k : ι} {U' U} (hU : ∀ g ∈ Gb k U, g < U) (hl : U' < U) (H : ∀ c, U' ≤ c → c ≤ U → Dm k U' c) : ∀ g ∈ Gb k U', g < U' := by
  have h0 : ∀ g ∈ Gb k U', g < U := fun g hg => by
    rcases H U hl.le le_rfl g hg with q | ⟨h', q, q'⟩
    exacts [q, q'.trans_lt (hU _ q)]
  have : ∀ n, ∀ g ∈ Gb k U', sz g < n → g < U' := by
    intro n
    induction n with
    | zero => exact fun _ _ h => absurd h (Nat.not_lt_zero _)
    | succ n ih =>
      intro g hg hn
      by_contra q
      rw [not_lt] at q
      rcases H g q (h0 g hg).le g hg with p | ⟨h', p, p'⟩
      · exact lt_irrefl _ p
      · exact (ih h' (gb_tr p hg) (by have := gb_sz p; omega)).not_ge (q.trans p')
  exact fun g hg => this _ g hg (Nat.lt_succ_self _)
theorem frame {k : ι} {C0 Z W} (hZ : Z < W) (h : ∀ c W', Al C0 c W' → Z ≤ W' → W' ≤ W → Dm k (pl C0 Z) c)
    (hU : ∀ g ∈ Gb k (pl C0 W), g < pl C0 W) : ∀ g ∈ Gb k (pl C0 Z), g < pl C0 Z := by
  refine desc hU (pl_lt _ hZ) fun c h1 h2 => ?_
  rcases (Al.self C0 W).le h2 with q | ⟨W', a, q⟩
  · exact absurd (q Z) h1.not_gt
  · exact h c W' a (not_lt.1 fun p => (a.lt p).not_ge h1) q
theorem keep {Z W : T ι} (hZ : Z < W) : ∀ (C1 C0 : Cx ι), (∀ A P k B, C0 ++ C1 = A ++ (P, k) :: B → ∀ c W', Al A c W' → Z ≤ W' → W' ≤ W →
    Dm k (pl A Z) c) → Nrm (pl C0 Z) → Nrm (pl (C0 ++ C1) W) → Nrm (pl (C0 ++ C1) Z)
  | [], C0, _, h, _ => by simpa using h
  | (P, k) :: C1, C0, H, h, h' => by
    have e : C0 ++ (P, k) :: C1 = (C0 ++ [(P, k)]) ++ C1 := by simp
    have n1 : Nrm (ap P (one k (pl C0 W))) := by
      rw [e, pl_app, pl_app] at h'; exact nrm_pl C1 h'
    rw [e] at H h' ⊢
    refine keep hZ C1 _ H ?_ h'
    rw [pl_app]
    refine nrm_put n1 (.inr ⟨rfl, (pl_lt _ hZ).le⟩) ⟨h, ?_, trivial, trivial⟩
    exact frame hZ (H C0 P k C1 e.symm) (nrm_r n1).2.1

theorem s_lt (S : T ι) (k X) : S < ap S (one k X) := by
  conv_lhs => rw [← ap_nil S]
  exact (ap_lt S).2 nil_lt
theorem rp_lt (P : T ι) (j S κ n) : rp P j S n < ap P (one j (ap S (one κ nil))) := by
  rw [rp_eq]; exact one_lt (s_lt _ _ _)
theorem it_lt (S : T ι) {i κ} (h : i < κ) (A n) : it S i A n < ap S (one κ nil) := by
  cases n with
  | zero => exact s_lt _ _ _
  | succ n => exact (ap_lt S).2 (cons_lt.2 (.inl h))
theorem it_mono (S : T ι) (i A n) : it S i A n < it S i A (n + 1) := by
  induction n with
  | zero => exact s_lt _ _ _
  | succ n ih => exact one_lt (pl_lt _ ih)
theorem it_le (S : T ι) (i A) {m n} (h : m ≤ n) : it S i A m ≤ it S i A n :=
  (strictMono_nat_of_lt_succ (it_mono S i A)).monotone h

theorem nrm_side {P : T ι} {j B S κ} (n) (h : Nrm (pl ((P, j) :: B) (ap S (one κ nil)))) : Nrm (pl B (rp P j S n)) := by
  have n1 : Nrm (ap P (one j (ap S (one κ nil)))) := nrm_pl B h
  have ok : ∀ g ∈ Gb j S, g < S := by
    refine desc (nrm_r n1).2.1 (s_lt _ _ _) fun c h1 h2 g hg => ?_
    obtain ⟨z, rfl, _⟩ := btw (P := S) (x := nil) (by rwa [ap_nil]) h2
    exact .inr ⟨g, (gb_ap _ _).2 (.inl hg), le_rfl⟩
  have nS : Nrm S := nrm_l (nrm_r n1).1
  have nc : ∀ n, Nrm (cons j S (cp j S n)) := by
    intro n
    induction n with
    | zero => exact ⟨nS, ok, trivial, trivial⟩
    | succ n ih => exact ⟨nS, ok, .inr ⟨rfl, le_rfl⟩, ih⟩
  refine keep (rp_lt P j S κ n) B [] (fun A Q k B' _ c W' a h1 h2 => a.dm h1 fun g hg => .inr ?_) ?_ h
  · rw [rp_eq] at h1 hg
    obtain ⟨z, rfl, h1, h2⟩ := btw h1 h2
    cases z with
    | nil => exact absurd nil_lt h1.not_gt
    | cons j' Y R =>
      have hj : j' = j := by
        rcases lt_trichotomy j' j with q | q | q
        · exact absurd (cons_lt.2 (.inl q)) h1.not_gt
        · exact q
        · exact absurd (cons_lt.2 (.inl q)) h2.not_gt
      subst hj
      have h1 : S ≤ Y := not_lt.1 fun q => h1.not_gt (cons_lt.2 (.inr ⟨rfl, .inl q⟩))
      have h2 : Y ≤ ap S (one κ nil) := not_lt.1 fun q => h2.not_gt (cons_lt.2 (.inr ⟨rfl, .inl q⟩))
      obtain ⟨z, rfl, _⟩ := btw (P := S) (x := nil) (by rwa [ap_nil]) h2
      have key : ∀ n, g ∈ Gb k (cp j' S n) → k ≤ j' ∧ (g = S ∨ g ∈ Gb k S) := by
        intro n
        induction n with
        | zero => exact fun h => h.elim
        | succ n ih => exact fun h => h.elim id ih
      rcases (gb_ap _ _).1 hg with q | q
      · exact ⟨g, (gb_ap _ _).2 (.inl q), le_rfl⟩
      · obtain ⟨hk, rfl | q⟩ := key (n + 1) q
        · exact ⟨_, (gb_ap _ _).2 (.inr (.inl ⟨hk, .inl rfl⟩)), h1⟩
        · exact ⟨g, (gb_ap _ _).2 (.inr (.inl ⟨hk, .inr ((gb_ap _ _).2 (.inl q))⟩)), le_rfl⟩
  · change Nrm (rp P j S n)
    rw [rp_eq]
    exact nrm_put n1 (.inr ⟨rfl, (s_lt _ _ _).le⟩) (nc n)

theorem dm_it {k i κ : ι} {A : Cx ι} {S c W' n} (hk : k ≤ i) (hA : ∀ f ∈ A, i < f.2) (a : Al A c W') (h1 : it S i A n ≤ W')
    (h2 : W' ≤ ap S (one κ nil)) : ∀ m ≤ n, Dm k (pl A (it S i A m)) c := by
  have hA' : ∀ f ∈ A, k ≤ f.2 := fun f hf => hk.trans (hA f hf).le
  have h0 : ap S nil ≤ W' := by rw [ap_nil]; exact (it_le S i A (Nat.zero_le n)).trans h1
  obtain ⟨z, rfl, _⟩ := btw h0 h2
  have hS : ∀ g ∈ Gb k S, g ∈ Gb k c := fun g hg => a.gb hA' ((gb_ap _ _).2 (.inl hg))
  intro m
  induction m with
  | zero => exact fun _ => a.dmt hA' (by rwa [ap_nil] at h0) fun g hg => .inr ⟨g, hS g hg, le_rfl⟩
  | succ m ih =>
    intro hm
    refine a.dmt hA' ((it_le S i A hm).trans h1) fun g hg => ?_
    rcases (gb_ap _ _).1 hg with q | ⟨_, rfl | q⟩ | q
    · exact .inr ⟨g, hS g q, le_rfl⟩
    · exact .inl ((pl_lt A (it_mono S i A m)).trans_le ((pl_le A (it_le S i A hm)).trans (a.ge h1)))
    · exact ih (by omega) g q
    · exact q.elim
theorem gb_it {k i : ι} (h : i < k) (S : T ι) (A n) {g} (hg : g ∈ Gb k (it S i A n)) : g ∈ Gb k S := by
  cases n with
  | zero => exact hg
  | succ n =>
    rcases (gb_ap _ _).1 hg with q | ⟨q, _⟩ | q
    exacts [q, absurd h q.not_gt, q.elim]
theorem dm_hi {k i κ : ι} (h : i < k) {A C : Cx ι} {S c W' n} (a : Al C c W') (h1 : it S i A n ≤ W')
    (h2 : W' ≤ ap S (one κ nil)) : Dm k (pl C (it S i A n)) c := by
  have h0 : ap S nil ≤ W' := by rw [ap_nil]; exact (it_le S i A (Nat.zero_le n)).trans h1
  obtain ⟨z, rfl, _⟩ := btw h0 h2
  exact a.dm h1 fun g hg => .inr ⟨g, (gb_ap _ _).2 (.inl (gb_it h S A n hg)), le_rfl⟩
theorem nrm_go {A B : Cx ι} {S i κ P j} (n) (hi : i < κ) (hA : ∀ f ∈ A, i < f.2) (hj : j ≤ i)
    (h : Nrm (pl (A ++ (P, j) :: B) (ap S (one κ nil)))) : Nrm (pl (A ++ (P, j) :: B) (it S i A n)) := by
  have n1 : Nrm (ap P (one j (pl A (ap S (one κ nil))))) := by rw [pl_app] at h; exact nrm_pl B h
  have n2 : Nrm (pl A (ap S (one κ nil))) := (nrm_r n1).1
  have n3 := nrm_pl A n2
  have ok : ∀ n, ∀ g ∈ Gb i (pl A (it S i A n)), g < pl A (it S i A n) := fun n =>
    frame (it_lt S hi A n) (fun c W' a h1 h2 => dm_it le_rfl hA a h1 h2 n le_rfl) fun g hg => (nrm_r n1).2.1 g (gb_anti hj hg)
  have nA : ∀ n, Nrm (it S i A n) → Nrm (pl A (it S i A n)) := fun n hn =>
    keep (it_lt S hi A n) A [] (fun A1 Q k A2 e c W' a h1 h2 => dm_hi (hA (Q, k) (by rw [show A = _ from e]; simp)) a h1 h2) hn n2
  have nI : ∀ n, Nrm (it S i A n) := by
    intro n
    induction n with
    | zero => exact nrm_l n3
    | succ n ih => exact nrm_put n3 (.inl hi) ⟨nA n ih, ok n, trivial, trivial⟩
  refine keep (it_lt S hi A n) (A ++ (P, j) :: B) [] (fun A1 Q k A2 e c W' a h1 h2 => ?_) (nI n) h
  by_cases hk : i < k
  · exact dm_hi hk a h1 h2
  · rw [not_lt] at hk
    rw [List.nil_append] at e
    have : ∃ B0, A1 = A ++ B0 := by
      rcases List.append_eq_append_iff.1 e with ⟨a', e1, _⟩ | ⟨c', e1, e2⟩
      · exact ⟨a', e1⟩
      · cases c' with
        | nil => exact ⟨[], by simpa using e1.symm⟩
        | cons f c' =>
          cases e2
          exact absurd (hA (Q, k) (by rw [e1]; simp)) hk.not_gt
    obtain ⟨B0, rfl⟩ := this
    obtain ⟨V, b, b'⟩ := a.split
    rw [pl_app]
    exact b.dm (b'.ge h1) (dm_it hk hA b' h1 h2 n le_rfl)

/-- One call, with greatest reach. -/
inductive Call : T ι → T ι → Prop
  | off (S κ) : Call (ap S (one κ nil)) S
  | side (P j B S κ n) : Call (pl ((P, j) :: B) (ap S (one κ nil))) (pl B (rp P j S n))
  | go (A B S κ i n) : i < κ → (∀ f ∈ A, i < f.2) → (∀ f B', B = f :: B' → f.2 ≤ i) →
      Call (pl (A ++ B) (ap S (one κ nil))) (pl (A ++ B) (it S i A n))
/-- **Each call falls.** -/
theorem call_lt {t r : T ι} (h : Call t r) : r < t := by
  cases h with
  | off S κ => exact s_lt _ _ _
  | side P j B S κ n => exact pl_lt B (rp_lt _ _ _ _ _)
  | go A B S κ i n h => exact pl_lt _ (it_lt S h A n)

section ground
variable [OrderBot ι]
/-- All children have index `⊥`: a sum of terms `D_0 a`. -/
def Gr : T ι → Prop | nil => True | cons k _ R => k = ⊥ ∧ Gr R
theorem gr_ap (P Q : T ι) : Gr (ap P Q) ↔ Gr P ∧ Gr Q := by
  induction P with
  | nil => simp [ap, Gr]
  | cons k X R _ ih => simp [ap, Gr, ih, and_assoc]
theorem gr_pl : ∀ (C : Cx ι) {X Y}, C ≠ [] → Gr (pl C X) → Gr (pl C Y)
  | [], _, _, h, _ => absurd rfl h
  | [(P, j)], _, _, _, h => by
    obtain ⟨a, b, _⟩ := (gr_ap _ _).1 h
    exact (gr_ap _ _).2 ⟨a, b, trivial⟩
  | (_, _) :: f :: C, _, _, _, h => gr_pl (f :: C) (by simp) h
theorem gr_no : ∀ (A : Cx ι) {i P k X}, i < k → (∀ f ∈ A, i < f.2) → ¬ Gr (pl A (ap P (one k X)))
  | [], _, _, _, _, h, _, g => by
    have := ((gr_ap _ _).1 g).2.1
    subst this; exact not_lt_bot h
  | (Q, j) :: A, _, _, _, _, _, hA, g => gr_no A (hA (Q, j) (by simp)) (fun f hf => hA f (by simp [hf])) g
theorem call_gr {t r : T ι} (h : Call t r) (g : Gr t) : Gr r := by
  cases h with
  | off S κ => exact ((gr_ap _ _).1 g).1
  | side P j B S κ n =>
    by_cases hB : B = []
    · subst hB
      obtain ⟨a, b, _⟩ := (gr_ap P _).1 g
      change Gr (rp P j S n)
      induction n with
      | zero => exact (gr_ap _ _).2 ⟨a, b, trivial⟩
      | succ n ih => exact (gr_ap _ _).2 ⟨ih, b, trivial⟩
    · exact gr_pl B hB g
  | go A B S κ i n h hA hB =>
    by_cases hC : A ++ B = []
    · rw [hC] at g
      exact absurd g (gr_no [] h (by simp))
    · exact gr_pl _ hC g
/-- **Calls of normal sums of terms `D_0 a` give normal sums.** -/
theorem call_nrm {t r : T ι} (h : Call t r) (g : Gr t) (n : Nrm t) : Nrm r := by
  cases h with
  | off S κ => exact nrm_l n
  | side P j B S κ m => exact nrm_side m n
  | go A B S κ i m h hA hB =>
    cases B with
    | nil => rw [List.append_nil] at g; exact absurd g (gr_no A h hA)
    | cons f B => exact nrm_go m h hA (hB f B rfl) n

/-! ### Everything smaller is passed -/

omit [OrderBot ι] in
theorem climb {A : Cx ι} {S k U Y0 R} (a : Al A U (ap S (cons k Y0 R))) (h0 : Y0 < U) :
    ∀ m, ∀ Y, sz Y < m → Y ≤ Y0 → ∃ n, Y < pl A (it S k A n) := by
  intro m
  induction m with
  | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
  | succ m ih =>
    intro Y hm hY
    rcases a.le (hY.trans h0.le) with q | ⟨W', b, q⟩
    · exact ⟨0, q _⟩
    have : (∀ X, W' < ap S (one k X)) ∨ ∃ Y' R', W' = ap S (cons k Y' R') ∧ Y' ≤ Y0 := by
      rcases q.eq_or_lt with rfl | q
      · exact .inr ⟨_, _, rfl, le_rfl⟩
      · exact (row q).imp_right fun ⟨Y', R', e, q⟩ => ⟨Y', R', e, q.elim le_of_lt fun q => q.1.le⟩
    rcases this with q | ⟨Y', R', rfl, q'⟩
    · exact ⟨1, b.lt (q _)⟩
    · obtain ⟨n, hn⟩ := ih Y' (by have := b.sz; simp only [sz_ap, sz] at this; omega) q'
      exact ⟨n + 1, b.lt (one_lt hn)⟩
omit [OrderBot ι] in
theorem below {S W : T ι} {κ} (h : W < ap S (one κ nil)) : W ≤ S ∨ ∃ k < κ, ∃ Y R, W = ap S (cons k Y R) := by
  rcases cmp S W with g | ⟨z, rfl⟩ | g
  · have := g nil; rw [ap_nil] at this; exact .inl this.le
  · cases z with
    | nil => rw [ap_nil]; exact .inl le_rfl
    | cons k Y R =>
      rcases cons_lt.1 ((ap_lt S).1 h) with h | ⟨_, h | ⟨_, h⟩⟩
      exacts [.inr ⟨k, h, Y, R, rfl⟩, absurd h (not_lt_nil _), absurd h (not_lt_nil _)]
  · exact absurd (g _) h.not_gt
omit [OrderBot ι] in
theorem ex_max (i : ι) : ∀ C : Cx ι, ∃ A B, C = A ++ B ∧ (∀ f ∈ A, i < f.2) ∧ ∀ f B', B = f :: B' → f.2 ≤ i
  | [] => ⟨[], [], rfl, by simp, by simp⟩
  | f :: C => by
    by_cases h : i < f.2
    · obtain ⟨A, B, rfl, h1, h2⟩ := ex_max i C
      exact ⟨f :: A, B, rfl, by simpa [h] using h1, h2⟩
    · exact ⟨[], f :: C, rfl, by simp, fun g B' e => by cases e; exact not_lt.1 h⟩
/-- **Each smaller normal sum is passed by one call.** -/
theorem pass {s t : T ι} (hs : Nrm s) (ht : Gr t) (h : s < t) : ∃ r, Call t r ∧ s ≤ r := by
  obtain ⟨C, S, κ, rfl⟩ := leaf _ t le_rfl (fun e => not_lt_nil s (e ▸ h))
  have go : ∀ i < κ, ∀ A B n, C = A ++ B → (∀ f ∈ A, i < f.2) → (∀ f B', B = f :: B' → f.2 ≤ i) → s ≤ pl C (it S i A n) →
      ∃ r, Call (pl C (ap S (one κ nil))) r ∧ s ≤ r := by
    rintro i hi A B n rfl h1 h2 h3
    exact ⟨_, .go A B S κ i n hi h1 h2, h3⟩
  by_cases hκ : κ = ⊥
  · subst hκ
    have low : ∀ {W}, W < ap S (one ⊥ nil) → W ≤ S := fun h => (below h).resolve_right fun ⟨_, h, _⟩ => not_lt_bot h
    cases C with
    | nil => exact ⟨S, .off S ⊥, low h⟩
    | cons f B =>
      obtain ⟨P, j⟩ := f
      rcases along _ h with q | ⟨W', a, q⟩
      · exact ⟨_, .side P j B S ⊥ 0, (q S).le⟩
      · have q := low q
        obtain ⟨R, a⟩ : ∃ R, Al B s (ap P (cons j W' R)) := by cases a with | cons a => exact ⟨_, a⟩
        have key : ∀ m R, sz R < m → ∀ W', W' ≤ S → Nrm (cons j W' R) → ∃ n, cons j W' R < cons j S (cp j S n) := by
          intro m
          induction m with
          | zero => exact fun _ h => absurd h (Nat.not_lt_zero _)
          | succ m ih =>
            intro R hm W' q hn
            rcases q.lt_or_eq with q | rfl
            · exact ⟨0, cons_lt.2 (.inr ⟨rfl, .inl q⟩)⟩
            cases R with
            | nil => exact ⟨1, cons_lt.2 (.inr ⟨rfl, .inr ⟨rfl, nil_lt⟩⟩)⟩
            | cons k X R =>
              rcases hn.2.2.1 with q | ⟨rfl, q⟩
              · exact ⟨1, cons_lt.2 (.inr ⟨rfl, .inr ⟨rfl, cons_lt.2 (.inl q)⟩⟩)⟩
              · obtain ⟨n, hn⟩ := ih R (by simp only [sz] at hm; omega) X q hn.2.2.2
                exact ⟨n + 1, cons_lt.2 (.inr ⟨rfl, .inr ⟨rfl, hn⟩⟩)⟩
        obtain ⟨n, hn⟩ := key _ R (Nat.lt_succ_self _) W' q (nrm_r (a.nrm hs))
        refine ⟨_, .side P j B S ⊥ n, (a.lt ?_).le⟩
        rw [rp_eq]; exact (ap_lt P).2 hn
  · have hb : ⊥ < κ := bot_lt_iff_ne_bot.2 hκ
    rcases along _ h with q | ⟨W', a, q⟩
    · obtain ⟨A, B, e, h1, h2⟩ := ex_max ⊥ C
      exact go ⊥ hb A B 0 e h1 h2 (q _).le
    rcases below q with q | ⟨k, hk, Y0, R, rfl⟩
    · obtain ⟨A, B, e, h1, h2⟩ := ex_max ⊥ C
      exact go ⊥ hb A B 1 e h1 h2 (a.lt (q.trans_lt (s_lt _ _ _))).le
    · obtain ⟨A, B, rfl, h1, h2⟩ := ex_max k C
      cases B with
      | nil => rw [List.append_nil] at ht; exact absurd ht (gr_no A hk h1)
      | cons f B =>
        obtain ⟨P, j⟩ := f
        have hj : j ≤ k := h2 _ B rfl
        obtain ⟨U, b, b'⟩ := a.split
        have h0 : Y0 < U := b.ok hs _ (b'.gb (fun f hf => hj.trans (h1 f hf).le) ((gb_ap _ _).2 (.inr (.inl ⟨hj, .inl rfl⟩))))
        obtain ⟨n, hn⟩ := climb b' h0 _ Y0 (Nat.lt_succ_self _) le_rfl
        exact go k hk A _ (n + 1) rfl h1 h2 (a.lt (one_lt hn)).le
end ground
end LogicUnity.CrossRepo.RoadFootIndex
