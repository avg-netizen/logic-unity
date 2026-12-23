import LogicUnity.CrossRepo.RoadCrossRootMainCoitDirName
import LogicUnity.CrossRepo.RoadCrossRootMainCoitElemCert

/-!
# Statements about a transitive set, and maps that keep bounded formulas

`Ud n Q`: the relation Q on a transitive set X with a predicate V is given by one formula in ∈ and V, the same for all X and V. The quantifiers
of the formula run over X. The tactic `udf` proves this for relations that are written with quantifiers over X.

`Ud.transfer`: S and T are transitive, j : S → T keeps bounded formulas in ∈ and V, V'. If B ∈ S is transitive then Q holds in B at v if and only if
it holds in j(B) at j ∘ v.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
namespace Dir
open Set Ordinal FirstOrder Cardinal
open Rel Cert

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-- **Given by one formula in all transitive sets.** -/
def Ud (n : ℕ) (Q : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → Prop) : Prop :=
  ∃ φ : F n, ∀ V X, Trans' X → ∀ v, Q V X v ↔ In' V X φ v
/-- A variable. -/
def Vx (n : ℕ) (f : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → X) : Prop := ∃ i, ∀ V X v, f V X v = v i

section Closure
variable {n : ℕ} {Q R : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → Prop} {f g h : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → X}

theorem Ud.congr (k : Ud n Q) (e : ∀ V X, Trans' X → ∀ v, R V X v ↔ Q V X v) : Ud n R := by
  obtain ⟨φ, k⟩ := k; exact ⟨φ, fun V X t v => (e V X t v).trans (k V X t v)⟩
theorem Ud.sub (k : Ud n Q) {m : ℕ} {f : Fin n → ∀ (_ X : Set ZFSet.{u}), (Fin m → X) → X} (hf : ∀ i, Vx m (f i)) :
    Ud m fun V X v => Q V X fun i => f i V X v := by
  choose ρ e using hf
  obtain ⟨φ, k⟩ := k
  refine ⟨Rel.sub.{u+1} φ ρ, fun V X t v => ?_⟩
  refine Iff.trans ?_ (tr_sub _ _ φ ρ v).symm
  exact (iff_of_eq (congrArg _ (funext fun i => e i V X v))).trans (k V X t _)
theorem Ud.false : Ud.{u} n fun _ _ _ => False := ⟨bot', fun _ _ _ _ => Iff.rfl⟩
theorem Ud.imp (k : Ud n Q) (l : Ud n R) : Ud n fun V X v => Q V X v → R V X v := by
  obtain ⟨φ, k⟩ := k; obtain ⟨ψ, l⟩ := l
  exact ⟨imp' φ ψ, fun V X t v => imp_congr (k V X t v) (l V X t v)⟩
theorem Ud.not (k : Ud n Q) : Ud n fun V X v => ¬ Q V X v := k.imp .false
theorem Ud.and (k : Ud n Q) (l : Ud n R) : Ud n fun V X v => Q V X v ∧ R V X v := (k.imp l.not).not.congr fun _ _ _ _ => by tauto
theorem Ud.or (k : Ud n Q) (l : Ud n R) : Ud n fun V X v => Q V X v ∨ R V X v := (k.not.imp l).congr fun _ _ _ _ => by tauto
theorem Ud.iff (k : Ud n Q) (l : Ud n R) : Ud n fun V X v => (Q V X v ↔ R V X v) := ((k.imp l).and (l.imp k)).congr fun _ _ _ _ => by tauto
theorem Ud.all {Q : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → X → Prop} (k : Ud (n+1) fun V X v => Q V X (Fin.init v) (v (Fin.last n))) :
    Ud n fun V X v => ∀ y : X, Q V X v y := by
  obtain ⟨φ, k⟩ := k
  refine ⟨all' fun _ => φ, fun V X t v => ?_⟩
  refine Iff.trans (forall_congr' fun y => ?_) (tr_all _ _ _ _).symm
  have := k V X t (Fin.snoc v y)
  simp only [Fin.init_snoc, Fin.snoc_last] at this
  exact this
theorem Ud.ex {Q : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → X → Prop} (k : Ud (n+1) fun V X v => Q V X (Fin.init v) (v (Fin.last n))) :
    Ud n fun V X v => ∃ y : X, Q V X v y := (Ud.all (Q := fun V X v y => ¬ Q V X v y) k.not).not.congr fun _ _ _ _ => by simp
theorem Ud.mem (hf : Vx n f) (hg : Vx n g) : Ud n fun V X v => (f V X v).1 ∈ (g V X v).1 := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg
  exact ⟨mem' i j, fun V X t v => by simp only [hi, hj]; exact Iff.rfl⟩
theorem Ud.eq (hf : Vx n f) (hg : Vx n g) : Ud n fun V X v => (f V X v).1 = (g V X v).1 := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg
  exact ⟨eq' i j, fun V X t v => by simp only [hi, hj]; exact Subtype.ext_iff.symm⟩
theorem Ud.eqx (hf : Vx n f) (hg : Vx n g) : Ud n fun V X v => f V X v = g V X v := (Ud.eq hf hg).congr fun _ _ _ _ => Subtype.ext_iff
theorem Ud.big (hf : Vx n f) : Ud n fun V X v => (f V X v).1 ∈ V := by
  obtain ⟨i, hi⟩ := hf
  exact ⟨big' i, fun V X t v => by simp only [hi]; exact Iff.rfl⟩
theorem Ud.pair (hf : Vx n f) (hg : Vx n g) (hh : Vx n h) : Ud n fun V X v => (f V X v).1 = ZFSet.pair (g V X v).1 (h V X v).1 := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg; obtain ⟨k, hk⟩ := hh
  exact ⟨pairF i j k, fun V X t v => by simp only [hi, hj, hk]; exact (tr_pairF t i j k v).symm⟩
theorem Ud.at (hf : Vx n f) (hg : Vx n g) (hh : Vx n h) : Ud n fun V X v => ZFSet.pair (g V X v).1 (h V X v).1 ∈ (f V X v).1 := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg; obtain ⟨k, hk⟩ := hh
  exact ⟨atF i j k, fun V X t v => by simp only [hi, hj, hk]; exact (tr_atF t i j k v).symm⟩
theorem Ud.ord (hf : Vx n f) : Ud n fun V X v => (f V X v).1.IsOrdinal := by
  obtain ⟨i, hi⟩ := hf
  exact ⟨ordF i, fun V X t v => by simp only [hi]; exact (tr_ordF t i v).symm⟩
end Closure

/-- Proves that a relation is given by one formula. -/
macro "udf" : tactic => `(tactic| repeat' first
  | assumption
  | with_reducible exact Ud.false
  | with_reducible apply Ud.iff
  | with_reducible apply Ud.and
  | with_reducible apply Ud.or
  | with_reducible apply Ud.not
  | with_reducible apply Ud.imp
  | with_reducible apply Ud.all
  | with_reducible apply Ud.ex
  | with_reducible apply Ud.pair
  | with_reducible apply Ud.eq
  | with_reducible apply Ud.eqx
  | with_reducible apply Ud.at
  | with_reducible apply Ud.big
  | with_reducible apply Ud.mem
  | with_reducible apply Ud.ord
  | exact ⟨_, fun _ _ _ => rfl⟩)

/-! ### Transfer -/

section Transfer
variable {S T V V' : Set ZFSet.{u}}

/-- j keeps bounded formulas in both directions. -/
def Bdd (V V' : Set ZFSet.{u}) (j : S → T) : Prop :=
  ∀ (n : ℕ) (φ : Fm n) (x : Fin n → S), φ.Sat (ZV V) (fun i => (x i).1) ↔ φ.Sat (ZV V') fun i => (j (x i)).1

variable {j : S → T} (hj : Bdd V V' j)
include hj

theorem Bdd.bd {n : ℕ} {Q : ∀ S : Str.{u+1}, (Fin n → S.M) → Prop} (hQ : Bd n Q) (x : Fin n → S) :
    Q (ZV V) (fun i => (x i).1) ↔ Q (ZV V') fun i => (j (x i)).1 := by
  obtain ⟨φ, e⟩ := hQ; rw [e, e]; exact hj n φ x

theorem Bdd.mem {x y : S} : x.1 ∈ y.1 ↔ (j x).1 ∈ (j y).1 :=
  hj.bd (Q := fun S x => S.E (x 0) (x 1)) (Bd.mem ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩) ![x, y]

theorem Bdd.trans {B : S} (h : Trans' {z | z ∈ B.1}) : Trans' {z | z ∈ (j B).1} := by
  have b : Bd.{u+1} 1 fun S x => ∀ y, S.E y (x 0) → ∀ z, S.E z y → S.E z (x 0) := by bdf
  exact fun y hy z hz => (hj.bd b ![B]).mp (fun y hy z hz => h y hy z hz) y hy z hz

/-- **Transfer.** -/
theorem Ud.transfer {n : ℕ} {Q : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → Prop} (hQ : Ud n Q) {B : S} (tB : Trans' {z | z ∈ B.1}) (v : Fin n → S)
    (hv : ∀ i, (v i).1 ∈ B.1) : Q V {z | z ∈ B.1} (fun i => ⟨(v i).1, hv i⟩) ↔ Q V' {z | z ∈ (j B).1} fun i => ⟨(j (v i)).1, hj.mem.mp (hv i)⟩ := by
  obtain ⟨φ, k⟩ := hQ
  obtain ⟨ψ, hψ⟩ := exists_rel n φ (n+1) Fin.castSucc (Fin.last n)
  have e1 := hψ V {z | z ∈ B.1} (fun i => ((Fin.snoc v B : Fin (n+1) → S) i).1) (fun i => ⟨(v i).1, hv i⟩) (fun z => by simp only [Fin.snoc_last]; exact Iff.rfl)
    fun i => by simp only [Fin.snoc_castSucc]
  have e2 := hψ V' {z | z ∈ (j B).1} (fun i => (j ((Fin.snoc v B : Fin (n+1) → S) i)).1) (fun i => ⟨(j (v i)).1, hj.mem.mp (hv i)⟩)
    (fun z => by simp only [Fin.snoc_last]; exact Iff.rfl) fun i => by simp only [Fin.snoc_castSucc]
  exact (k _ _ tB _).trans (e1.symm.trans ((hj _ ψ _).trans (e2.trans (k _ _ (hj.trans tB) _).symm)))

end Transfer

/-! ### The formulas for pairs of ordinals, truth and names -/

section Def
variable (V X : Set ZFSet.{u}) (P A G d : X)

/-- z is the number k. -/
def NuX (k : ℕ) (z : X) : Prop := z.1 = (k : Ordinal.{u}).toZFSet
/-- p is the number of the pair (a, b), by the set P. -/
def PrX (a b p : X) : Prop := ∃ q : X, q.1 = ZFSet.pair a.1 b.1 ∧ ZFSet.pair q.1 p.1 ∈ P.1
/-- z is the first entry of c. -/
def P1X (c z : X) : Prop := (∃ m : X, PrX X P z m c) ∨ ¬ LimX X c.1 ∧ NuX X 0 z
/-- z is the second entry of c. -/
def P2X (c z : X) : Prop := (∃ m : X, PrX X P m z c) ∨ ¬ LimX X c.1 ∧ NuX X 0 z
/-- The code e is true at level b, by the set A. -/
def TrX (b e w : X) : Prop := ∃ r : X, PrX X P b e r ∧ ∃ s : X, PrX X P r w s ∧ s.1 ∈ A.1
/-- c is an element of a. -/
def InX (a c : X) : Prop := ∃ b : X, P1X X P a b ∧ ∃ m : X, P2X X P a m ∧ ∃ e : X, P1X X P m e ∧ ∃ p : X, P2X X P m p ∧ ∃ t : X, PrX X P p c t ∧ TrX X P A b e t
/-- The first entry of a is below b. -/
def LbX (b a : X) : Prop := ∃ z : X, P1X X P a z ∧ z.1 ∈ b.1
/-- x is a set of ordinals, and the part below k is in V. -/
def BgX (k x : X) : Prop := (∀ z : X, z.1 ∈ x.1 → z.1.IsOrdinal) ∧ ∃ y : X, (∀ z : X, z.1 ∈ y.1 ↔ z.1 ∈ x.1 ∧ z.1 ∈ k.1) ∧ y.1 ∈ V
/-- What the truth of e says. -/
def ScX (k b e w : X) : Prop := ∃ e' : X, P1X X P e e' ∧ ∃ l : X, P2X X P e l ∧ ∃ e1 : X, P1X X P e' e1 ∧ ∃ e2 : X, P2X X P e' e2 ∧
  ∃ w1 : X, P1X X P w w1 ∧ ∃ w2 : X, P2X X P w w2 ∧ ∃ w11 : X, P1X X P w1 w11 ∧ ∃ w12 : X, P2X X P w1 w12 ∧
  ((NuX X 1 l ∧ LbX X P b w12 ∧ LbX X P b w2 ∧ ∃ x y : X, ZFSet.pair w12.1 x.1 ∈ G.1 ∧ ZFSet.pair w2.1 y.1 ∈ G.1 ∧ x.1 ∈ y.1) ∨
   (NuX X 2 l ∧ LbX X P b w12 ∧ LbX X P b w2 ∧ ∃ x y : X, ZFSet.pair w12.1 x.1 ∈ G.1 ∧ ZFSet.pair w2.1 y.1 ∈ G.1 ∧ y.1 ∈ x.1) ∨
   (NuX X 3 l ∧ LbX X P b w12 ∧ LbX X P b w2 ∧ ∃ x y : X, ZFSet.pair w12.1 x.1 ∈ G.1 ∧ ZFSet.pair w2.1 y.1 ∈ G.1 ∧ x.1 = y.1) ∨
   (NuX X 4 l ∧ LbX X P b w2 ∧ ∃ y : X, ZFSet.pair w2.1 y.1 ∈ G.1 ∧ BgX V X k y) ∨
   (NuX X 5 l ∧ (TrX X P A b e1 w → TrX X P A b e2 w)) ∨
   (NuX X 6 l ∧ ∀ a : X, a.1 ∈ d.1 → LbX X P b a → ∃ t : X, PrX X P w a t ∧ TrX X P A b e1 t) ∨
   (NuX X 7 l ∧ TrX X P A b e1 w1) ∨
   (NuX X 8 l ∧ ∃ t : X, PrX X P w11 w2 t ∧ TrX X P A b e1 t))

/-- P numbers the pairs below d. -/
def NpX : Prop := d.1.IsOrdinal ∧ LimX X d.1 ∧ NumX X d.1 P ∧ (∀ p : X, p.1 ∈ d.1 → LimX X p.1 → ∃ a : X, a.1 ∈ d.1 ∧ ∃ b : X, b.1 ∈ d.1 ∧ PrX X P a b p) ∧
  (∀ a b p p' : X, PrX X P a b p → PrX X P a b p' → p = p') ∧
  ∀ z : X, z.1 ∈ P.1 → ∃ a : X, a.1 ∈ d.1 ∧ ∃ b : X, b.1 ∈ d.1 ∧ ∃ p : X, p.1 ∈ d.1 ∧ LimX X p.1 ∧ ∃ q : X, q.1 = ZFSet.pair a.1 b.1 ∧ z.1 = ZFSet.pair q.1 p.1

/-- G sends the names below d to their sets, B is the set of these sets, and A is truth. -/
def SmX (B k : X) : Prop :=
  (∀ a : X, a.1 ∈ d.1 → ∃ x : X, ZFSet.pair a.1 x.1 ∈ G.1 ∧ ∀ x' : X, ZFSet.pair a.1 x'.1 ∈ G.1 → x' = x) ∧
  (∀ a : X, a.1 ∈ d.1 → ∀ x : X, ZFSet.pair a.1 x.1 ∈ G.1 → ∀ y : X, y.1 ∈ x.1 ↔ ∃ c : X, c.1 ∈ d.1 ∧ (∃ z : X, P1X X P a z ∧ LbX X P z c) ∧
    InX X P A a c ∧ ZFSet.pair c.1 y.1 ∈ G.1) ∧
  (∀ b : X, b.1 ∈ d.1 → ∀ e : X, e.1 ∈ d.1 → ∀ w : X, w.1 ∈ d.1 → (TrX X P A b e w ↔ LimX X e.1 ∧ ScX V X P A G d k b e w)) ∧
  (∀ a : X, a.1 ∈ d.1 → ∀ x : X, ZFSet.pair a.1 x.1 ∈ G.1 → ∃ y : X, ∀ z : X, z.1 ∈ y.1 ↔ z.1 ∈ x.1 ∧ z.1 ∈ k.1) ∧
  ∀ y : X, y.1 ∈ B.1 ↔ ∃ a : X, a.1 ∈ d.1 ∧ ZFSet.pair a.1 y.1 ∈ G.1
end Def

section Formulas
variable {n : ℕ} {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → X}

theorem ud_lim (h₀ : Vx n f₀) : Ud n fun V X v => LimX X (f₀ V X v).1 := by
  have b : Ud.{u} 1 fun V X v => LimX X (v 0).1 := by unfold LimX; udf
  exact b.sub (f := ![f₀]) (Fin.forall_fin_one.mpr h₀)

theorem ud_nu (k : ℕ) (h₀ : Vx n f₀) : Ud n fun V X v => NuX X k (f₀ V X v) := by
  have b : ∀ k, Ud.{u} 1 fun V X v => NuX X k (v 0) := by
    intro k
    induction k with
    | zero =>
      have : Ud.{u} 1 fun V X v => ∀ z : X, ¬ z.1 ∈ (v 0).1 := by udf
      refine this.congr fun V X t v => ?_
      rw [NuX, Nat.cast_zero, Ordinal.toZFSet_zero, ZFSet.eq_empty]
      exact ⟨fun h z => h z.1, fun h z hz => h ⟨z, t _ (v 0).2 z hz⟩ hz⟩
    | succ k ih =>
      have ih' : Ud.{u} 2 fun V X v => NuX X k (v 1) := ih.sub (f := ![fun _ _ v => v 1]) (Fin.forall_fin_one.mpr ⟨1, fun _ _ _ => rfl⟩)
      have : Ud.{u} 1 fun V X v => ∃ y : X, NuX X k y ∧ y.1 ∈ (v 0).1 ∧ ∀ z : X, z.1 ∈ (v 0).1 ↔ z.1 ∈ y.1 ∨ z.1 = y.1 := by
        refine Ud.ex (Ud.and ih' ?_); udf
      refine this.congr fun V X t v => ?_
      have e : ((k + 1 : ℕ) : Ordinal.{u}) = Order.succ (k : Ordinal.{u}) := by rw [Nat.cast_succ, Order.succ_eq_add_one]
      have m (z : ZFSet.{u}) : z ∈ ((k + 1 : ℕ) : Ordinal.{u}).toZFSet ↔ z ∈ (k : Ordinal.{u}).toZFSet ∨ z = (k : Ordinal.{u}).toZFSet := by
        rw [e, Ordinal.mem_toZFSet_iff, Ordinal.mem_toZFSet_iff]
        constructor
        · rintro ⟨a, ha, rfl⟩
          rcases (Order.lt_succ_iff.mp ha).lt_or_eq with l | rfl
          · exact .inl ⟨a, l, rfl⟩
          · exact .inr rfl
        · rintro (⟨a, ha, rfl⟩ | rfl)
          · exact ⟨a, ha.trans (Order.lt_succ _), rfl⟩
          · exact ⟨_, Order.lt_succ _, rfl⟩
      constructor
      · intro h
        have h : (v 0).1 = _ := h
        have h0 : (k : Ordinal.{u}).toZFSet ∈ (v 0).1 := by rw [h, m]; exact .inr rfl
        exact ⟨⟨_, t _ (v 0).2 _ h0⟩, rfl, h0, fun z => (iff_of_eq (congrArg (z.1 ∈ ·) h)).trans (m z.1)⟩
      · rintro ⟨y, h1, -, h2⟩
        have h1 : y.1 = _ := h1
        rw [h1] at h2
        refine ZFSet.ext fun z => (Iff.trans ?_ (m z).symm)
        constructor
        · intro hz; exact (h2 ⟨z, t _ (v 0).2 z hz⟩).mp hz
        · intro hz
          have : z ∈ X := by
            rcases hz with hz | rfl
            · exact t _ y.2 z (h1 ▸ hz)
            · exact h1 ▸ y.2
          exact (h2 ⟨z, this⟩).mpr hz
  exact (b k).sub (f := ![f₀]) (Fin.forall_fin_one.mpr h₀)

theorem ud_pr (h₀ : Vx n f₀) (h₁ : Vx n f₁) (h₂ : Vx n f₂) (h₃ : Vx n f₃) : Ud n fun V X v => PrX X (f₀ V X v) (f₁ V X v) (f₂ V X v) (f₃ V X v) := by
  have b : Ud.{u} 4 fun V X v => PrX X (v 0) (v 1) (v 2) (v 3) := by unfold PrX; udf
  exact b.sub (f := ![f₀, f₁, f₂, f₃]) (by intro i; fin_cases i <;> assumption)
theorem ud_p1 (h₀ : Vx n f₀) (h₁ : Vx n f₁) (h₂ : Vx n f₂) : Ud n fun V X v => P1X X (f₀ V X v) (f₁ V X v) (f₂ V X v) := by
  have b : Ud.{u} 3 fun V X v => P1X X (v 0) (v 1) (v 2) := by
    refine Ud.or (Ud.ex (ud_pr ?_ ?_ ?_ ?_)) (Ud.and (Ud.not (ud_lim ?_)) (ud_nu _ ?_)) <;> exact ⟨_, fun _ _ _ => rfl⟩
  exact b.sub (f := ![f₀, f₁, f₂]) (by intro i; fin_cases i <;> assumption)
theorem ud_p2 (h₀ : Vx n f₀) (h₁ : Vx n f₁) (h₂ : Vx n f₂) : Ud n fun V X v => P2X X (f₀ V X v) (f₁ V X v) (f₂ V X v) := by
  have b : Ud.{u} 3 fun V X v => P2X X (v 0) (v 1) (v 2) := by
    refine Ud.or (Ud.ex (ud_pr ?_ ?_ ?_ ?_)) (Ud.and (Ud.not (ud_lim ?_)) (ud_nu _ ?_)) <;> exact ⟨_, fun _ _ _ => rfl⟩
  exact b.sub (f := ![f₀, f₁, f₂]) (by intro i; fin_cases i <;> assumption)
end Formulas

/-- As `udf`, with the relations above. -/
macro "udx" : tactic => `(tactic| repeat' first
  | assumption
  | with_reducible exact Ud.false
  | with_reducible apply Ud.iff
  | with_reducible apply Ud.and
  | with_reducible apply Ud.or
  | with_reducible apply Ud.not
  | with_reducible apply Ud.imp
  | with_reducible apply Ud.all
  | with_reducible apply Ud.ex
  | with_reducible apply ud_pr
  | with_reducible apply ud_p1
  | with_reducible apply ud_p2
  | with_reducible apply ud_lim
  | with_reducible apply ud_nu
  | with_reducible apply Ud.pair
  | with_reducible apply Ud.eq
  | with_reducible apply Ud.eqx
  | with_reducible apply Ud.at
  | with_reducible apply Ud.big
  | with_reducible apply Ud.mem
  | with_reducible apply Ud.ord
  | exact ⟨_, fun _ _ _ => rfl⟩)

section Formulas2
variable {n : ℕ} {f₀ f₁ f₂ f₃ f₄ f₅ f₆ f₇ : ∀ (_ X : Set ZFSet.{u}), (Fin n → X) → X}

theorem ud_tr (h₀ : Vx n f₀) (h₁ : Vx n f₁) (h₂ : Vx n f₂) (h₃ : Vx n f₃) (h₄ : Vx n f₄) :
    Ud n fun V X v => TrX X (f₀ V X v) (f₁ V X v) (f₂ V X v) (f₃ V X v) (f₄ V X v) := by
  have b : Ud.{u} 5 fun V X v => TrX X (v 0) (v 1) (v 2) (v 3) (v 4) := by unfold TrX; udx
  exact b.sub (f := ![f₀, f₁, f₂, f₃, f₄]) (by intro i; fin_cases i <;> assumption)
theorem ud_lb (h₀ : Vx n f₀) (h₁ : Vx n f₁) (h₂ : Vx n f₂) : Ud n fun V X v => LbX X (f₀ V X v) (f₁ V X v) (f₂ V X v) := by
  have b : Ud.{u} 3 fun V X v => LbX X (v 0) (v 1) (v 2) := by unfold LbX; udx
  exact b.sub (f := ![f₀, f₁, f₂]) (by intro i; fin_cases i <;> assumption)
theorem ud_in (h₀ : Vx n f₀) (h₁ : Vx n f₁) (h₂ : Vx n f₂) (h₃ : Vx n f₃) : Ud n fun V X v => InX X (f₀ V X v) (f₁ V X v) (f₂ V X v) (f₃ V X v) := by
  have b : Ud.{u} 4 fun V X v => InX X (v 0) (v 1) (v 2) (v 3) := by
    unfold InX; udx; apply ud_tr <;> exact ⟨_, fun _ _ _ => rfl⟩
  exact b.sub (f := ![f₀, f₁, f₂, f₃]) (by intro i; fin_cases i <;> assumption)
theorem ud_bg (h₀ : Vx n f₀) (h₁ : Vx n f₁) : Ud n fun V X v => BgX V X (f₀ V X v) (f₁ V X v) := by
  have b : Ud.{u} 2 fun V X v => BgX V X (v 0) (v 1) := by unfold BgX; udx
  exact b.sub (f := ![f₀, f₁]) (by intro i; fin_cases i <;> assumption)
theorem ud_sc (h₀ : Vx n f₀) (h₁ : Vx n f₁) (h₂ : Vx n f₂) (h₃ : Vx n f₃) (h₄ : Vx n f₄) (h₅ : Vx n f₅) (h₆ : Vx n f₆) (h₇ : Vx n f₇) :
    Ud n fun V X v => ScX V X (f₀ V X v) (f₁ V X v) (f₂ V X v) (f₃ V X v) (f₄ V X v) (f₅ V X v) (f₆ V X v) (f₇ V X v) := by
  have b : Ud.{u} 8 fun V X v => ScX V X (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) (v 6) (v 7) := by
    unfold ScX; udx
    all_goals first
      | (with_reducible apply ud_lb) <;> exact ⟨_, fun _ _ _ => rfl⟩
      | (with_reducible apply ud_bg) <;> exact ⟨_, fun _ _ _ => rfl⟩
      | (with_reducible apply ud_tr) <;> exact ⟨_, fun _ _ _ => rfl⟩
  exact b.sub (f := ![f₀, f₁, f₂, f₃, f₄, f₅, f₆, f₇]) (by intro i; fin_cases i <;> assumption)

theorem ud_np : Ud.{u} 2 fun _ X v => NpX X (v 0) (v 1) := by unfold NpX NumX Gz Mz; udx
theorem ud_sm : Ud.{u} 6 fun V X v => SmX V X (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by
  unfold SmX; udx
  all_goals first
    | (with_reducible apply ud_lb) <;> exact ⟨_, fun _ _ _ => rfl⟩
    | (with_reducible apply ud_in) <;> exact ⟨_, fun _ _ _ => rfl⟩
    | (with_reducible apply ud_tr) <;> exact ⟨_, fun _ _ _ => rfl⟩
    | (with_reducible apply ud_sc) <;> exact ⟨_, fun _ _ _ => rfl⟩
end Formulas2

end Dir
end LogicUnity.CrossRepo.MainCoitPart
