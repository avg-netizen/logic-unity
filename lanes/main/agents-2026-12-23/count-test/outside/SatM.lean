import AgreeM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Truth in a coded model is arithmetical in its code.** A is a family of sets, NA a code of it in A'. What a uniformly definable relation says in A about the sets with the numbers i, j is
an arithmetical relation of i, j in A' (`Cod.sat`, `Cod.qs`), and so is the answer to a question `Ask` (`Cod.ask`). -/
namespace QiOutside

open Pat
open LogicUnity.CrossRepo.BoundedForm (Tm)
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds.RealSubmodel (Family model)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The set symbol is read as column i. -/
def Fm.col : {n : ℕ} → Fm n → Tm n → Fm n
  | _, .eq a b, _ => .eq a b
  | _, .mem a, i => .mem (tpair i a)
  | _, .neg p, i => .neg (p.col i)
  | _, .conj p q, i => .conj (p.col i) (q.col i)
  | _, .all p, i => .all (p.col (twk i))
theorem Fm.col_holds {M : Str} {n : ℕ} (Q : Num M → Prop) (p : Fm n) : ∀ (i : Tm n) (v : Fin n → Num M), (p.col i).holds Q v ↔ p.holds (fun x => Q (pair (tval v i) x)) v := by
  induction p with
  | eq a c => intro i v; exact Iff.rfl
  | mem a => intro i v; simp only [Fm.col, Fm.holds, tval_pair]
  | neg p ih => intro i v; exact not_congr (ih i v)
  | conj p q ih jh => intro i v; exact and_congr (ih i v) (jh i v)
  | all p ih => intro i v; exact forall_congr' fun x => (ih _ _).trans (by rw [tval_wk])

theorem Th0.ext {M : Str} [T : Th0 M] (X Y : Real M) (h : ∀ x, member x X ↔ member x Y) : X = Y :=
  (T.out _ .extensionality : ∀ X Y : Real M, (∀ z, member z X ↔ member z Y) → X = Y) X Y h

/-- The sets of A are the columns of NA, and NA is a set of A'. -/
structure Cod {M : Str} (A A' : Family M) where
  NA : Real (model A')
  C : Num M → Real (model A)
  hC : ∀ i x, member x (C i).1 ↔ member (pair i x) NA.1
  sur : ∀ X : Real (model A), ∃ i, ∀ x, member x (C i).1 ↔ member x X.1

namespace Cod
variable {M : Str} {A A' : Family M} [TA : Tru (model A)] [HA : Th0 (model A)] [TA' : Tru (model A')] [HA' : Th0 (model A')] (K : Cod A A')
include K

/-- R in A, at the set with the number l. -/
def Rd (R : ∀ P : Pt, Num P.M → Prop) (l q : Num (model A')) : Prop := R ⟨model A, TA, HA, K.C l⟩ q
theorem sat {R : ∀ P : Pt, Num P.M → Prop} (r : Un₁ R) : Dn₂ (M := model A') (K.Rd R) := by
  obtain ⟨p, hp⟩ := r
  refine ⟨K.NA, (p.sub ![.var 0]).col (.var 1), fun d => ?_⟩
  refine (Fm.col_holds _ _ _ _).trans ((p.holds_sub _ _ _).trans ((holds_sub A' (fun x => member (pair (M := M) d.1.2 x) K.NA.1) p _).trans ?_))
  refine Iff.trans (Iff.of_eq ?_) ((holds_sub A (fun x => member x (K.C d.1.2).1) p (Ux.nil.more.v ⟨⟨model A, TA, HA, K.C d.1.2⟩, d.2⟩)).symm.trans (hp ⟨⟨model A, TA, HA, K.C d.1.2⟩, d.2⟩))
  congr 1
  · funext x; exact propext (K.hC d.1.2 x).symm
  · funext i; fin_cases i; rfl

def Rd₂ (R : ∀ P : Pt, Num P.M → Num P.M → Prop) (l x y : Num (model A')) : Prop := R ⟨model A, TA, HA, K.C l⟩ x y
theorem sat₂ {R : ∀ P : Pt, Num P.M → Num P.M → Prop} (r : Un₂ R) : Dn₃ (M := model A') (K.Rd₂ R) := by
  obtain ⟨p, hp⟩ := r
  refine ⟨K.NA, (p.sub ![.var 0, .var 1]).col (.var 2), fun d => ?_⟩
  refine (Fm.col_holds _ _ _ _).trans ((p.holds_sub _ _ _).trans ((holds_sub A' (fun x => member (pair (M := M) d.1.1.2 x) K.NA.1) p _).trans ?_))
  refine Iff.trans (Iff.of_eq ?_) ((holds_sub A (fun x => member x (K.C d.1.1.2).1) p (Ux.nil.more.more.v ⟨⟨⟨model A, TA, HA, K.C d.1.1.2⟩, d.1.2⟩, d.2⟩)).symm.trans (hp ⟨⟨⟨model A, TA, HA, K.C d.1.1.2⟩, d.1.2⟩, d.2⟩))
  congr 1
  · funext x; exact propext (K.hC d.1.1.2 x).symm
  · funext i; fin_cases i <;> rfl

/-- "Set l is the pair of the sets i and j." -/
def J (l i j : Num (model A')) : Prop := pj false (member · (K.C l)) = (member · (K.C i)) ∧ pj true (member · (K.C l)) = (member · (K.C j))
theorem jex (i j : Num (model A')) : ∃ l, K.J l i j := by
  obtain ⟨Z, h1, h2⟩ := jn_ex (K.C i) (K.C j)
  obtain ⟨l, hl⟩ := K.sur Z
  have e : (fun x : Num (model A) => member x (K.C l)) = (member · Z) := funext fun x => propext (hl x)
  exact ⟨l, by unfold J; rw [e]; exact ⟨h1, h2⟩⟩

theorem dt_pair : Dt₂ (M := model A') pair := by
  obtain ⟨X⟩ := (model A').nonempty Z2BM4.DiagramFormula.S
  exact ut_pair.dn ⟨model A', TA', HA', X⟩
theorem mem_iff (i x : Num M) : member (M := model A) x (K.C i) ↔ member (M := model A') (pair (M := model A') i x) K.NA := K.hC i x

/-- Column b of set l is set i. -/
def J1 (b : Bool) (l i : Num (model A')) : Prop := pj b (member · (K.C l)) = (member · (K.C i))
theorem dn_J1 (b : Bool) : Dn₂ (M := model A') (K.J1 b) := by
  have p := K.dt_pair
  have g : Dt₁ (M := model A') fun x => pair (tg (model A') b) x := by
    have c : Dt (Cx.nil (model A')).more fun _ => tg (model A') b := .const _ _
    exact Dt.fn₂ (C := (Cx.nil (model A')).more) p c (.last _)
  refine Dn.congr (show Dn₂ (M := model A') fun l i => ∀ x, member (pair (M := model A') l ((fun x => pair (tg (model A') b) x) x)) K.NA ↔ member (pair (M := model A') i x) K.NA from ?_) fun d => ?_
  · generalize (fun x : Num (model A') => pair (tg (model A') b) x) = g' at g ⊢
    dn
  · refine ⟨fun h => funext fun x => propext ((K.mem_iff _ _).trans ((h x).trans (K.mem_iff _ _).symm)), fun h x => ?_⟩
    exact (K.mem_iff _ _).symm.trans ((Iff.of_eq (congrFun h x)).trans (K.mem_iff _ _))
theorem dn_J : Dn₃ (M := model A') K.J := by
  have a := K.dn_J1 false; have b := K.dn_J1 true
  exact Dn.congr (show Dn₃ (M := model A') fun l i j => K.J1 false l i ∧ K.J1 true l j by dn) fun d => Iff.rfl

/-- **A uniformly definable relation of two coded structures.** -/
def At (G : Qs) (i j q : Num (model A')) : Prop :=
  G ⟨model A, TA, HA, K.C j⟩ (dS (member · (K.C i))) (dS (member · (K.C j))) (dF 7 (member · (K.C j))) (dF 8 (member · (K.C j))) (dP 10 (member · (K.C j))) q
theorem qs {G : Qs} (hG : G.U) (hc : ∀ (P : Pt) (Z' : Real P.M), G P = G ⟨P.M, P.T, P.H, Z'⟩) : Dn₃ (M := model A') (K.At G) := by
  have z0 := un_pj un_Z false; have z1 := un_pj un_Z true
  obtain ⟨R0, e0⟩ : ∃ R0 : ∀ P : Pt, Num P.M → Prop, R0 = fun P q => G P (dS (pj false (member · P.Z))) (dS (pj true (member · P.Z))) (dF 7 (pj true (member · P.Z))) (dF 8 (pj true (member · P.Z)))
    (dP 10 (pj true (member · P.Z))) q := ⟨_, rfl⟩
  have s : Dn₂ (M := model A') (K.Rd R0) := e0 ▸ K.sat (hG (u3_dS z0) (u3_dS z1) (u3_dF z1 7) (u3_dF z1 8) (u3_dP z1 10))
  have j := K.dn_J
  refine Dn.congr (show Dn₃ (M := model A') fun i j q => ∃ l, K.J l i j ∧ K.Rd R0 l q by dn) fun d => ?_
  subst e0
  have k : ∀ l, K.J l d.1.1.2 d.1.2 → (G ⟨model A, TA, HA, K.C l⟩ (dS (pj false (member · (K.C l)))) (dS (pj true (member · (K.C l)))) (dF 7 (pj true (member · (K.C l)))) (dF 8 (pj true (member · (K.C l))))
      (dP 10 (pj true (member · (K.C l)))) d.2 ↔ K.At G d.1.1.2 d.1.2 d.2) := fun l ⟨e1, e2⟩ => by
    unfold At; rw [e1, e2, hc _ (K.C d.1.2)]
  constructor
  · rintro ⟨l, h, h'⟩; exact (k l h).1 h'
  · intro h
    obtain ⟨l, hl⟩ := K.jex d.1.1.2 d.1.2
    exact ⟨l, hl, (k l hl).2 h⟩

/-- **The answers to a question**, for N, B with the numbers i, j. -/
def An (G : Qs) (i j q : Num (model A')) : Prop := Ask (model A) G (dS (member · (K.C j))) (dS (member · (K.C i))) q
theorem ask {G : Qs} (hG : G.U) (hc : ∀ (P : Pt) (Z' : Real P.M), G P = G ⟨P.M, P.T, P.H, Z'⟩) : Dn₃ (M := model A') (K.An G) := by
  have s := K.sat (un_mx hG)
  have j := K.dn_J; have a := K.dn_J1 false
  refine Dn.congr (show Dn₃ (M := model A') fun i j q => ∃ l, K.J l i j ∧ ∃ w, K.J1 false w l ∧ ∀ z, K.J1 false z w → K.Rd (Mx G) z q by dn) fun d => ?_
  have k : ∀ l, K.J l d.1.1.2 d.1.2 → ((∃ w, K.J1 false w l ∧ ∀ z, K.J1 false z w → Mx G ⟨model A, TA, HA, K.C z⟩ d.2) ↔ K.An G d.1.1.2 d.1.2 d.2) := fun l ⟨e1, e2⟩ => by
    unfold An
    rw [← e1, ← e2, ← kl_sg hc]
    constructor
    · rintro ⟨w, w1, w2⟩
      refine ⟨K.C w, c0_pj.2 w1, fun Z hZ => ?_⟩
      obtain ⟨z, hz⟩ := K.sur Z
      have e : K.C z = Z := Th0.ext _ _ hz
      rw [← e] at hZ ⊢
      exact w2 z (c0_pj.1 hZ)
    · rintro ⟨W, w1, w2⟩
      obtain ⟨w, hw⟩ := K.sur W
      have e : K.C w = W := Th0.ext _ _ hw
      rw [← e] at w1 w2
      exact ⟨w, c0_pj.1 w1, fun z hz => w2 _ (c0_pj.2 hz)⟩
  constructor
  · rintro ⟨l, h, h'⟩; exact (k l h).1 h'
  · intro h
    obtain ⟨l, hl⟩ := K.jex d.1.1.2 d.1.2
    exact ⟨l, hl, (k l hl).2 h⟩

#print axioms sat
#print axioms qs
#print axioms ask
end Cod
end QiOutside
