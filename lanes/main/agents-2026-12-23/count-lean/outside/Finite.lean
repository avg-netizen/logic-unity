import Truth

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**Finite objects in a model of ACA₀.** M is a model of `theory 0` (`Th0 M`) in which all true arithmetic holds (`Tru M`); it may have non-standard
numbers. The finite combinatorics on numbers comes from `Truth.lean`. Here is what needs comprehension:

* `Dn C G`: G is arithmetical in finitely many sets and numbers of M; the tactic `dn` proves it; `Dn₁`, `Dn₂`, `Dn₃` for relations, `Dt₁`, `Dt₂` for
  functions;
* `Dn₁.set`, `Dn₁.ind`, `Dn₁.least`: comprehension, induction, least number;
* `seq_ex`, `choose_ex`, `rec_ex`: finite sequences, finitely many choices, recursion on the numbers of M. -/
namespace QiOutside

open LogicUnity.CrossRepo.BoundedForm (Tm)
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)
open BMSBounds (theory)

variable {M : Str} {n : ℕ}

/-- M is a model of ACA₀. -/
class Th0 (M : Str) : Prop where
  out : Theory.Models M (theory 0)

theorem Th0.of {m : ℕ} (h : Theory.Models M (theory m)) : Th0 M := ⟨fun a ha => h a (BMSBounds.Hierarchy.theory_le (Nat.zero_le m) ha)⟩

/-! ### 1. Arithmetical with parameters -/

/-- The set symbol is read as ∅. -/
def Fm.clean : {n : ℕ} → Fm n → Fm n
  | _, .eq a b => .eq a b
  | _, .mem _ => .neg (.eq .zero .zero)
  | _, .neg p => .neg p.clean
  | _, .conj p q => .conj p.clean q.clean
  | _, .all p => .all p.clean

theorem Fm.clean_holds (P : Num M → Prop) (p : Fm n) : ∀ v : Fin n → Num M, p.clean.holds P v ↔ p.holds (noSet M) v := by
  induction p with
  | eq a b => intro v; exact Iff.rfl
  | mem a => intro v; simp [Fm.clean, Fm.holds, noSet]
  | neg p ih => intro v; exact not_congr (ih v)
  | conj p q ih jh => intro v; exact and_congr (ih v) (jh v)
  | all p ih => intro v; exact forall_congr' fun x => ih _

def tb (b : Bool) : Tm n := if b then .succ .zero else .zero
def tg (M : Str) (b : Bool) : Num M := if b then succ (zero M) else zero M
theorem tval_tb (b : Bool) (v : Fin n → Num M) : tval v (tb b) = tg M b := by cases b <;> rfl

/-- The set symbol is read as column 0 or column 1. -/
def Fm.tag (b : Bool) : {n : ℕ} → Fm n → Fm n
  | _, .eq a c => .eq a c
  | _, .mem a => .mem (tpair (tb b) a)
  | _, .neg p => .neg (p.tag b)
  | _, .conj p q => .conj (p.tag b) (q.tag b)
  | _, .all p => .all (p.tag b)

theorem Fm.tag_holds (b : Bool) (P : Num M → Prop) (p : Fm n) :
    ∀ v : Fin n → Num M, (p.tag b).holds P v ↔ p.holds (fun x => P (pair (tg M b) x)) v := by
  induction p with
  | eq a c => intro v; exact Iff.rfl
  | mem a => intro v; simp only [Fm.tag, Fm.holds, tval_pair, tval_tb]
  | neg p ih => intro v; exact not_congr (ih v)
  | conj p q ih jh => intro v; exact and_congr (ih v) (jh v)
  | all p ih => intro v; exact forall_congr' fun x => ih _

/-- Two sets of M as one. -/
theorem join_ex [T : Th0 M] (X Y : Real M) : ∃ Z : Real M, (∀ x, member (pair (tg M false) x) Z ↔ member x X) ∧
    ∀ x, member (pair (tg M true) x) Z ↔ member x Y := by
  obtain ⟨Z, e⟩ := BMSBounds.Ramified.present_mix T.out ⟨X, rfl⟩ ⟨Y, rfl⟩
  have h1 := BMSBounds.Ramified.fst_mix T.out (BMSBounds.ColumnDescent.bits X) (BMSBounds.ColumnDescent.bits Y)
  have h2 := BMSBounds.Ramified.snd_mix T.out (BMSBounds.ColumnDescent.bits X) (BMSBounds.ColumnDescent.bits Y)
  rw [← e] at h1 h2
  exact ⟨Z, fun x => Iff.of_eq (congrFun h1 x), fun x => Iff.of_eq (congrFun h2 x)⟩

variable {C : Cx M}

/-- **G is arithmetical, with sets and numbers of M as parameters.** (Finitely many parameters can be put into one set.) -/
def Dn (C : Cx M) (G : C.D → Prop) : Prop := ∃ (X : Real M) (p : Fm C.n), ∀ d, p.holds (member · X) (C.vD d) ↔ G d

/-- The same for functions: the graph. -/
def Dt (C : Cx M) (f : C.D → Num M) : Prop := Dn C.more fun d => d.2 = f d.1

theorem Q.dn {G : C.E → Prop} {G' : C.D → Prop} (a : Q C G G') : Dn C G' := by
  obtain ⟨X⟩ := M.nonempty Z2BM4.DiagramFormula.S
  obtain ⟨p, -, h⟩ := a
  exact ⟨X, p.clean, fun d => (p.clean_holds _ _).trans (h d)⟩

namespace Dn
variable {G H : C.D → Prop}

theorem congr (a : Dn C G) (h : ∀ d, G d ↔ H d) : Dn C H := by
  obtain ⟨X, p, g⟩ := a; exact ⟨X, p, fun d => (g d).trans (h d)⟩
theorem not (a : Dn C G) : Dn C fun d => ¬ G d := by
  obtain ⟨X, p, g⟩ := a; exact ⟨X, .neg p, fun d => not_congr (g d)⟩
theorem and [Th0 M] (a : Dn C G) (b : Dn C H) : Dn C fun d => G d ∧ H d := by
  obtain ⟨X, p, g⟩ := a; obtain ⟨Y, q, h⟩ := b
  obtain ⟨Z, h1, h2⟩ := join_ex X Y
  refine ⟨Z, .conj (p.tag false) (q.tag true), fun d => and_congr ?_ ?_⟩
  · refine (p.tag_holds _ _ _).trans ((Iff.of_eq ?_).trans (g d))
    congr 1; exact funext fun x => propext (h1 x)
  · refine (q.tag_holds _ _ _).trans ((Iff.of_eq ?_).trans (h d))
    congr 1; exact funext fun x => propext (h2 x)
theorem or [Th0 M] (a : Dn C G) (b : Dn C H) : Dn C fun d => G d ∨ H d := (a.not.and b.not).not.congr fun _ => by tauto
theorem imp [Th0 M] (a : Dn C G) (b : Dn C H) : Dn C fun d => G d → H d := (a.and b.not).not.congr fun _ => by tauto
theorem iff [Th0 M] (a : Dn C G) (b : Dn C H) : Dn C fun d => G d ↔ H d := ((a.imp b).and (b.imp a)).congr fun _ => by tauto
theorem const (C : Cx M) (p : Prop) : Dn C fun _ => p := (Q.const C p).dn

theorem all {G : C.D → Num M → Prop} (a : Dn C.more fun d => G d.1 d.2) : Dn C fun d => ∀ x, G d x := by
  obtain ⟨X, p, g⟩ := a; exact ⟨X, .all p, fun d => forall_congr' fun x => g (d, x)⟩
theorem ex {G : C.D → Num M → Prop} (a : Dn C.more fun d => G d.1 d.2) : Dn C fun d => ∃ x, G d x :=
  (all (G := fun d x => ¬ G d x) a.not).not.congr fun _ => by push Not; rfl

/-- Other variables. -/
theorem ren {K : Cx M} {G : K.D → Prop} (a : Dn K G) (s : C.D → K.D) (σ : Fin K.n → Fin C.n) (h : ∀ d i, K.vD (s d) i = C.vD d (σ i)) :
    Dn C fun d => G (s d) := by
  obtain ⟨X, p, g⟩ := a
  refine ⟨X, p.sub fun i => .var (σ i), fun d => (p.holds_sub _ _ _).trans ?_⟩
  show _ ↔ G (s d)
  rw [← g (s d)]
  exact Iff.of_eq (congrArg _ (funext fun i => (h d i).symm))

theorem wk (a : Dn C G) : Dn C.more fun d => G d.1 := a.ren (C := C.more) (fun d => d.1) Fin.succ fun _ _ => rfl
theorem wk₂ {G : C.D → Num M → Prop} (a : Dn C.more fun d => G d.1 d.2) : Dn C.more.more fun d => G d.1.1 d.2 :=
  a.ren (C := C.more.more) (fun d => (d.1.1, d.2)) (Fin.cons 0 fun i => i.succ.succ) fun d i => by
    refine Fin.cases rfl (fun i => rfl) i

/-- A relation in the last variable, at a value. -/
theorem app [Th0 M] {G : C.D → Num M → Prop} {f : C.D → Num M} (a : Dn C.more fun d => G d.1 d.2) (b : Dt C f) : Dn C fun d => G d (f d) :=
  (ex (G := fun d x => x = f d ∧ G d x) (Dn.and b a)).congr fun _ => by simp

theorem mem [Th0 M] {f : C.D → Num M} (X : Real M) (b : Dt C f) : Dn C fun d => member (f d) X :=
  app (G := fun _ x => member x X) ⟨X, .mem (.var 0), fun _ => Iff.rfl⟩ b

end Dn

namespace Dt
variable {f g : C.D → Num M}

theorem last (C : Cx M) : Dt C.more fun d => d.2 := (Qt.last C).dn
theorem wk (a : Dt C f) : Dt C.more fun d => f d.1 := Dn.wk₂ (G := fun d x => x = f d) a
theorem const [T : Th0 M] (C : Cx M) (a : Num M) : Dt C fun _ => a := by
  obtain ⟨X, h⟩ := BMSBounds.RelativeChains.singles T.out a
  exact ⟨X, .mem (.var 0), fun d => h d.2⟩
theorem drop {f' : C.more.D → Num M} (no : ∀ d, f' d = f' (d.1, zero M)) (a : Dt C fun d => f' (d, zero M)) : Dt C.more f' := by
  have e : (fun d : C.more.D => f' (d.1, zero M)) = f' := funext fun d => (no d).symm
  exact e ▸ a.wk
end Dt

section
variable [Th0 M] {f g h : C.D → Num M}

theorem Dn.eq (a : Dt C f) (b : Dt C g) : Dn C fun d => f d = g d := Dn.app (G := fun d x => x = g d) b a

def Dn₁ (R : Num M → Prop) : Prop := Dn (Cx.nil M).more fun d => R d.2
def Dn₂ (R : Num M → Num M → Prop) : Prop := Dn (Cx.nil M).more.more fun d => R d.1.2 d.2
def Dn₃ (R : Num M → Num M → Num M → Prop) : Prop := Dn (Cx.nil M).more.more.more fun d => R d.1.1.2 d.1.2 d.2
def Dt₁ (F : Num M → Num M) : Prop := Dn₂ fun a y => y = F a
def Dt₂ (F : Num M → Num M → Num M) : Prop := Dn₃ fun a b y => y = F a b

theorem Dn.rel₁ {R : Num M → Prop} (r : Dn₁ R) (a : Dt C f) : Dn C fun d => R (f d) :=
  Dn.app (G := fun _ x => R x) (Dn.ren (C := C.more) r (fun d => ((), d.2)) ![0] fun d i => by fin_cases i; rfl) a
theorem Dn.rel₂ {R : Num M → Num M → Prop} (r : Dn₂ R) (a : Dt C f) (b : Dt C g) : Dn C fun d => R (f d) (g d) :=
  Dn.app (G := fun d x => R x (g d)) (Dn.app (C := C.more) (G := fun d x => R d.2 x)
    (Dn.ren (C := C.more.more) r (fun d => (((), d.1.2), d.2)) ![0, 1] fun d i => by fin_cases i <;> rfl) b.wk) a
theorem Dn.rel₃ {R : Num M → Num M → Num M → Prop} (r : Dn₃ R) (a : Dt C f) (b : Dt C g) (c : Dt C h) : Dn C fun d => R (f d) (g d) (h d) :=
  Dn.app (G := fun d x => R x (g d) (h d)) (Dn.app (C := C.more) (G := fun d x => R d.2 x (h d.1)) (Dn.app (C := C.more.more)
    (G := fun d x => R d.1.2 d.2 x) (Dn.ren (C := C.more.more.more) r (fun d => ((((), d.1.1.2), d.1.2), d.2)) ![0, 1, 2]
      fun d i => by fin_cases i <;> rfl) c.wk.wk) b.wk) a
theorem Dt.fn₁ {F : Num M → Num M} (r : Dt₁ F) (a : Dt C f) : Dt C fun d => F (f d) :=
  Dn.rel₂ (C := C.more) (R := fun a y => y = F a) r a.wk (Dt.last C)
theorem Dt.fn₂ {F : Num M → Num M → Num M} (r : Dt₂ F) (a : Dt C f) (b : Dt C g) : Dt C fun d => F (f d) (g d) :=
  Dn.rel₃ (C := C.more) (R := fun a b y => y = F a b) r a.wk b.wk (Dt.last C)

omit [Th0 M] in
theorem dn_below : Dn₂ (M := M) below := (Q.lt (Qt.last (Cx.nil M)).wk (Qt.last _)).dn
omit [Th0 M] in
theorem dt_succ : Dt₁ (M := M) succ := (Qt.last (Cx.nil M)).succ.dn

variable [Tru M]
omit [Th0 M] in
theorem dn_sr₁ (R : ℕ → Prop) [r : Ari₁ R] : Dn₁ (sr₁ M R) := (Q.rel₁ r (Qt.last (Cx.nil M))).dn
omit [Th0 M] in
theorem dn_sr₂ (R : ℕ → ℕ → Prop) [r : Ari₂ R] : Dn₂ (sr₂ M R) := (Q.rel₂ r (Qt.last (Cx.nil M)).wk (Qt.last _)).dn
omit [Th0 M] in
theorem dn_sr₃ (R : ℕ → ℕ → ℕ → Prop) [r : Ari₃ R] : Dn₃ (sr₃ M R) := (Q.rel₃ r (Qt.last (Cx.nil M)).wk.wk (Qt.last _).wk (Qt.last _)).dn
omit [Th0 M] in
theorem dt_sf₁ (F : ℕ → ℕ) [r : Arf₁ F] : Dt₁ (sf₁ M F) := (Qt.fn₁ r (Qt.last (Cx.nil M))).dn
omit [Th0 M] in
theorem dt_sf₂ (F : ℕ → ℕ → ℕ) [r : Arf₂ F] : Dt₂ (sf₂ M F) := (Qt.fn₂ r (Qt.last (Cx.nil M)).wk (Qt.last _)).dn
end

macro "dn_atom" : tactic => `(tactic| first
  | assumption
  | exact dn_below
  | exact dt_succ
  | exact dn_sr₁ _
  | exact dn_sr₂ _
  | exact dn_sr₃ _
  | exact dt_sf₁ _
  | exact dt_sf₂ _
  | exact Dt.last _
  | exact Dt.const _ _
  | apply Dn.and
  | apply Dn.or
  | apply Dn.iff
  | apply Dn.not
  | apply Dn.all
  | apply Dn.ex
  | apply Dn.imp
  | apply Dn.eq
  | apply Dn.mem
  | (apply Dt.drop; focus exact fun _ => rfl)
  | apply Dt.fn₂
  | apply Dt.fn₁
  | apply Dn.rel₃
  | apply Dn.rel₂
  | apply Dn.rel₁)

/-- `dn` shows that a relation or function is arithmetical in sets of M; relations and functions for which this is a hypothesis may occur in it. -/
macro "dn" : tactic => `(tactic| ((try unfold Dt₁); (try unfold Dt₂); (try unfold Dn₁); (try unfold Dn₂); (try unfold Dn₃); repeat' with_reducible dn_atom))

/-! ### 2. Comprehension, induction, least number -/

section
variable [T : Th0 M]

/-- **Comprehension.** -/
theorem Dn₁.set {R : Num M → Prop} (h : Dn₁ R) : ∃ X : Real M, ∀ x, member x X ↔ R x := by
  obtain ⟨X, p, g⟩ := h
  obtain ⟨Y, hY⟩ := Df.setN (Φ := fun M P v => p.holds (M := M) P ![v 0]) ⟨p.sub ![.var 0], fun M P v => (p.holds_sub _ _ _).trans (Iff.of_eq (by
    congr 1; funext i; fin_cases i; rfl))⟩ T.out X (zero M) (zero M) (zero M)
  refine ⟨Y, fun x => (hY x).trans ((Iff.of_eq ?_).trans (g ((), x)))⟩
  congr 1

/-- **Induction.** -/
theorem Dn₁.ind {R : Num M → Prop} (h : Dn₁ R) (h0 : R (zero M)) (hs : ∀ x, R x → R (succ x)) (x : Num M) : R x := by
  obtain ⟨X, hX⟩ := h.set
  have ind : ∀ X : Real M, (member (zero M) X ∧ ∀ j, member j X → member (succ j) X) → ∀ j, member j X := T.out _ .induction
  exact (hX x).1 (ind X ⟨(hX _).2 h0, fun j hj => (hX _).2 (hs j ((hX j).1 hj))⟩ x)

/-- **The least number.** -/
theorem Dn₁.least {R : Num M → Prop} (h : Dn₁ R) (e : ∃ x, R x) : ∃ x, R x ∧ ∀ y, below y x → ¬ R y := by
  obtain ⟨X, hX⟩ := h.set
  obtain ⟨C, ⟨d⟩, u, -⟩ := BMSBounds.ColumnDescent.Context.parameters X X (zero M) (zero M) (zero M) (zero M)
  obtain ⟨x, h1, h2⟩ := BMSBounds.ColumnDescent.Context.least T.out d (fun x => member x X) (BMSBounds.ColumnDescent.Context.V.read (C := C.more) u.wk (BMSBounds.ColumnDescent.Context.Tm.last C)) (by
    obtain ⟨x, hx⟩ := e; exact ⟨x, (hX x).2 hx⟩)
  exact ⟨x, (hX x).1 h1, fun y hy hr => h2 y hy ((hX y).2 hr)⟩

theorem not_below_zero (x : Num M) : ¬ below x (zero M) := BMSBounds.FiniteLabels.below_zero T.out x
theorem below_succ {x y : Num M} : below x (succ y) ↔ below x y ∨ x = y := BMSBounds.FiniteLabels.below_succ T.out x y
theorem succ_inj {x y : Num M} (h : succ x = succ y) : x = y := by
  have inj : ∀ x y : Num M, succ x = succ y → x = y := T.out _ .injective
  exact inj _ _ h

/-! ### 3. Finite sequences -/

variable [Tru M]

/-- **Finitely many choices.** -/
theorem choose_ex {R : Num M → Num M → Prop} (h : Dn₂ R) (n : Num M) (e : ∀ i, below i n → ∃ x, R i x) :
    ∃ c, Ln c = n ∧ ∀ i, below i n → R i (Gt c i) := by
  have key : ∀ m, (∀ i, below i m → ∃ x, R i x) → ∃ c, Ln c = m ∧ ∀ i, below i m → R i (Gt c i) := by
    refine Dn₁.ind (by dn) ?_ fun m ih e => ?_
    · intro _
      obtain ⟨c, hc⟩ := Ln_nil (M := M)
      exact ⟨c, hc, fun i hi => (not_below_zero i hi).elim⟩
    · obtain ⟨c, rfl, h2⟩ := ih fun i hi => e i (below_succ.2 (.inl hi))
      obtain ⟨x, hx⟩ := e (Ln c) (below_succ.2 (.inr rfl))
      refine ⟨Sn c x, Ln_Sn c x, fun i hi => ?_⟩
      rcases below_succ.1 hi with hi | rfl
      · rw [Gt_Sn _ _ _ hi]; exact h2 _ hi
      · rw [Gt_Sn_last]; exact hx
  exact key n e

/-- **A function on the numbers below n as one number.** -/
theorem seq_ex {F : Num M → Num M} (h : Dt₁ F) (n : Num M) : ∃ c, Ln c = n ∧ ∀ i, below i n → Gt c i = F i :=
  choose_ex (R := fun i x => x = F i) h n fun _ _ => ⟨_, rfl⟩

/-- **Recursion on the numbers of M.** -/
theorem rec_ex {F : Num M → Num M → Num M} (h : Dt₂ F) (a : Num M) :
    ∃ s : Num M → Num M, Dt₁ s ∧ s (zero M) = a ∧ ∀ n, s (succ n) = F n (s n) := by
  let Run : Num M → Num M → Prop := fun n c => Ln c = succ n ∧ Gt c (zero M) = a ∧ ∀ i, below i n → Gt c (succ i) = F i (Gt c i)
  have ex : ∀ n, ∃ c, Run n c := by
    refine Dn₁.ind (by dsimp only [Run]; dn) ?_ ?_
    · obtain ⟨c, hc⟩ := Ln_nil (M := M)
      refine ⟨Sn c a, by rw [Ln_Sn, hc], ?_, fun i hi => (not_below_zero i hi).elim⟩
      have := Gt_Sn_last c a; rwa [hc] at this
    · rintro n ⟨c, h1, h2, h3⟩
      have lt : ∀ {i}, below i (succ n) → below i (Ln c) := fun hi => h1 ▸ hi
      have h0 : below (zero M) (succ n) := (show ∀ n : Num M, below (zero M) (succ n) by transfer Nat.succ_pos) n
      refine ⟨Sn c (F n (Gt c n)), by rw [Ln_Sn, h1], by rw [Gt_Sn _ _ _ (lt h0)]; exact h2, fun i hi => ?_⟩
      rw [Gt_Sn _ _ i (lt hi)]
      rcases below_succ.1 hi with hi | rfl
      · have l : below (succ i) (succ n) := (show ∀ i n : Num M, below i n → below (succ i) (succ n) by transfer @Nat.succ_lt_succ) i n hi
        rw [Gt_Sn _ _ _ (lt l)]; exact h3 i hi
      · have := Gt_Sn_last c (F i (Gt c i)); rwa [h1] at this
  have un : ∀ {n c m d}, Run n c → Run m d → ∀ i, (below i (succ n) ∧ below i (succ m)) → Gt c i = Gt d i := by
    intro n c m d hc hd
    refine Dn₁.ind (by dn) (fun _ => hc.2.1.trans hd.2.1.symm) fun i ih l => ?_
    have p : ∀ i n : Num M, below (succ i) (succ n) → below i n := by transfer @Nat.lt_of_succ_lt_succ
    have l1 := p _ _ l.1; have l2 := p _ _ l.2
    rw [hc.2.2 i l1, hd.2.2 i l2, ih ⟨below_succ.2 (.inl l1), below_succ.2 (.inl l2)⟩]
  choose c hc using ex
  have self : ∀ n : Num M, below n (succ n) := fun n => below_succ.2 (.inr rfl)
  refine ⟨fun n => Gt (c n) n, ?_, (hc _).2.1, fun n => ?_⟩
  · have g : Dn₂ fun n y => ∃ d, Run n d ∧ y = Gt d n := by dsimp only [Run]; dn
    refine Dn.congr g fun d => ⟨?_, fun e => ⟨_, hc _, e⟩⟩
    rintro ⟨e, he, r⟩
    exact r.trans (un he (hc _) _ ⟨self _, self _⟩)
  · have := (hc (succ n)).2.2 n (self n)
    show Gt (c (succ n)) (succ n) = F n (Gt (c n) n)
    rw [this, un (hc (succ n)) (hc n) n ⟨below_succ.2 (.inl (self n)), self n⟩]

end

/-! ### 4. Models with the same numbers -/

open BMSBounds.RealSubmodel (Family model) in
/-- A model given by sets of M has the numbers of M, and the same true arithmetic. -/
theorem holds_model (C : Family M) (p : Fm n) : ∀ v : Fin n → Num M, p.holds (M := model C) (noSet (model C)) v ↔ p.holds (noSet M) v := by
  have t : ∀ {n : ℕ} (v : Fin n → Num M) (t : Tm n), tval (M := model C) v t = tval v t := by
    intro n v t
    induction t with
    | var i => rfl
    | zero => rfl
    | succ a ih => exact congrArg (succ (M := M)) ih
    | add a b ih jh => exact congrArg₂ (LaverZ2.Search.add (M := M)) ih jh
    | mul a b ih jh => exact congrArg₂ (LaverZ2.Search.mul (M := M)) ih jh
  induction p with
  | eq a b => intro v; exact Iff.of_eq (congrArg₂ Eq (t v a) (t v b))
  | mem a => intro v; exact Iff.rfl
  | neg p ih => intro v; exact not_congr (ih v)
  | conj p q ih jh => intro v; exact and_congr (ih v) (jh v)
  | all p ih => intro v; exact forall_congr' fun x => ih _

theorem tru_model [T : Tru M] (C : BMSBounds.RealSubmodel.Family M) : Tru (BMSBounds.RealSubmodel.model C) :=
  ⟨fun p h => (holds_model C p _).2 (T.out p h)⟩

/-- So R read in the smaller model is R read in M. -/
theorem sr_model (C : BMSBounds.RealSubmodel.Family M) (R : (Fin n → ℕ) → Prop) (v : Fin n → Num M) :
    sr (BMSBounds.RealSubmodel.model C) R v ↔ sr M R v := by
  unfold sr
  split_ifs with h
  · exact holds_model C _ v
  · exact Iff.rfl

theorem sf₁_model (C : BMSBounds.RealSubmodel.Family M) (F : ℕ → ℕ) (a : Num M) : sf₁ (BMSBounds.RealSubmodel.model C) F a = sf₁ M F a := by
  have e : (fun y : Num M => sr₂ (BMSBounds.RealSubmodel.model C) (fun a y => y = F a) a y) = fun y => sr₂ M (fun a y => y = F a) a y :=
    funext fun y => propext (sr_model C _ _)
  exact congrArg (pick (zero M)) e

theorem sf₂_model (C : BMSBounds.RealSubmodel.Family M) (F : ℕ → ℕ → ℕ) (a b : Num M) :
    sf₂ (BMSBounds.RealSubmodel.model C) F a b = sf₂ M F a b := by
  have e : (fun y : Num M => sr₃ (BMSBounds.RealSubmodel.model C) (fun a b y => y = F a b) a b y) = fun y => sr₃ M (fun a b y => y = F a b) a b y :=
    funext fun y => propext (sr_model C _ _)
  exact congrArg (pick (zero M)) e

#print axioms sf₂_model
#print axioms Dn₁.least
#print axioms choose_ex
#print axioms rec_ex
end QiOutside
