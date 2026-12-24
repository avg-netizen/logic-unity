import LogicUnity.CrossRepo.RoadCrossRootMainBenchSheFull

/-!
# Arithmetic inside the iterates

The marks ω, ω^ω, ω^(ω²), … are the points `pow k`, k = 0, 1, 2, …. They serve as numbers. Order and successor of numbers are relations of the language. With the
stored finite sets of pairs (`code_pairs`) addition and multiplication of numbers are first-order definable:

* `Df P`: the relation P is given by one first-order formula, the same for all θ and all index orders.
* `df_plus`, `df_times`: the graphs of + and · on the marks have this property. `arith`: both together.

So the standard model of arithmetic is definable in every iterate, also along the empty order.
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set FirstOrder
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm nf nf_idem nlt ren norm norm_dec norm_of_dec)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab LogicUnity.CrossRepo.MainMeasClos LogicUnity.CrossRepo.MainMeasClax LogicUnity.CrossRepo.MainMeasShe

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

set_option linter.checkUnivs false in
/-- A θ and an index order, not necessarily a well-order. -/
structure Lw where
  θ : Cardinal.{u}
  r : θ.IsRegular
  h : ℵ₀ < θ
  I : Type v
  ord : LinearOrder I

instance (w : Lw.{u, v}) : LinearOrder w.I := w.ord

/-- The points. -/
abbrev Lw.Pt (w : Lw.{u, v}) := Nw w.r w.h w.I

/-- **P is given by one formula, for all θ and all index orders.** -/
def Df {n : ℕ} (P : ∀ w : Lw.{u, v}, (Fin n → w.Pt) → Prop) : Prop := ∃ φ : fl.BoundedFormula Empty n, ∀ (w : Lw.{u, v}) (x : Fin n → w.Pt), φ.Realize default x ↔ P w x

section
variable {n : ℕ} {P Q : ∀ w : Lw.{u, v}, (Fin n → w.Pt) → Prop}

theorem Df.rel {k : ℕ} (R : Rl k) (g : Fin k → Fin n) : Df.{u, v} fun w x => MainMeasShe.rel w.r w.h R fun i => x (g i) :=
  ⟨Language.Relations.boundedFormula (L := fl) R fun i => .var (.inr (g i)), fun w x => by rw [Language.BoundedFormula.realize_rel]; rfl⟩

theorem Df.eq (a b : Fin n) : Df.{u, v} fun _ x => x a = x b :=
  ⟨Language.Term.bdEqual (.var (.inr a)) (.var (.inr b)), fun w x => by rw [Language.BoundedFormula.realize_bdEqual]; rfl⟩

theorem Df.not (H : Df P) : Df fun w x => ¬ P w x := by
  obtain ⟨φ, H⟩ := H; exact ⟨φ.not, fun w x => by rw [Language.BoundedFormula.realize_not, H]⟩

theorem Df.and (H : Df P) (H' : Df Q) : Df fun w x => P w x ∧ Q w x := by
  obtain ⟨φ, H⟩ := H; obtain ⟨ψ, H'⟩ := H'; exact ⟨φ ⊓ ψ, fun w x => by rw [Language.BoundedFormula.realize_inf, H, H']⟩

theorem Df.or (H : Df P) (H' : Df Q) : Df fun w x => P w x ∨ Q w x := by
  obtain ⟨φ, H⟩ := H; obtain ⟨ψ, H'⟩ := H'; exact ⟨φ ⊔ ψ, fun w x => by rw [Language.BoundedFormula.realize_sup, H, H']⟩

theorem Df.imp (H : Df P) (H' : Df Q) : Df fun w x => P w x → Q w x := by
  obtain ⟨φ, H⟩ := H; obtain ⟨ψ, H'⟩ := H'; exact ⟨φ.imp ψ, fun w x => by rw [Language.BoundedFormula.realize_imp, H, H']⟩

theorem Df.ex {P : ∀ w : Lw.{u, v}, (Fin n → w.Pt) → w.Pt → Prop} (H : Df.{u, v} (n := n+1) fun w x => P w (fun i => x i.castSucc) (x (Fin.last n))) :
    Df.{u, v} fun w x => ∃ y, P w x y := by
  obtain ⟨φ, H⟩ := H
  refine ⟨φ.ex, fun w x => ?_⟩
  rw [Language.BoundedFormula.realize_ex]
  refine exists_congr fun y => (H w _).trans ?_
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

theorem Df.all {P : ∀ w : Lw.{u, v}, (Fin n → w.Pt) → w.Pt → Prop} (H : Df.{u, v} (n := n+1) fun w x => P w (fun i => x i.castSucc) (x (Fin.last n))) :
    Df.{u, v} fun w x => ∀ y, P w x y := by
  obtain ⟨φ, H⟩ := H
  refine ⟨φ.all, fun w x => ?_⟩
  rw [Language.BoundedFormula.realize_all]
  refine forall_congr' fun y => (H w _).trans ?_
  simp only [Fin.snoc_castSucc, Fin.snoc_last]

end

/-! ### The relations -/

section
variable (w : Lw.{u, v})

/-- a + b = c -/
def dS (a b c : w.Pt) : Prop := MainMeasShe.rel w.r w.h .sum ![a, b, c]
def dT (a b c : w.Pt) : Prop := MainMeasShe.rel w.r w.h .tim ![a, b, c]
def dM (a : w.Pt) : Prop := MainMeasShe.rel w.r w.h .mark ![a]
def dO (a : w.Pt) : Prop := MainMeasShe.rel w.r w.h .one ![a]
def dX (a b : w.Pt) : Prop := MainMeasShe.rel w.r w.h .next ![a, b]
def dL (a b : w.Pt) : Prop := MainMeasShe.rel w.r w.h .lt ![a, b]

/-- c is a component of x. -/
def dC (c x : w.Pt) : Prop := ∃ a, ∃ y, ∃ b, dS w a c y ∧ dS w y b x ∧ ¬ dS w c b b

/-- The pair (s,k) is stored in x. -/
def dP (s k x : w.Pt) : Prop := ∃ c, dT w k s c ∧ dC w c x

/-- z is the first mark. -/
def dZ (z : w.Pt) : Prop := ∃ o, dO w o ∧ dX w o z

/-- On the places up to b, x stores at most one number. -/
def dF (b x : w.Pt) : Prop := ∀ s, ∀ k, ∀ k', dM w s ∧ dM w k ∧ dM w k' ∧ ¬ dL w b s ∧ dP w s k x ∧ dP w s k' x → k = k'

/-- **k + l = m, for marks.** -/
def dPlus (a b c : w.Pt) : Prop := (dM w a ∧ dM w b ∧ dM w c) ∧ ∃ x, dF w b x ∧ (∃ z, dZ w z ∧ dP w z a x) ∧ dP w b c x ∧
  ∀ s, ∀ s', ∀ k, ∀ k', dM w s ∧ dM w k ∧ dL w s b ∧ dX w s s' ∧ dX w k k' ∧ dP w s k x → dP w s' k' x

/-- **k · l = m, for marks.** -/
def dTimes (a b c : w.Pt) : Prop := (dM w a ∧ dM w b ∧ dM w c) ∧ (dZ w a ∧ dZ w c ∨ ¬ dZ w a ∧ ∃ x, dF w b x ∧ (∃ z, dZ w z ∧ dP w z z x) ∧ dP w b c x ∧
  ∀ s, ∀ s', ∀ k, ∀ k', dM w s ∧ dM w k ∧ dL w s b ∧ dX w s s' ∧ dPlus w k a k' ∧ dP w s k x → dP w s' k' x)

end

section
variable {n : ℕ}

theorem Df.congr {P Q : ∀ w : Lw.{u, v}, (Fin n → w.Pt) → Prop} (H : Df P) (e : ∀ w x, Q w x ↔ P w x) : Df Q := by
  obtain ⟨φ, H⟩ := H; exact ⟨φ, fun w x => (H w x).trans (e w x).symm⟩

theorem df1 (R : Rl 1) (a : Fin n) : Df.{u, v} fun w x => MainMeasShe.rel w.r w.h R ![x a] :=
  (Df.rel R ![a]).congr fun w x => iff_of_eq (congrArg _ (funext fun i => by fin_cases i; rfl))
theorem df2 (R : Rl 2) (a b : Fin n) : Df.{u, v} fun w x => MainMeasShe.rel w.r w.h R ![x a, x b] :=
  (Df.rel R ![a, b]).congr fun w x => iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))
theorem df3 (R : Rl 3) (a b c : Fin n) : Df.{u, v} fun w x => MainMeasShe.rel w.r w.h R ![x a, x b, x c] :=
  (Df.rel R ![a, b, c]).congr fun w x => iff_of_eq (congrArg _ (funext fun i => by fin_cases i <;> rfl))

theorem df_C (a b : Fin n) : Df.{u, v} fun w x => dC w (x a) (x b) :=
  .ex <| .ex <| .ex <| (df3 .sum _ _ _).and ((df3 .sum _ _ _).and (df3 .sum _ _ _).not)
theorem df_P (a b c : Fin n) : Df.{u, v} fun w x => dP w (x a) (x b) (x c) := .ex <| (df3 .tim _ _ _).and (df_C _ _)
theorem df_Z (a : Fin n) : Df.{u, v} fun w x => dZ w (x a) := .ex <| (df1 .one _).and (df2 .next _ _)
theorem df_F (a b : Fin n) : Df.{u, v} fun w x => dF w (x a) (x b) :=
  .all <| .all <| .all <| ((df1 .mark _).and ((df1 .mark _).and ((df1 .mark _).and ((df2 .lt _ _).not.and ((df_P _ _ _).and (df_P _ _ _)))))).imp (.eq _ _)

theorem df_plus (a b c : Fin n) : Df.{u, v} fun w x => dPlus w (x a) (x b) (x c) :=
  ((df1 .mark _).and ((df1 .mark _).and (df1 .mark _))).and <| .ex <| (df_F _ _).and <| (Df.ex <| (df_Z _).and (df_P _ _ _)).and <| (df_P _ _ _).and <|
    .all <| .all <| .all <| .all <| ((df1 .mark _).and ((df1 .mark _).and ((df2 .lt _ _).and ((df2 .next _ _).and ((df2 .next _ _).and (df_P _ _ _)))))).imp (df_P _ _ _)

theorem df_times (a b c : Fin n) : Df.{u, v} fun w x => dTimes w (x a) (x b) (x c) :=
  ((df1 .mark _).and ((df1 .mark _).and (df1 .mark _))).and <| ((df_Z _).and (df_Z _)).or <| (df_Z _).not.and <| .ex <| (df_F _ _).and <|
    (Df.ex <| (df_Z _).and (df_P _ _ _)).and <| (df_P _ _ _).and <|
    .all <| .all <| .all <| .all <| ((df1 .mark _).and ((df1 .mark _).and ((df2 .lt _ _).and ((df2 .next _ _).and ((df_plus _ _ _).and (df_P _ _ _)))))).imp (df_P _ _ _)

end

/-! ### They are right -/

section
variable (w : Lw.{u, v})

/-- The mark number k. -/
noncomputable def nb (k : ℕ) : w.Pt := pow w.r w.h k

theorem dM_iff (a : w.Pt) : dM w a ↔ ∃ k, a = nb w k := Iff.rfl

theorem nb_inj {k l : ℕ} : nb w k = nb w l ↔ k = l := ⟨fun e => pow_inj w.r w.h e, fun e => by rw [e]⟩

theorem dL_nb (k l : ℕ) : dL w (nb w k) (nb w l) ↔ k < l := by
  have m : StrictMono (nb w) := fun a b l => pow_strict w.r w.h l
  exact m.lt_iff_lt

theorem dZ_iff (a : w.Pt) : dZ w a ↔ a = nb w 0 := by
  constructor
  · rintro ⟨o, e, v, e1, e2⟩
    have e : o = o1 w.r w.h := e
    have e1 : o = qp w.r w.h v := e1
    have : v = 0 := (qp_strict w.r w.h).injective (e1.symm.trans e)
    subst this; exact e2
  · rintro rfl; exact ⟨o1 w.r w.h, rfl, 0, rfl, rfl⟩

theorem dX_nb (k : ℕ) (a : w.Pt) : dX w (nb w k) a ↔ a = nb w (k+1) := by
  constructor
  · rintro ⟨v, e1, e2⟩
    have e1 : qp w.r w.h (k+1) = qp w.r w.h v := e1
    have := (qp_strict w.r w.h).injective e1
    subst this; exact e2
  · rintro rfl; exact ⟨k+1, rfl, rfl⟩

theorem dC_iff (c x : w.Pt) : dC w c x ↔ Comp w.r w.h c x := by
  unfold dC Comp
  refine exists_congr fun a => exists_congr fun y => exists_congr fun b => Iff.rfl

theorem dP_nb (s k : ℕ) (x : w.Pt) : dP w (nb w s) (nb w k) x ↔ Comp w.r w.h (imul w.r w.h s (pow w.r w.h k)) x := by
  constructor
  · rintro ⟨c, t, H⟩
    have e : imul w.r w.h s (pow w.r w.h k) = c := (tim_pow w.r w.h s (nb w k) c).mp t
    rw [e]; exact (dC_iff w c x).mp H
  · intro H
    exact ⟨_, (tim_pow w.r w.h s (nb w k) _).mpr rfl, (dC_iff w _ x).mpr H⟩

/-- The table of a function that is at least the identity, up to b, is stored in a point. -/
theorem store (f : ℕ → ℕ) (b : ℕ) (H : ∀ s ≤ b, s ≤ f s) : ∃ x : w.Pt, ∀ s k, dP w (nb w s) (nb w k) x ↔ s ≤ b ∧ k = f s := by
  obtain ⟨x, hx⟩ := code_pairs (I := w.I) w.r w.h ((Finset.range (b+1)).image fun s => (f s, s)) (by
    rintro q hq
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hq
    exact H s (by simpa [Nat.lt_succ_iff] using hs))
  refine ⟨x, fun s k => (dP_nb w s k x).trans ((hx k s).trans ?_)⟩
  simp only [Finset.mem_image, Finset.mem_range, Prod.mk.injEq, Nat.lt_succ_iff]
  constructor
  · rintro ⟨s', l, rfl, rfl⟩; exact ⟨l, rfl⟩
  · rintro ⟨l, rfl⟩; exact ⟨s, l, rfl, rfl⟩

/-- A stored table that starts right and has the right steps is the table of f. -/
theorem table (f : ℕ → ℕ) {b c : ℕ} {x : w.Pt} (F : dF w (nb w b) x) (h0 : dP w (nb w 0) (nb w (f 0)) x) (hb : dP w (nb w b) (nb w c) x)
    (st : ∀ s < b, dP w (nb w s) (nb w (f s)) x → dP w (nb w (s+1)) (nb w (f (s+1))) x) : c = f b := by
  have all : ∀ s ≤ b, dP w (nb w s) (nb w (f s)) x := by
    intro s
    induction s with
    | zero => exact fun _ => h0
    | succ s ih => exact fun l => st s l (ih (Nat.le_of_succ_le l))
  exact (nb_inj w).mp (F _ _ _ ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩, fun l => lt_irrefl b ((dL_nb w b b).mp l), hb, all b le_rfl⟩)

theorem fun_of {f : ℕ → ℕ} {b : ℕ} {x : w.Pt} (H : ∀ s k, dP w (nb w s) (nb w k) x ↔ s ≤ b ∧ k = f s) : dF w (nb w b) x := by
  rintro _ _ _ ⟨⟨s, rfl⟩, ⟨k, rfl⟩, ⟨k', rfl⟩, -, h1, h2⟩
  exact congrArg _ (((H s k).mp h1).2.trans ((H s k').mp h2).2.symm)

/-- **Addition.** -/
theorem plus_iff (a b c : w.Pt) : dPlus w a b c ↔ ∃ k l, a = nb w k ∧ b = nb w l ∧ c = nb w (k + l) := by
  constructor
  · rintro ⟨⟨⟨k, rfl⟩, ⟨l, rfl⟩, ⟨m, rfl⟩⟩, x, F, ⟨z, hz, h0⟩, hb, st⟩
    rw [(dZ_iff w z).mp hz] at h0
    refine ⟨k, l, rfl, rfl, congrArg _ (table w (fun s => k + s) F h0 hb fun s hs H => ?_)⟩
    exact st _ _ _ _ ⟨⟨s, rfl⟩, ⟨k + s, rfl⟩, (dL_nb w s l).mpr hs, (dX_nb w s _).mpr rfl, (dX_nb w (k + s) _).mpr rfl, H⟩
  · rintro ⟨k, l, rfl, rfl, rfl⟩
    obtain ⟨x, hx⟩ := store w (fun s => k + s) l fun s _ => Nat.le_add_left s k
    refine ⟨⟨⟨k, rfl⟩, ⟨l, rfl⟩, ⟨k + l, rfl⟩⟩, x, fun_of w hx, ⟨_, (dZ_iff w _).mpr rfl, (hx 0 k).mpr ⟨zero_le, rfl⟩⟩, (hx l _).mpr ⟨le_rfl, rfl⟩, ?_⟩
    rintro _ s' _ k' ⟨⟨s, rfl⟩, ⟨m, rfl⟩, h1, h2, h3, h4⟩
    rw [(dX_nb w s s').mp h2, (dX_nb w m k').mp h3]
    obtain ⟨-, e⟩ := (hx s m).mp h4
    exact (hx _ _).mpr ⟨(dL_nb w s l).mp h1, by rw [e]; rfl⟩

/-- **Multiplication.** -/
theorem times_iff (a b c : w.Pt) : dTimes w a b c ↔ ∃ k l, a = nb w k ∧ b = nb w l ∧ c = nb w (k * l) := by
  constructor
  · rintro ⟨⟨⟨k, rfl⟩, ⟨l, rfl⟩, ⟨m, rfl⟩⟩, H | ⟨-, x, F, ⟨z, hz, h0⟩, hb, st⟩⟩
    · have ek := (nb_inj w).mp ((dZ_iff w _).mp H.1)
      have em := (nb_inj w).mp ((dZ_iff w _).mp H.2)
      exact ⟨k, l, rfl, rfl, congrArg (nb w) (by rw [ek, em, Nat.zero_mul])⟩
    · rw [(dZ_iff w z).mp hz] at h0
      refine ⟨k, l, rfl, rfl, congrArg _ (table w (fun s => k * s) F h0 hb fun s hs H => ?_)⟩
      exact st _ _ _ _ ⟨⟨s, rfl⟩, ⟨k * s, rfl⟩, (dL_nb w s l).mpr hs, (dX_nb w s _).mpr rfl, (plus_iff w _ _ _).mpr ⟨k * s, k, rfl, rfl, by rw [← Nat.mul_succ]⟩, H⟩
  · rintro ⟨k, l, rfl, rfl, rfl⟩
    refine ⟨⟨⟨k, rfl⟩, ⟨l, rfl⟩, ⟨k * l, rfl⟩⟩, ?_⟩
    rcases Nat.eq_zero_or_pos k with rfl | pos
    · exact .inl ⟨(dZ_iff w _).mpr rfl, (dZ_iff w _).mpr (by rw [Nat.zero_mul])⟩
    obtain ⟨x, hx⟩ := store w (fun s => k * s) l fun s _ => Nat.le_mul_of_pos_left s pos
    refine .inr ⟨fun e => pos.ne' ((nb_inj w).mp ((dZ_iff w _).mp e)), x, fun_of w hx, ⟨_, (dZ_iff w _).mpr rfl, (hx 0 0).mpr ⟨Nat.zero_le _, (Nat.mul_zero k).symm⟩⟩,
      (hx l _).mpr ⟨le_rfl, rfl⟩, ?_⟩
    rintro _ s' _ k' ⟨⟨s, rfl⟩, ⟨m, rfl⟩, h1, h2, h3, h4⟩
    obtain ⟨m', k1, e1, e2, rfl⟩ := (plus_iff w _ _ _).mp h3
    obtain rfl := (nb_inj w).mp e1
    obtain rfl := (nb_inj w).mp e2
    rw [(dX_nb w s s').mp h2]
    obtain ⟨-, e⟩ := (hx s m).mp h4
    exact (hx _ _).mpr ⟨(dL_nb w s l).mp h1, by rw [e, ← Nat.mul_succ]⟩

end

/-- **Arithmetic is definable in every iterate**, by the same three formulas for all θ and all index orders, also for the empty one: numbers are the marks; the graphs
of addition and multiplication are first-order. -/
theorem arith : ∃ (N : fl.BoundedFormula Empty 1) (S T : fl.BoundedFormula Empty 3), ∀ w : Lw.{u, v}, ∃ f : ℕ → w.Pt, Function.Injective f ∧
    (∀ x, N.Realize default x ↔ ∃ k, x 0 = f k) ∧ (∀ x, S.Realize default x ↔ ∃ k l, x 0 = f k ∧ x 1 = f l ∧ x 2 = f (k + l)) ∧
    ∀ x, T.Realize default x ↔ ∃ k l, x 0 = f k ∧ x 1 = f l ∧ x 2 = f (k * l) := by
  obtain ⟨N, hN⟩ := df1.{u, v} (n := 1) .mark 0
  obtain ⟨S, hS⟩ := df_plus.{u, v} (n := 3) 0 1 2
  obtain ⟨T, hT⟩ := df_times.{u, v} (n := 3) 0 1 2
  exact ⟨N, S, T, fun w => ⟨nb w, fun _ _ e => (nb_inj w).mp e, fun x => hN w x, fun x => (hS w x).trans (plus_iff w _ _ _),
    fun x => (hT w x).trans (times_iff w _ _ _)⟩⟩

end LogicUnity.CrossRepo.MainBench

#print axioms LogicUnity.CrossRepo.MainBench.arith
