import LogicUnity.CrossRepo.RoadCrossRootMainCoitAleDir

/-!
# Truth of a set E, with assignments of bounded rank

The truth relation of a level L_d[V] in `CoitTruSet` codes a finite sequence by nested pairs; so its members have unbounded finite rank over L_d[V], and d has to be a limit there.
Here an assignment is a set of pairs (i, x), i an index and x ∈ E. All assignments are then in one level a few steps above E.

`Fr`: formulas with named variables, `sat`: truth for an assignment, `code`. `Cor`: a bounded condition: each member of D is made by the five rules from members of D, and S has the right values at them.
`cor_sound`: **then each c ∈ D is the code of a formula f and (c, a) ∈ S iff f is true at a.** `exists_fr`: each formula of the language of (E, ∈, V) is such an f. `sat_def`: the sets given by such formulas
are definable subsets of E. `Uf`: relations given by one bounded formula in ∈ and V, the same for all V.
-/

namespace LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
open Set Ordinal FirstOrder Cardinal
open Rel Cert
open PlainMeas.Jh (tg tg_inj dl_def)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### One bounded formula -/

/-- **Given by one bounded formula**, the same for all V. -/
def Uf (k : ℕ) (Q : Set ZFSet.{u} → (Fin k → ZFSet.{u}) → Prop) : Prop := ∃ φ : Fm k, ∀ V v, Q V v ↔ φ.Sat (ZV V) v
/-- A variable. -/
def Vz (k : ℕ) (f : (Fin k → ZFSet.{u}) → ZFSet.{u}) : Prop := ∃ i, ∀ v, f v = v i

section Uf
variable {k : ℕ} {Q R : Set ZFSet.{u} → (Fin k → ZFSet.{u}) → Prop} {f g h : (Fin k → ZFSet.{u}) → ZFSet.{u}}

theorem Uf.congr (h : Uf k Q) (e : ∀ V v, R V v ↔ Q V v) : Uf k R := by obtain ⟨φ, h⟩ := h; exact ⟨φ, fun V v => (e V v).trans (h V v)⟩
theorem Uf.bd {Q : ∀ S : Str.{u+1}, (Fin k → S.M) → Prop} (h : Bd k Q) : Uf k fun V => Q (ZV V) := by obtain ⟨φ, h⟩ := h; exact ⟨φ, fun V v => h (ZV V) v⟩
theorem Uf.false : Uf.{u} k fun _ _ => False := ⟨.bot, fun _ _ => Iff.rfl⟩
theorem Uf.imp (h : Uf k Q) (h' : Uf k R) : Uf k fun V v => Q V v → R V v := by
  obtain ⟨φ, h⟩ := h; obtain ⟨ψ, h'⟩ := h'; exact ⟨.imp φ ψ, fun V v => imp_congr (h V v) (h' V v)⟩
theorem Uf.not (h : Uf k Q) : Uf k fun V v => ¬ Q V v := h.imp .false
theorem Uf.and (h : Uf k Q) (h' : Uf k R) : Uf k fun V v => Q V v ∧ R V v := (h.imp h'.not).not.congr fun _ _ => by tauto
theorem Uf.or (h : Uf k Q) (h' : Uf k R) : Uf k fun V v => Q V v ∨ R V v := (h.not.imp h').congr fun _ _ => by tauto
theorem Uf.iff (h : Uf k Q) (h' : Uf k R) : Uf k fun V v => (Q V v ↔ R V v) := ((h.imp h').and (h'.imp h)).congr fun _ _ => by tauto
theorem Uf.mem (hf : Vz k f) (hg : Vz k g) : Uf k fun _ v => f v ∈ g v := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg; exact ⟨.mem i j, fun V v => by change f v ∈ g v ↔ v i ∈ v j; rw [hi, hj]⟩
theorem Uf.eq (hf : Vz k f) (hg : Vz k g) : Uf k fun _ v => f v = g v := by
  obtain ⟨i, hi⟩ := hf; obtain ⟨j, hj⟩ := hg; exact ⟨.eq i j, fun V v => by change f v = g v ↔ v i = v j; rw [hi, hj]⟩
theorem Uf.big (hf : Vz k f) : Uf k fun V v => f v ∈ V := by obtain ⟨i, hi⟩ := hf; exact ⟨.big i, fun V v => by change f v ∈ V ↔ v i ∈ V; rw [hi]⟩
theorem Uf.all {Q : Set ZFSet.{u} → (Fin k → ZFSet.{u}) → ZFSet.{u} → Prop} (hf : Vz k f) (h : Uf (k+1) fun V v => Q V (Fin.init v) (v (Fin.last k))) : Uf k fun V v => ∀ y ∈ f v, Q V v y := by
  obtain ⟨j, hj⟩ := hf; obtain ⟨φ, h⟩ := h
  refine ⟨.all j φ, fun V v => ?_⟩
  change (∀ y ∈ f v, Q V v y) ↔ ∀ y, y ∈ v j → φ.Sat (ZV V) (Fin.snoc v y : Fin (k+1) → ZFSet.{u})
  rw [hj]
  refine forall_congr' fun y => imp_congr_right fun _ => ?_
  have := h V (Fin.snoc v y)
  simp only [Fin.init_snoc, Fin.snoc_last] at this
  exact this
theorem Uf.ex {Q : Set ZFSet.{u} → (Fin k → ZFSet.{u}) → ZFSet.{u} → Prop} (hf : Vz k f) (h : Uf (k+1) fun V v => Q V (Fin.init v) (v (Fin.last k))) : Uf k fun V v => ∃ y ∈ f v, Q V v y :=
  (Uf.all (Q := fun V v y => ¬ Q V v y) hf h.not).not.congr fun _ _ => by simp
theorem Uf.ren (h : Uf k Q) {n : ℕ} (ρ : Fin k → Fin n) : Uf n fun V v => Q V fun i => v (ρ i) := by
  obtain ⟨φ, h⟩ := h; exact ⟨φ.ren ρ, fun V v => (h V _).trans (φ.sat_ren (ZV V) ρ v).symm⟩
theorem Uf.sub (h : Uf k Q) {n : ℕ} {F : Fin k → (Fin n → ZFSet.{u}) → ZFSet.{u}} (hF : ∀ i, Vz n (F i)) : Uf n fun V v => Q V fun i => F i v := by
  choose ρ e using hF
  exact (h.ren ρ).congr fun V v => iff_of_eq (congrArg _ (funext fun i => e i v))
theorem Uf.pair (hf : Vz k f) (hg : Vz k g) (hh : Vz k h) : Uf k fun _ v => f v = ZFSet.pair (g v) (h v) := by
  have : Uf.{u} 3 fun _ v => v 0 = ZFSet.pair (v 1) (v 2) := (Uf.bd (bd_pr ⟨0, fun _ _ => rfl⟩ ⟨1, fun _ _ => rfl⟩ ⟨2, fun _ _ => rfl⟩)).congr fun V v => prZ.symm
  exact this.sub (F := ![f, g, h]) (by intro i; fin_cases i <;> assumption)
theorem Uf.at (hf : Vz k f) (hg : Vz k g) (hh : Vz k h) : Uf k fun _ v => ZFSet.pair (g v) (h v) ∈ f v := by
  have : Uf.{u} 3 fun _ v => ∃ p ∈ v 0, p = ZFSet.pair (v 1) (v 2) := .ex ⟨0, fun _ => rfl⟩ (.pair ⟨_, fun _ => rfl⟩ ⟨1, fun _ => rfl⟩ ⟨2, fun _ => rfl⟩)
  exact (this.sub (F := ![f, g, h]) (by intro i; fin_cases i <;> assumption)).congr fun V v => ⟨fun k => ⟨_, k, rfl⟩, fun ⟨p, k, e⟩ => e ▸ k⟩
theorem Uf.pair3 {l : (Fin k → ZFSet.{u}) → ZFSet.{u}} (hf : Vz k f) (hg : Vz k g) (hh : Vz k h) (hl : Vz k l) : Uf k fun _ v => f v = ZFSet.pair (g v) (ZFSet.pair (h v) (l v)) := by
  have : Uf.{u} 4 fun _ v => ∃ x ∈ v 0, ∃ q ∈ x, q = ZFSet.pair (v 2) (v 3) ∧ v 0 = ZFSet.pair (v 1) q :=
    .ex ⟨0, fun _ => rfl⟩ (.ex ⟨_, fun _ => rfl⟩ ((Uf.pair ⟨_, fun _ => rfl⟩ ⟨2, fun _ => rfl⟩ ⟨3, fun _ => rfl⟩).and (Uf.pair ⟨0, fun _ => rfl⟩ ⟨1, fun _ => rfl⟩ ⟨_, fun _ => rfl⟩)))
  refine (this.sub (F := ![f, g, h, l]) (by intro i; fin_cases i <;> assumption)).congr fun V v => ⟨fun e => ?_, fun ⟨x, _, q, _, e1, e⟩ => ?_⟩
  · obtain ⟨x, h1, h2⟩ := ZFSet.mem_sUnion.mp (pair_u (g v) (ZFSet.pair (h v) (l v))).2
    exact ⟨x, show x ∈ f v from e ▸ h1, _, h2, rfl, e⟩
  · exact (show f v = ZFSet.pair (g v) q from e).trans (by rw [show q = ZFSet.pair (h v) (l v) from e1])

variable {V : Set ZFSet.{u}} {δ : Ordinal.{u}}
theorem Uf.bq (h : Uf k Q) : Bq V δ k (Q V) := by obtain ⟨φ, h⟩ := h; exact fun a ha => ⟨a, ha, (Loc.fm φ).congr fun v _ => h V v⟩
theorem Uf.loc (h : Uf k Q) {a b : Ordinal.{u}} : Loc V a b k (Q V) := by obtain ⟨φ, h⟩ := h; exact (Loc.fm φ).congr fun v _ => h V v
theorem Uf.transfer {S T V' : Set ZFSet.{u}} {j : S → T} (hj : Bdd V V' j) (h : Uf k Q) (v : Fin k → S) : Q V (fun i => (v i).1) ↔ Q V' fun i => (j (v i)).1 := by
  obtain ⟨φ, h⟩ := h; exact (h V _).trans ((hj k φ v).trans (h V' _).symm)
end Uf

/-- Relations given by one bounded formula, by their form. -/
macro "uf" : tactic => `(tactic| repeat' (first
  | with_reducible exact Uf.false
  | with_reducible assumption
  | with_reducible refine Uf.and ?_ ?_
  | with_reducible refine Uf.or ?_ ?_
  | with_reducible refine Uf.iff ?_ ?_
  | with_reducible refine Uf.not ?_
  | with_reducible refine Uf.ex ?_ ?_
  | with_reducible refine Uf.all ?_ ?_
  | with_reducible refine Uf.imp ?_ ?_
  | with_reducible refine Uf.pair3 ?_ ?_ ?_ ?_
  | with_reducible refine Uf.pair ?_ ?_ ?_
  | with_reducible refine Uf.at ?_ ?_ ?_
  | with_reducible refine Uf.mem ?_ ?_
  | with_reducible refine Uf.eq ?_ ?_
  | with_reducible refine Uf.big ?_
  | exact ⟨_, fun _ => rfl⟩))

/-! ### Formulas with named variables -/

inductive Fr : Type (u+1)
  | mem (i j : ZFSet.{u})
  | eq (i j : ZFSet.{u})
  | big (i : ZFSet.{u})
  | nand (f g : Fr)
  | ex (i : ZFSet.{u}) (f : Fr)

/-- The value x for the variable i. -/
def upr (r : ZFSet.{u} → ZFSet.{u} → Prop) (i x : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} → Prop := fun j y => j = i ∧ y = x ∨ ¬ j = i ∧ r j y

/-- **Truth** of f in (E, ∈, V), for the values given by r. -/
def sat (V : Set ZFSet.{u}) (E : ZFSet.{u}) : Fr.{u} → (ZFSet.{u} → ZFSet.{u} → Prop) → Prop
  | .mem i j, r => ∃ x ∈ E, ∃ y ∈ E, r i x ∧ r j y ∧ x ∈ y
  | .eq i j, r => ∃ x ∈ E, r i x ∧ r j x
  | .big i, r => ∃ x ∈ E, r i x ∧ x ∈ V
  | .nand f g, r => ¬ (sat V E f r ∧ sat V E g r)
  | .ex i f, r => ∃ x ∈ E, sat V E f (upr r i x)

/-- The variables of f are in I. -/
def Fr.ix (I : ZFSet.{u}) : Fr.{u} → Prop
  | .mem i j => i ∈ I ∧ j ∈ I
  | .eq i j => i ∈ I ∧ j ∈ I
  | .big i => i ∈ I
  | .nand f g => f.ix I ∧ g.ix I
  | .ex i f => i ∈ I ∧ f.ix I

/-- **The code** of a formula. -/
noncomputable def code : Fr.{u} → ZFSet.{u}
  | .mem i j => ZFSet.pair (tg 0) (ZFSet.pair i j)
  | .eq i j => ZFSet.pair (tg 1) (ZFSet.pair i j)
  | .big i => ZFSet.pair (tg 2) (ZFSet.pair i i)
  | .nand f g => ZFSet.pair (tg 3) (ZFSet.pair (code f) (code g))
  | .ex i f => ZFSet.pair (tg 4) (ZFSet.pair i (code f))

theorem code_inj : ∀ {f g : Fr.{u}}, code f = code g → f = g := by
  have n (i j : ℕ) : tg.{u} i = tg j ↔ i = j := ⟨tg_inj, fun h => h ▸ rfl⟩
  intro f
  induction f with
  | nand f f' ih ih' => intro g h; cases g <;> simp only [code, ZFSet.pair_inj, n] at h <;> first | exact absurd h.1 (by decide) | exact congrArg₂ _ (ih h.2.1) (ih' h.2.2)
  | ex i f ih => intro g h; cases g <;> simp only [code, ZFSet.pair_inj, n] at h <;> first | exact absurd h.1 (by decide) | exact congrArg₂ _ h.2.1 (ih h.2.2)
  | mem i j => intro g h; cases g <;> simp only [code, ZFSet.pair_inj, n] at h <;> first | exact absurd h.1 (by decide) | exact congrArg₂ _ h.2.1 h.2.2
  | eq i j => intro g h; cases g <;> simp only [code, ZFSet.pair_inj, n] at h <;> first | exact absurd h.1 (by decide) | exact congrArg₂ _ h.2.1 h.2.2
  | big i => intro g h; cases g <;> simp only [code, ZFSet.pair_inj, n] at h <;> first | exact absurd h.1 (by decide) | exact congrArg _ h.2.1

theorem sat_congr {V : Set ZFSet.{u}} {E I : ZFSet.{u}} : ∀ {f : Fr.{u}} (_ : f.ix I) {r r' : ZFSet.{u} → ZFSet.{u} → Prop} (_ : ∀ i ∈ I, ∀ x ∈ E, r i x ↔ r' i x), sat V E f r ↔ sat V E f r' := by
  intro f
  induction f with
  | mem i j => exact fun h r r' e => exists_congr fun x => and_congr_right fun hx => exists_congr fun y => and_congr_right fun hy => and_congr (e _ h.1 _ hx) (and_congr_left' (e _ h.2 _ hy))
  | eq i j => exact fun h r r' e => exists_congr fun x => and_congr_right fun hx => and_congr (e _ h.1 _ hx) (e _ h.2 _ hx)
  | big i => exact fun h r r' e => exists_congr fun x => and_congr_right fun hx => and_congr_left' (e _ h _ hx)
  | nand f g ih ih' => exact fun h r r' e => not_congr (and_congr (ih h.1 e) (ih' h.2 e))
  | ex i f ih => exact fun h r r' e => exists_congr fun x => and_congr_right fun _ => ih h.2 fun j hj y hy => or_congr Iff.rfl (and_congr_right fun _ => e j hj y hy)

/-! ### Assignments as sets, and the condition on partial truth -/

/-- The values given by a set of pairs. -/
def rel (a : ZFSet.{u}) : ZFSet.{u} → ZFSet.{u} → Prop := fun i x => ZFSet.pair i x ∈ a

/-- a' is a with the value x at i. -/
def Upd (I E a' a i x : ZFSet.{u}) : Prop := ∀ j ∈ I, ∀ y ∈ E, ZFSet.pair j y ∈ a' ↔ j = i ∧ y = x ∨ ¬ j = i ∧ ZFSet.pair j y ∈ a

/-- A is a set of assignments: they have at most one value at each index, the empty one is there, and values can be changed. -/
def Asg (I E A : ZFSet.{u}) : Prop := (∀ a ∈ A, ∀ i ∈ I, ∀ x ∈ E, ∀ y ∈ E, ZFSet.pair i x ∈ a → ZFSet.pair i y ∈ a → x = y) ∧
  (∃ a ∈ A, ∀ i ∈ I, ∀ x ∈ E, ¬ ZFSet.pair i x ∈ a) ∧ ∀ a ∈ A, ∀ i ∈ I, ∀ x ∈ E, ∃ a' ∈ A, Upd I E a' a i x

/-- **The condition on partial truth**: the members of D are codes made from members of D, and S has the right values. -/
def Cor (V : Set ZFSet.{u}) (t : Fin 5 → ZFSet.{u}) (E I A D S : ZFSet.{u}) : Prop := ∀ c ∈ D,
  (∃ i ∈ I, ∃ j ∈ I, c = ZFSet.pair (t 0) (ZFSet.pair i j) ∧ ∀ a ∈ A, ZFSet.pair c a ∈ S ↔ ∃ x ∈ E, ∃ y ∈ E, ZFSet.pair i x ∈ a ∧ ZFSet.pair j y ∈ a ∧ x ∈ y) ∨
  (∃ i ∈ I, ∃ j ∈ I, c = ZFSet.pair (t 1) (ZFSet.pair i j) ∧ ∀ a ∈ A, ZFSet.pair c a ∈ S ↔ ∃ x ∈ E, ZFSet.pair i x ∈ a ∧ ZFSet.pair j x ∈ a) ∨
  (∃ i ∈ I, c = ZFSet.pair (t 2) (ZFSet.pair i i) ∧ ∀ a ∈ A, ZFSet.pair c a ∈ S ↔ ∃ x ∈ E, ZFSet.pair i x ∈ a ∧ x ∈ V) ∨
  (∃ f ∈ D, ∃ g ∈ D, c = ZFSet.pair (t 3) (ZFSet.pair f g) ∧ ∀ a ∈ A, ZFSet.pair c a ∈ S ↔ ¬ (ZFSet.pair f a ∈ S ∧ ZFSet.pair g a ∈ S)) ∨
  (∃ i ∈ I, ∃ f ∈ D, c = ZFSet.pair (t 4) (ZFSet.pair i f) ∧ ∀ a ∈ A, ZFSet.pair c a ∈ S ↔ ∃ x ∈ E, ∃ a' ∈ A, Upd I E a' a i x ∧ ZFSet.pair f a' ∈ S)

section Forms
variable {k : ℕ} {f₁ f₂ f₃ f₄ f₅ f₆ : (Fin k → ZFSet.{u}) → ZFSet.{u}}
theorem uf_upd (h₁ : Vz k f₁) (h₂ : Vz k f₂) (h₃ : Vz k f₃) (h₄ : Vz k f₄) (h₅ : Vz k f₅) (h₆ : Vz k f₆) : Uf k fun _ v => Upd (f₁ v) (f₂ v) (f₃ v) (f₄ v) (f₅ v) (f₆ v) := by
  have : Uf.{u} 6 fun _ v => Upd (v 0) (v 1) (v 2) (v 3) (v 4) (v 5) := by unfold Upd; uf
  exact this.sub (F := ![f₁, f₂, f₃, f₄, f₅, f₆]) (by intro i; fin_cases i <;> assumption)
theorem uf_asg (h₁ : Vz k f₁) (h₂ : Vz k f₂) (h₃ : Vz k f₃) : Uf k fun _ v => Asg (f₁ v) (f₂ v) (f₃ v) := by
  have : Uf.{u} 3 fun _ v => Asg (v 0) (v 1) (v 2) := by
    unfold Asg; uf
    apply uf_upd <;> exact ⟨_, fun _ => rfl⟩
  exact this.sub (F := ![f₁, f₂, f₃]) (by intro i; fin_cases i <;> assumption)
theorem uf_cor {t : Fin 5 → (Fin k → ZFSet.{u}) → ZFSet.{u}} (ht : ∀ i, Vz k (t i)) (h₁ : Vz k f₁) (h₂ : Vz k f₂) (h₃ : Vz k f₃) (h₄ : Vz k f₄) (h₅ : Vz k f₅) :
    Uf k fun V v => Cor V (fun i => t i v) (f₁ v) (f₂ v) (f₃ v) (f₄ v) (f₅ v) := by
  have : Uf.{u} 10 fun V v => Cor V ![v 0, v 1, v 2, v 3, v 4] (v 5) (v 6) (v 7) (v 8) (v 9) := by
    unfold Cor
    simp only [Matrix.cons_val]
    uf
    apply uf_upd <;> exact ⟨_, fun _ => rfl⟩
  refine (this.sub (F := ![t 0, t 1, t 2, t 3, t 4, f₁, f₂, f₃, f₄, f₅]) (by intro i; fin_cases i <;> first | assumption | exact ht _)).congr fun V v => ?_
  refine iff_of_eq (congrArg (fun s => Cor V s _ _ _ _ _) (funext fun i => ?_))
  fin_cases i <;> rfl
end Forms

section Sound
variable {V : Set ZFSet.{u}} {E I A D S : ZFSet.{u}}

theorem rank_pair (a b : ZFSet.{u}) : a.rank < (ZFSet.pair a b).rank ∧ b.rank < (ZFSet.pair a b).rank := by
  have h1 : ({a, b} : ZFSet.{u}) ∈ ZFSet.pair a b := by rw [ZFSet.pair, ZFSet.mem_pair]; exact .inr rfl
  exact ⟨(ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (.inl rfl))).trans (ZFSet.rank_lt_of_mem h1), (ZFSet.rank_lt_of_mem (ZFSet.mem_pair.mpr (.inr rfl))).trans (ZFSet.rank_lt_of_mem h1)⟩

/-- The code of a formula, for any five sets in place of the five marks. -/
noncomputable def codet (t : Fin 5 → ZFSet.{u}) : Fr.{u} → ZFSet.{u}
  | .mem i j => ZFSet.pair (t 0) (ZFSet.pair i j)
  | .eq i j => ZFSet.pair (t 1) (ZFSet.pair i j)
  | .big i => ZFSet.pair (t 2) (ZFSet.pair i i)
  | .nand f g => ZFSet.pair (t 3) (ZFSet.pair (codet t f) (codet t g))
  | .ex i f => ZFSet.pair (t 4) (ZFSet.pair i (codet t f))
/-- The five marks. -/
noncomputable def tt (i : Fin 5) : ZFSet.{u} := tg i.1
theorem codet_tt : ∀ f : Fr.{u}, codet tt f = code f
  | .mem _ _ => rfl
  | .eq _ _ => rfl
  | .big _ => rfl
  | .nand f g => by rw [codet, code, codet_tt f, codet_tt g]; rfl
  | .ex i f => by rw [codet, code, codet_tt f]; rfl

theorem sat_ex {i : ZFSet.{u}} {f : Fr.{u}} (hA : Asg I E A) (hi : i ∈ I) (hf : f.ix I) {a : ZFSet.{u}} (ha : a ∈ A) :
    sat V E (.ex i f) (rel a) ↔ ∃ x ∈ E, ∃ a' ∈ A, Upd I E a' a i x ∧ sat V E f (rel a') := by
  refine exists_congr fun x => and_congr_right fun hx => ?_
  have e {a'} (h : Upd I E a' a i x) : sat V E f (upr (rel a) i x) ↔ sat V E f (rel a') := sat_congr hf fun j hj y hy => (h j hj y hy).symm
  constructor
  · intro h
    obtain ⟨a', h1, h2⟩ := hA.2.2 a ha i hi x hx
    exact ⟨a', h1, h2, (e h2).mp h⟩
  · rintro ⟨a', -, h2, h⟩; exact (e h2).mpr h

/-- **The members of D are codes, and S has the values of the formulas.** -/
theorem cor_sound {t : Fin 5 → ZFSet.{u}} (hA : Asg I E A) (h : Cor V t E I A D S) : ∀ c ∈ D, ∃ f : Fr.{u}, f.ix I ∧ c = codet t f ∧ ∀ a ∈ A, ZFSet.pair c a ∈ S ↔ sat V E f (rel a) := by
  have key : ∀ o : Ordinal.{u}, ∀ c ∈ D, c.rank = o → ∃ f : Fr.{u}, f.ix I ∧ c = codet t f ∧ ∀ a ∈ A, ZFSet.pair c a ∈ S ↔ sat V E f (rel a) := by
    intro o
    induction o using WellFoundedLT.induction with
    | ind o ih =>
      rintro c hc rfl
      have ih (c' : ZFSet.{u}) (hc' : c' ∈ D) (l : c'.rank < c.rank) := ih _ l c' hc' rfl
      rcases h c hc with ⟨i, hi, j, hj, e, k⟩ | ⟨i, hi, j, hj, e, k⟩ | ⟨i, hi, e, k⟩ | ⟨f, hf, g, hg, e, k⟩ | ⟨i, hi, f, hf, e, k⟩
      · exact ⟨.mem i j, ⟨hi, hj⟩, e, k⟩
      · exact ⟨.eq i j, ⟨hi, hj⟩, e, k⟩
      · exact ⟨.big i, hi, e, k⟩
      · obtain ⟨f', f1, f2, f3⟩ := ih f hf (by rw [e]; exact (rank_pair _ _).1.trans (rank_pair _ _).2)
        obtain ⟨g', g1, g2, g3⟩ := ih g hg (by rw [e]; exact (rank_pair _ _).2.trans (rank_pair _ _).2)
        exact ⟨.nand f' g', ⟨f1, g1⟩, by rw [e, codet, ← f2, ← g2], fun a ha => (k a ha).trans (not_congr (and_congr (f3 a ha) (g3 a ha)))⟩
      · obtain ⟨f', f1, f2, f3⟩ := ih f hf (by rw [e]; exact (rank_pair _ _).2.trans (rank_pair _ _).2)
        refine ⟨.ex i f', ⟨hi, f1⟩, by rw [e, codet, ← f2], fun a ha => (k a ha).trans (Iff.trans ?_ (sat_ex hA hi f1 ha).symm)⟩
        exact exists_congr fun x => and_congr_right fun _ => exists_congr fun a' => and_congr_right fun ha' => and_congr_right fun _ => f3 a' ha'
  exact fun c hc => key _ c hc rfl

/-- The parts of a formula. -/
def Sb : Fr.{u} → Set Fr.{u}
  | .nand f g => {.nand f g} ∪ (Sb f ∪ Sb g)
  | .ex i f => {.ex i f} ∪ Sb f
  | f => {f}
theorem sb_self (f : Fr.{u}) : f ∈ Sb f := by cases f <;> simp [Sb]
theorem sb_fin (f : Fr.{u}) : (Sb f).Finite := by
  induction f with
  | nand f g h h' => exact (Set.finite_singleton _).union (h.union h')
  | ex i f h => exact (Set.finite_singleton _).union h
  | _ => exact Set.finite_singleton _
theorem sb_nand {f g h : Fr.{u}} : Fr.nand g h ∈ Sb f → g ∈ Sb f ∧ h ∈ Sb f := by
  induction f with
  | nand f f' k k' =>
    rintro (e | e | e)
    · obtain ⟨rfl, rfl⟩ := Fr.nand.inj e; exact ⟨.inr (.inl (sb_self _)), .inr (.inr (sb_self _))⟩
    · exact ⟨.inr (.inl (k e).1), .inr (.inl (k e).2)⟩
    · exact ⟨.inr (.inr (k' e).1), .inr (.inr (k' e).2)⟩
  | ex i f k =>
    rintro (e | e)
    · exact absurd e (by simp)
    · exact ⟨.inr (k e).1, .inr (k e).2⟩
  | _ => intro e; exact absurd e (by simp [Sb])
theorem sb_ex {f h : Fr.{u}} {i : ZFSet.{u}} : Fr.ex i h ∈ Sb f → h ∈ Sb f := by
  induction f with
  | nand f f' k k' =>
    rintro (e | e | e)
    · exact absurd e (by simp)
    · exact .inr (.inl (k e))
    · exact .inr (.inr (k' e))
  | ex i f k =>
    rintro (e | e)
    · obtain ⟨-, rfl⟩ := Fr.ex.inj e; exact .inr (sb_self _)
    · exact .inr (k e)
  | _ => intro e; exact absurd e (by simp [Sb])
theorem sb_ix {f g : Fr.{u}} (h : f.ix I) : g ∈ Sb f → g.ix I := by
  induction f with
  | nand f f' k k' =>
    rintro (e | e | e)
    · obtain rfl := e; exact h
    · exact k h.1 e
    · exact k' h.2 e
  | ex i f k =>
    rintro (e | e)
    · obtain rfl := e; exact h
    · exact k h.2 e
  | _ => intro e; obtain rfl := e; exact h
theorem sb_code {X : Set ZFSet.{u}} (tX : Trans' X) {f g : Fr.{u}} (h : code f ∈ X) : g ∈ Sb f → code g ∈ X := by
  induction f with
  | nand f f' k k' =>
    have h' := right_mem tX h
    rintro (e | e | e)
    · obtain rfl := e; exact h
    · exact k (left_mem tX h') e
    · exact k' (right_mem tX h') e
  | ex i f k =>
    have h' := right_mem tX h
    rintro (e | e)
    · obtain rfl := e; exact h
    · exact k (right_mem tX h') e
  | _ => intro e; obtain rfl := e; exact h

/-- **The true values satisfy the condition.** -/
theorem cor_of (hA : Asg I E A) {f : Fr.{u}} (hf : f.ix I) (hD : ∀ c, c ∈ D ↔ ∃ g ∈ Sb f, c = code g) (hS : ∀ g ∈ Sb f, ∀ a ∈ A, ZFSet.pair (code g) a ∈ S ↔ sat V E g (rel a)) :
    Cor V tt E I A D S := by
  intro c hc
  obtain ⟨g, hg, rfl⟩ := (hD c).mp hc
  have ig := sb_ix hf hg
  cases g with
  | mem i j => exact .inl ⟨i, ig.1, j, ig.2, rfl, fun a ha => hS _ hg a ha⟩
  | eq i j => exact .inr (.inl ⟨i, ig.1, j, ig.2, rfl, fun a ha => hS _ hg a ha⟩)
  | big i => exact .inr (.inr (.inl ⟨i, ig, rfl, fun a ha => hS _ hg a ha⟩))
  | nand g h =>
    obtain ⟨h1, h2⟩ := sb_nand hg
    exact .inr (.inr (.inr (.inl ⟨_, (hD _).mpr ⟨g, h1, rfl⟩, _, (hD _).mpr ⟨h, h2, rfl⟩, rfl, fun a ha => (hS _ hg a ha).trans (not_congr (and_congr (hS _ h1 a ha).symm (hS _ h2 a ha).symm))⟩)))
  | ex i g =>
    have h1 := sb_ex hg
    refine .inr (.inr (.inr (.inr ⟨i, ig.1, _, (hD _).mpr ⟨g, h1, rfl⟩, rfl, fun a ha => (hS _ hg a ha).trans ((sat_ex hA ig.1 ig.2 ha).trans ?_)⟩)))
    exact exists_congr fun x => and_congr_right fun _ => exists_congr fun a' => and_congr_right fun ha' => and_congr_right fun _ => (hS _ h1 a' ha').symm
end Sound

/-! ### These formulas and the language of (E, ∈, V) -/

/-- The number n as a set. -/
noncomputable def nz (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet
theorem nz_inj {n m : ℕ} (h : nz.{u} n = nz m) : n = m := by exact_mod_cast Ordinal.toZFSet_injective h
/-- The variables of f are among the first N numbers. -/
def Fr.nx (N : ℕ) : Fr.{u} → Prop
  | .mem i j => (∃ m < N, i = nz m) ∧ ∃ m < N, j = nz m
  | .eq i j => (∃ m < N, i = nz m) ∧ ∃ m < N, j = nz m
  | .big i => ∃ m < N, i = nz m
  | .nand f g => f.nx N ∧ g.nx N
  | .ex i f => (∃ m < N, i = nz m) ∧ f.nx N
theorem Fr.nx.mono {N M : ℕ} (l : N ≤ M) : ∀ {f : Fr.{u}}, f.nx N → f.nx M
  | .mem _ _, ⟨⟨m, h, e⟩, ⟨m', h', e'⟩⟩ => ⟨⟨m, h.trans_le l, e⟩, ⟨m', h'.trans_le l, e'⟩⟩
  | .eq _ _, ⟨⟨m, h, e⟩, ⟨m', h', e'⟩⟩ => ⟨⟨m, h.trans_le l, e⟩, ⟨m', h'.trans_le l, e'⟩⟩
  | .big _, ⟨m, h, e⟩ => ⟨m, h.trans_le l, e⟩
  | .nand _ _, ⟨h, h'⟩ => ⟨h.mono l, h'.mono l⟩
  | .ex _ _, ⟨⟨m, h, e⟩, h'⟩ => ⟨⟨m, h.trans_le l, e⟩, h'.mono l⟩
theorem Fr.nx.ix {N : ℕ} {I : ZFSet.{u}} (hI : ∀ m < N, nz m ∈ I) : ∀ {f : Fr.{u}}, f.nx N → f.ix I
  | .mem _ _, ⟨⟨m, h, e⟩, ⟨m', h', e'⟩⟩ => ⟨e ▸ hI m h, e' ▸ hI m' h'⟩
  | .eq _ _, ⟨⟨m, h, e⟩, ⟨m', h', e'⟩⟩ => ⟨e ▸ hI m h, e' ▸ hI m' h'⟩
  | .big _, ⟨m, h, e⟩ => e ▸ hI m h
  | .nand _ _, ⟨h, h'⟩ => ⟨h.ix hI, h'.ix hI⟩
  | .ex _ _, ⟨⟨m, h, e⟩, h'⟩ => ⟨e ▸ hI m h, h'.ix hI⟩
theorem Fr.nx.lev {V : Set ZFSet.{u}} {N : ℕ} : ∀ {f : Fr.{u}}, f.nx N → code f ∈ Lev V ω := by
  have L := isSuccLimit_omega0.{u}
  have nn (m : ℕ) : nz.{u} m ∈ Lev V ω := (ord_mem _ _).mpr (natCast_lt_omega0 m)
  have tl : ∀ m, tg.{u} m ∈ Lev V ω := fun m => by
    induction m with
    | zero => have := nn 0; rwa [nz, Nat.cast_zero, Ordinal.toZFSet_zero] at this
    | succ m ih =>
      obtain ⟨b, hb, h⟩ := lev_lt L ih
      have := upr_succ h h
      rw [ZFSet.pair_eq_singleton] at this
      exact lev_mono (L.succ_lt hb).le this
  intro f
  induction f with
  | mem i j => rintro ⟨⟨m, h, rfl⟩, ⟨m', h', rfl⟩⟩; exact pair_lim L (tl _) (pair_lim L (nn _) (nn _))
  | eq i j => rintro ⟨⟨m, h, rfl⟩, ⟨m', h', rfl⟩⟩; exact pair_lim L (tl _) (pair_lim L (nn _) (nn _))
  | big i => rintro ⟨m, h, rfl⟩; exact pair_lim L (tl _) (pair_lim L (nn _) (nn _))
  | nand f g h h' => exact fun k => pair_lim L (tl _) (pair_lim L (h k.1) (h' k.2))
  | ex i f h => rintro ⟨⟨m, _, rfl⟩, k⟩; exact pair_lim L (tl _) (pair_lim L (nn _) (h k))

/-- The values of a tuple at the numbers. -/
def tr {X : Set ZFSet.{u}} {n : ℕ} (v : Fin n → X) : ZFSet.{u} → ZFSet.{u} → Prop := fun i x => ∃ j : Fin n, i = nz j.1 ∧ x = (v j).1
theorem tr_snoc {X : Set ZFSet.{u}} {n : ℕ} (v : Fin n → X) (x : X) : upr (tr v) (nz n) x.1 = tr (Fin.snoc v x : Fin (n+1) → X) := by
  funext i y
  refine propext ⟨?_, ?_⟩
  · rintro (⟨rfl, rfl⟩ | ⟨_, j, rfl, rfl⟩)
    · exact ⟨Fin.last n, rfl, by rw [Fin.snoc_last]⟩
    · exact ⟨j.castSucc, rfl, by rw [Fin.snoc_castSucc]⟩
  · rintro ⟨j, rfl, rfl⟩
    refine Fin.lastCases ?_ (fun j => ?_) j
    · exact .inl ⟨rfl, by rw [Fin.snoc_last]⟩
    · exact .inr ⟨fun e => (nz_inj e).not_lt j.2, j, rfl, by rw [Fin.snoc_castSucc]⟩
theorem tr_iff {X : Set ZFSet.{u}} {n : ℕ} (v : Fin n → X) (i : Fin n) (x : ZFSet.{u}) : tr v (nz i.1) x ↔ x = (v i).1 :=
  ⟨fun ⟨j, e, h⟩ => by rw [h, show i = j from Fin.ext (nz_inj e)], fun h => ⟨i, rfl, h⟩⟩

/-- **Each formula of the language is one with named variables.** -/
theorem exists_fr : ∀ (n : ℕ) (φ : F n), ∃ (f : Fr.{u}) (N : ℕ), f.nx N ∧ ∀ (V X : Set ZFSet.{u}) (E : ZFSet.{u}), (∀ z, z ∈ E ↔ z ∈ X) → ∀ v : Fin n → X, sat V E f (tr v) ↔ In' V X φ v := by
  refine Rel.formula_ind ?_ ?_ ?_ ?_ ?_ ?_
  · intro n
    let g : Fr.{u} := .big (nz 0)
    have g1 : g.nx 1 := ⟨0, Nat.one_pos, rfl⟩
    refine ⟨.nand (.nand g (.nand g g)) (.nand g (.nand g g)), 1, ⟨⟨g1, g1, g1⟩, g1, g1, g1⟩, fun V X E h v => ?_⟩
    refine Iff.trans ?_ (show False ↔ In' V X bot' v from Iff.rfl)
    simp only [sat]; tauto
  · intro n i j
    refine ⟨.eq (nz i.1) (nz j.1), n, ⟨⟨_, i.2, rfl⟩, ⟨_, j.2, rfl⟩⟩, fun V X E h v => ?_⟩
    simp only [sat, tr_iff]
    exact ⟨fun ⟨x, _, e1, e2⟩ => Subtype.ext (e1.symm.trans e2), fun e => ⟨_, (h _).mpr (v i).2, rfl, congrArg Subtype.val (show v i = v j from e)⟩⟩
  · intro n i j
    refine ⟨.mem (nz i.1) (nz j.1), n, ⟨⟨_, i.2, rfl⟩, ⟨_, j.2, rfl⟩⟩, fun V X E h v => ?_⟩
    simp only [sat, tr_iff]
    exact ⟨fun ⟨x, _, y, _, e1, e2, k⟩ => by rw [e1, e2] at k; exact k, fun k => ⟨_, (h _).mpr (v i).2, _, (h _).mpr (v j).2, rfl, rfl, k⟩⟩
  · intro n i
    refine ⟨.big (nz i.1), n, ⟨_, i.2, rfl⟩, fun V X E h v => ?_⟩
    simp only [sat, tr_iff]
    exact ⟨fun ⟨x, _, e1, k⟩ => by rw [e1] at k; exact k, fun k => ⟨_, (h _).mpr (v i).2, rfl, k⟩⟩
  · rintro n φ ψ ⟨f, N, hf, kf⟩ ⟨g, M, hg, kg⟩
    refine ⟨.nand f (.nand g g), max N M, ⟨hf.mono (le_max_left _ _), hg.mono (le_max_right _ _), hg.mono (le_max_right _ _)⟩, fun V X E h v => ?_⟩
    refine Iff.trans ?_ (show (In' V X φ v → In' V X ψ v) ↔ In' V X (imp' φ ψ) v from Iff.rfl)
    rw [← kf V X E h v, ← kg V X E h v]
    simp only [sat]; tauto
  · rintro n φ ⟨f, N, hf, kf⟩
    have i1 : ∃ m < max N (n+1), nz.{u} n = nz m := ⟨n, (Nat.lt_succ_self n).trans_le (le_max_right _ _), rfl⟩
    have f1 := hf.mono (le_max_left N (n+1))
    refine ⟨.nand (.ex (nz n) (.nand f f)) (.ex (nz n) (.nand f f)), max N (n+1), ⟨⟨i1, f1, f1⟩, i1, f1, f1⟩, fun V X E h v => ?_⟩
    refine Iff.trans ?_ (show (∀ x : X, In' V X φ (Fin.snoc v x)) ↔ In' V X (all' fun _ => φ) v from Iff.rfl)
    simp only [← kf V X E h, ← tr_snoc]
    simp only [sat]
    constructor
    · intro k x
      by_contra c
      exact k ⟨⟨x.1, (h _).mpr x.2, fun q => c q.1⟩, ⟨x.1, (h _).mpr x.2, fun q => c q.1⟩⟩
    · rintro k ⟨⟨x, hx, q⟩, -⟩; exact q ⟨k ⟨x, (h x).mp hx⟩, k ⟨x, (h x).mp hx⟩⟩

/-- **The relations given by these formulas are definable**, for values at the indices that are elements of E or variables. -/
theorem sat_dl {V X : Set ZFSet.{u}} {E : ZFSet.{u}} (h : ∀ z, z ∈ E ↔ z ∈ X) : ∀ (f : Fr.{u}) (n : ℕ) (ρ : ZFSet.{u} → Option (Fin n ⊕ X)),
    Dl V X n fun v => sat V E f fun i x => ∃ s, ρ i = some s ∧ x = (Sum.elim v id s).1 := by
  intro f
  have one (n : ℕ) (ρ : ZFSet.{u} → Option (Fin n ⊕ X)) (i : ZFSet.{u}) (j : Fin n) : Dl V X n fun v => ∃ s, ρ i = some s ∧ (v j).1 = (Sum.elim v id s).1 := by
    rcases q : ρ i with _ | (s | s)
    · exact Df.false.congr fun v => by simp
    · exact (Dl.eq j s).congr fun v => by simp
    · exact (Dl.eqc s.2 j).congr fun v => by simp
  have up (n : ℕ) (ρ : ZFSet.{u} → Option (Fin n ⊕ X)) : ∃ ρ' : ZFSet.{u} → Option (Fin (n+1) ⊕ X), ∀ (v : Fin (n+1) → X) i x,
      (∃ s, ρ' i = some s ∧ x = (Sum.elim v id s).1) ↔ ∃ s, ρ i = some s ∧ x = (Sum.elim (Fin.init v) id s).1 := by
    refine ⟨fun i => (ρ i).map (Sum.map Fin.castSucc id), fun v i x => ?_⟩
    rcases q : ρ i with _ | (s | s) <;> simp [q, Fin.init]
  have E1 {n : ℕ} {Q : (Fin n → X) → X → Prop} (k : Dl V X (n+1) fun v => Q (Fin.init v) (v (Fin.last n))) : Dl V X n fun v => ∃ x : X, Q v x := Df.ex k
  have ez {p : ZFSet.{u} → Prop} : (∃ x ∈ E, p x) ↔ ∃ x : X, p x.1 := ⟨fun ⟨x, hx, k⟩ => ⟨⟨x, (h x).mp hx⟩, k⟩, fun ⟨x, k⟩ => ⟨x.1, (h _).mpr x.2, k⟩⟩
  induction f with
  | mem i j =>
    intro n ρ
    obtain ⟨ρ', h1⟩ := up n ρ
    obtain ⟨ρ2, h2⟩ := up _ ρ'
    simp only [sat, ez]
    refine E1 (E1 (Q := fun v y => (∃ s, ρ i = some s ∧ (v (Fin.last n)).1 = (Sum.elim (Fin.init v) id s).1) ∧ (∃ s, ρ j = some s ∧ y.1 = (Sum.elim (Fin.init v) id s).1) ∧ (v (Fin.last n)).1 ∈ y.1) ?_)
    refine ((one _ ρ2 i (Fin.last n).castSucc).and ((one _ ρ2 j (Fin.last _)).and (Dl.mem (Fin.last n).castSucc (Fin.last _)))).congr fun v => ?_
    rw [h2, h1, h2, h1]; exact Iff.rfl
  | eq i j =>
    intro n ρ
    obtain ⟨ρ', h1⟩ := up n ρ
    simp only [sat, ez]
    refine E1 (((one _ ρ' i (Fin.last _)).and (one _ ρ' j (Fin.last _))).congr fun v => ?_)
    rw [h1, h1]
  | big i =>
    intro n ρ
    obtain ⟨ρ', h1⟩ := up n ρ
    simp only [sat, ez]
    refine E1 (((one _ ρ' i (Fin.last _)).and (Dl.big (Fin.last _))).congr fun v => ?_)
    rw [h1]
  | nand f g ih ih' => exact fun n ρ => ((ih n ρ).and (ih' n ρ)).not
  | ex i f ih =>
    classical
    intro n ρ
    obtain ⟨ρ', h1⟩ := up n ρ
    simp only [sat, ez]
    refine E1 ((ih (n+1) fun j => if j = i then some (.inl (Fin.last n)) else ρ' j).congr fun v => ?_)
    refine iff_of_eq (congrArg _ (funext fun j => funext fun x => propext ?_))
    by_cases q : j = i
    · simp [upr, q]
    · simp only [upr, q, false_and, false_or, not_false_eq_true, true_and, if_false]
      exact (h1 v j x).symm

/-- **The subset of E given by f** is a definable subset. -/
theorem sat_def {V X : Set ZFSet.{u}} {E I A a i₀ y : ZFSet.{u}} (h : ∀ z, z ∈ E ↔ z ∈ X) (hA : Asg I E A) (ha : a ∈ A) {f : Fr.{u}} (hf : f.ix I)
    (hy : ∀ x, x ∈ y ↔ x ∈ E ∧ sat V E f (upr (rel a) i₀ x)) : y ∈ Def V X := by
  classical
  let ρ (i : ZFSet.{u}) : Option (Fin 1 ⊕ X) := if i = i₀ then some (.inl 0) else if q : ∃ x : X, ZFSet.pair i x.1 ∈ a then some (.inr q.choose) else none
  refine dl_def (Q := fun x => sat V E f (upr (rel a) i₀ x)) ((sat_dl h f 1 ρ).congr fun v => ?_) fun z => (hy z).trans (and_congr_left' (h z))
  refine sat_congr hf fun i hi x hx => ?_
  by_cases q : i = i₀
  · simp [upr, ρ, q]
  · simp only [upr, q, false_and, false_or, not_false_eq_true, true_and, ρ, if_false]
    by_cases k : ∃ x : X, ZFSet.pair i x.1 ∈ a
    · rw [dif_pos k]
      constructor
      · intro hx'
        exact ⟨_, rfl, hA.1 a ha i hi x hx _ ((h _).mpr k.choose.2) hx' k.choose_spec⟩
      · rintro ⟨s, e, rfl⟩
        obtain rfl := Option.some.inj e
        exact k.choose_spec
    · rw [dif_neg k]
      exact ⟨fun hx' => absurd ⟨⟨x, (h x).mp hx⟩, hx'⟩ k, fun ⟨s, e, _⟩ => absurd e (by simp)⟩

/-- Each tuple of elements is given by an assignment. -/
theorem asg_tup {X : Set ZFSet.{u}} {E I A : ZFSet.{u}} (h : ∀ z, z ∈ E ↔ z ∈ X) (hA : Asg I E A) : ∀ {n : ℕ} (_ : ∀ m < n, nz m ∈ I) (v : Fin n → X), ∃ a ∈ A, ∀ i ∈ I, ∀ x ∈ E, rel a i x ↔ tr v i x
  | 0, _, v => by
    obtain ⟨a, ha, k⟩ := hA.2.1
    exact ⟨a, ha, fun i hi x hx => iff_of_false (k i hi x hx) fun ⟨j, _⟩ => j.elim0⟩
  | n+1, hI, v => by
    obtain ⟨a, ha, k⟩ := asg_tup h hA (fun m hm => hI m (hm.trans (Nat.lt_succ_self n))) (Fin.init v)
    obtain ⟨a', ha', k'⟩ := hA.2.2 a ha _ (hI n (Nat.lt_succ_self n)) _ ((h _).mpr (v (Fin.last n)).2)
    refine ⟨a', ha', fun i hi x hx => (k' i hi x hx).trans ?_⟩
    rw [← Fin.snoc_init_self (α := fun _ => X) v, ← tr_snoc, Fin.snoc_init_self]
    exact or_congr Iff.rfl (and_congr_right fun _ => k i hi x hx)

end LogicUnity.CrossRepo.MainCoitPart.Dir.Ale
