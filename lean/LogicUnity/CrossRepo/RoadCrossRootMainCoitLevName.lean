import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevStep
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevIn

/-!
# Names below a closed ordinal denote exactly the sets of the levels

`nam a`: the set with the name a. `Lvl b`: the names below level b denote the elements of `Lev V b`, and the relations between
names defined in the last module are equality, membership and the predicate. `definable`: truth of a code is a definable relation
of the last entries of the tuple. `code`: each formula has a code. `all_levels`: `Lvl b` for all b below D.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open Rel (Lev Def cls In' Tr F Lin st)

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v

instance small_below (D : Ordinal.{u}) (P : Ordinal.{u} → Prop) : Small.{u} {c : Ordinal.{u} // c < D ∧ P c} :=
  small_of_injective (β := Iio D) (f := fun c => ⟨c.1, c.2.1⟩) fun _ _ h =>
    Subtype.ext (congrArg (fun x : Iio D => x.1) h)

variable (N : Set (Set Ordinal.{u})) (D eo : Ordinal.{u})

/-- **The set with the name a.** -/
noncomputable def nam (a : Ordinal.{u}) : ZFSet.{u} :=
  ZFSet.range fun c : {c : Ordinal.{u} // c < D ∧ (pi1 c < pi1 a ∧ In1 (Tru N D eo) a c)} => nam c.1
termination_by pi1 a
decreasing_by exact c.2.2.1

/-- The names below level b. -/
abbrev Nm (b : Ordinal.{u}) : Type (u+1) := {a : Ordinal.{u} // a < D ∧ pi1 a < b}

variable {N D eo}

theorem mem_nam {a : Ordinal.{u}} {z : ZFSet.{u}} :
    z ∈ nam N D eo a ↔ ∃ c, c < D ∧ pi1 c < pi1 a ∧ In1 (Tru N D eo) a c ∧ nam N D eo c = z := by
  rw [nam, ZFSet.mem_range]
  exact ⟨fun ⟨c, e⟩ => ⟨c.1, c.2.1, c.2.2.1, c.2.2.2, e⟩, fun ⟨c, h1, h2, h3, e⟩ => ⟨⟨c, h1, h2, h3⟩, e⟩⟩

variable (N D eo) in
/-- Names and relations between names are right below level b. -/
structure Lvl (b : Ordinal.{u}) : Prop where
  ho : eo < D
  lt : b < D
  eq : ∀ a a' : Nm D b, EqN D (Tru N D eo) a a' ↔ nam N D eo a = nam N D eo a'
  mem : ∀ a a' : Nm D b, MemN D (Tru N D eo) a a' ↔ nam N D eo a ∈ nam N D eo a'
  big : ∀ a : Nm D b, OrdN D eo (Tru N D eo) a ∈ N ∧ OnlyN D eo (Tru N D eo) a ↔ nam N D eo a ∈ cls N
  into : ∀ a : Nm D b, nam N D eo a ∈ Lev (cls N) b
  onto : ∀ y ∈ Lev (cls N) b, ∃ a : Nm D b, nam N D eo a = y

/-! ### Truth of a code is definable -/

section Definable
variable {b : Ordinal.{u}} (L : Lvl N D eo b)
include L

/-- The element with a name. -/
noncomputable def Lvl.el (a : Nm D b) : Lev (cls N) b := ⟨_, L.into a⟩

/-- Relations of names that are definable relations of the sets. -/
def Inv (m : ℕ) (R : (Fin m → Nm D b) → Prop) : Prop :=
  ∃ Q : (Fin m → Lev (cls N) b) → Prop,
    Df (st (fun x y : Lev (cls N) b => x.1 ∈ y.1) fun x => x.1 ∈ cls N) m Q ∧ ∀ a, R a ↔ Q fun i => L.el (a i)

variable {L} {m : ℕ} {R R' : (Fin m → Nm D b) → Prop}

theorem Inv.congr (h : Inv L m R) (e : ∀ a, R' a ↔ R a) : Inv L m R' := by
  obtain ⟨Q, h1, h2⟩ := h; exact ⟨Q, h1, fun a => (e a).trans (h2 a)⟩
theorem Inv.const (p : Prop) : Inv L m fun _ => p := ⟨_, Df.const p, fun _ => Iff.rfl⟩
theorem Inv.imp (h : Inv L m R) (k : Inv L m R') : Inv L m fun a => R a → R' a := by
  obtain ⟨Q, h1, h2⟩ := h
  obtain ⟨Q', h1', h2'⟩ := k
  exact ⟨_, h1.imp h1', fun a => imp_congr (h2 a) (h2' a)⟩
theorem Inv.and (h : Inv L m R) (k : Inv L m R') : Inv L m fun a => R a ∧ R' a := by
  obtain ⟨Q, h1, h2⟩ := h
  obtain ⟨Q', h1', h2'⟩ := k
  exact ⟨_, h1.and h1', fun a => and_congr (h2 a) (h2' a)⟩
theorem Inv.or (h : Inv L m R) (k : Inv L m R') : Inv L m fun a => R a ∨ R' a := by
  obtain ⟨Q, h1, h2⟩ := h
  obtain ⟨Q', h1', h2'⟩ := k
  exact ⟨_, h1.or h1', fun a => or_congr (h2 a) (h2' a)⟩
theorem Inv.all {R : (Fin (m+1) → Nm D b) → Prop} (h : Inv L (m+1) R) :
    Inv L m fun a => ∀ x : Nm D b, R (Fin.snoc a x) := by
  obtain ⟨Q, h1, h2⟩ := h
  refine ⟨fun v => ∀ x, Q (Fin.snoc v x), Df.all (Q := fun v x => Q (Fin.snoc v x))
    (h1.congr fun v => by rw [Fin.snoc_init_self]), fun a => ?_⟩
  have e (x : Nm D b) : (fun i => L.el ((Fin.snoc a x : Fin (m+1) → Nm D b) i)) =
      (Fin.snoc (fun i => L.el (a i)) (L.el x) : Fin (m+1) → Lev (cls N) b) := by
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
  constructor
  · rintro k ⟨y, hy⟩
    obtain ⟨x, rfl⟩ := L.onto y hy
    have := (h2 _).mp (k x)
    rw [e] at this; exact this
  · intro k x
    rw [h2, e]; exact k _

/-- Shapes of tuples: a constant with some entries added. -/
inductive Shape (D b : Ordinal.{u}) (m : ℕ) : ((Fin m → Nm D b) → Ordinal.{u}) → Prop
  | const (c : Ordinal.{u}) (h : c < D) : Shape D b m fun _ => c
  | app {W : (Fin m → Nm D b) → Ordinal.{u}} (h : Shape D b m W) (i : Fin m) : Shape D b m fun a => pr (W a) (a i).1

omit L in
theorem Shape.lt (hc : Closed D) {W : (Fin m → Nm D b) → Ordinal.{u}} (h : Shape D b m W) (a : Fin m → Nm D b) :
    W a < D := by
  induction h with
  | const c h => exact h
  | app h i ih => exact hc.pr ih (a i).2.1

omit L in
theorem Shape.pi1 {W : (Fin m → Nm D b) → Ordinal.{u}} (h : Shape D b m W) : Shape D b m fun a => pi1 (W a) := by
  cases h with
  | const c h => exact .const _ (pi1_bd h)
  | app h i => simpa only [pi1_pr] using h

omit L in
theorem Shape.init {W : (Fin m → Nm D b) → Ordinal.{u}} (h : Shape D b m W) :
    Shape D b (m+1) fun a => W (Fin.init a) := by
  induction h with
  | const c h => exact .const c h
  | app h i ih => exact .app ih i.castSucc

/-- An entry: a variable or a constant. -/
def Entry (D b : Ordinal.{u}) (m : ℕ) (f : (Fin m → Nm D b) → Ordinal.{u}) : Prop :=
  (∃ i, ∀ a, f a = (a i).1) ∨ ∃ c < D, ∀ a, f a = c

omit L in
theorem Shape.entry {W : (Fin m → Nm D b) → Ordinal.{u}} (h : Shape D b m W) : Entry D b m fun a => pi2 (W a) := by
  cases h with
  | const c h => exact .inr ⟨_, pi2_bd h, fun _ => rfl⟩
  | app h i => exact .inl ⟨i, fun a => pi2_pr _ _⟩

omit L in
/-- pr of a shape and an entry. -/
theorem Shape.drop {W : (Fin m → Nm D b) → Ordinal.{u}} (hc : Closed D) (h : Shape D b m W) :
    Shape D b m fun a => pr (MainCoitPart.pi1 (MainCoitPart.pi1 (W a))) (pi2 (W a)) := by
  cases h with
  | const c h => exact .const _ (hc.pr (pi1_bd (pi1_bd h)) (pi2_bd h))
  | app h i => simpa only [pi1_pr, pi2_pr] using .app h.pi1 i

variable {f g : (Fin m → Nm D b) → Ordinal.{u}}

theorem Inv.atom1 {P : Ordinal.{u} → Prop} {Q : Lev (cls N) b → Prop}
    (hQ : Df (st (fun x y : Lev (cls N) b => x.1 ∈ y.1) fun x => x.1 ∈ cls N) 1 fun v => Q (v 0))
    (e : ∀ x : Nm D b, P x.1 ↔ Q (L.el x)) (hf : Entry D b m f) : Inv L m fun a => pi1 (f a) < b ∧ P (f a) := by
  rcases hf with ⟨i, hi⟩ | ⟨c, hc, hi⟩
  · refine ⟨_, hQ.rename fun _ => i, fun a => ?_⟩
    beta_reduce; rw [hi]; exact (and_iff_right (a i).2.2).trans (e _)
  · exact (Inv.const (pi1 c < b ∧ P c)).congr fun a => by rw [hi]

theorem Inv.atom2 {P : Ordinal.{u} → Ordinal.{u} → Prop} {Q : Lev (cls N) b → Lev (cls N) b → Prop}
    (hQ : Df (st (fun x y : Lev (cls N) b => x.1 ∈ y.1) fun x => x.1 ∈ cls N) 2 fun v => Q (v 0) (v 1))
    (e : ∀ x y : Nm D b, P x.1 y.1 ↔ Q (L.el x) (L.el y)) (hf : Entry D b m f) (hg : Entry D b m g) :
    Inv L m fun a => pi1 (f a) < b ∧ pi1 (g a) < b ∧ P (f a) (g a) := by
  rcases hf with ⟨i, hi⟩ | ⟨c, hc, hi⟩ <;> rcases hg with ⟨j, hj⟩ | ⟨c', hc', hj⟩
  · refine ⟨_, hQ.rename ![i, j], fun a => ?_⟩
    beta_reduce; rw [hi, hj, and_iff_right (a i).2.2, and_iff_right (a j).2.2]; exact e _ _
  · by_cases l : pi1 c' < b
    · refine ⟨_, (hQ.rename ![i.castSucc, Fin.last m]).fix (L.el ⟨c', hc', l⟩), fun a => ?_⟩
      beta_reduce; rw [hi, hj, and_iff_right (a i).2.2, and_iff_right l]
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.snoc_castSucc, Fin.snoc_last]
      exact e _ ⟨c', hc', l⟩
    · exact (Inv.const False).congr fun a => by rw [hj]; simp [l]
  · by_cases l : pi1 c < b
    · refine ⟨_, (hQ.rename ![Fin.last m, j.castSucc]).fix (L.el ⟨c, hc, l⟩), fun a => ?_⟩
      beta_reduce; rw [hi, hj, and_iff_right (a j).2.2, and_iff_right l]
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.snoc_castSucc, Fin.snoc_last]
      exact e ⟨c, hc, l⟩ _
    · exact (Inv.const False).congr fun a => by rw [hi]; simp [l]
  · exact (Inv.const (pi1 c < b ∧ pi1 c' < b ∧ P c c')).congr fun a => by rw [hi, hj]

omit L in
theorem no_code (e w : Ordinal.{u}) (hl : ¬ Lim e) : ¬ Tru N D eo b e w := by
  rw [Tru, Val_eq, mem_setOf_eq, step, mem_setOf_eq, pi2_pr]
  have : pi2 e = 0 := by rw [pi2, if_neg hl]
  rintro ⟨-, h⟩
  rcases h with h | h | h | h | h | h | h | h <;> · have := this.symm.trans h.1; norm_num at this

variable (L) in
/-- **Truth of a code is a definable relation of the entries.** -/
theorem definable (hc : Closed D) : ∀ e, e < D → ∀ (m : ℕ) (W : (Fin m → Nm D b) → Ordinal.{u}), Shape D b m W →
    Inv L m fun a => Tru N D eo b e (W a) := by
  intro e
  induction e using WellFoundedLT.induction with
  | ind e ih =>
    intro he m W hW
    by_cases hl : Lim e
    swap
    · exact (Inv.const False).congr fun a => iff_false_intro (no_code e _ hl)
    refine Inv.congr ?_ fun a => tru_iff hc L.ho L.lt he hl (hW.lt hc a)
    have e2 : pi1 (pi1 e) < e := (pi1_le _).trans_lt (pi1_lt hl)
    have e3 : pi2 (pi1 e) < e := (pi2_le _).trans_lt (pi1_lt hl)
    have rec1 {k : ℕ} {W : (Fin k → Nm D b) → Ordinal.{u}} (h : Shape D b k W) := ih _ e2 (e2.trans he) k W h
    have rec2 {k : ℕ} {W : (Fin k → Nm D b) → Ordinal.{u}} (h : Shape D b k W) := ih _ e3 (e3.trans he) k W h
    have E1 := hW.pi1.entry
    have E2 := hW.entry
    have dm : Df (st (fun x y : Lev (cls N) b => x.1 ∈ y.1) fun x => x.1 ∈ cls N) 2 fun v => (v 0).1 ∈ (v 1).1 :=
      (Df.of (Rel.mem' (0 : Fin 2) 1)).congr fun _ => Iff.rfl
    have dm' : Df (st (fun x y : Lev (cls N) b => x.1 ∈ y.1) fun x => x.1 ∈ cls N) 2 fun v => (v 1).1 ∈ (v 0).1 :=
      (Df.of (Rel.mem' (1 : Fin 2) 0)).congr fun _ => Iff.rfl
    have db : Df (st (fun x y : Lev (cls N) b => x.1 ∈ y.1) fun x => x.1 ∈ cls N) 1 fun v => (v 0).1 ∈ cls N :=
      (Df.of (Rel.big' (0 : Fin 1))).congr fun _ => Iff.rfl
    refine (Inv.const _).and ?_ |>.or (((Inv.const _).and ?_).or (((Inv.const _).and ?_).or (((Inv.const _).and ?_).or
      (((Inv.const _).and ?_).or (((Inv.const _).and ?_).or (((Inv.const _).and ?_).or ((Inv.const _).and ?_)))))))
    · exact Inv.atom2 (P := fun x y => MemN D (Tru N D eo) x y) (Q := fun x y => x.1 ∈ y.1) dm (fun x y => L.mem x y) E1 E2
    · exact Inv.atom2 (P := fun x y => MemN D (Tru N D eo) y x) (Q := fun x y => y.1 ∈ x.1) dm' (fun x y => L.mem y x) E1 E2
    · exact Inv.atom2 (P := fun x y => EqN D (Tru N D eo) x y) (Q := fun x y => x = y) (Df.eq 0 1)
        (fun x y => (L.eq x y).trans (Subtype.ext_iff (a1 := L.el x) (a2 := L.el y)).symm) E1 E2
    · exact Inv.atom1 (P := fun x => OrdN D eo (Tru N D eo) x ∈ N ∧ OnlyN D eo (Tru N D eo) x) (Q := fun x => x.1 ∈ cls N) db (fun x => L.big x) E2
    · exact (rec1 hW).imp (rec2 hW)
    · refine (Inv.all (rec1 (hW.init.app (Fin.last m)))).congr fun a => ?_
      simp only [Fin.init_snoc, Fin.snoc_last]
      exact ⟨fun k x => k x.1 x.2.1 x.2.2, fun k x h1 h2 => k ⟨x, h1, h2⟩⟩
    · exact rec1 hW.pi1
    · exact rec1 (hW.drop hc)

end Definable

/-! ### Codes of formulas -/

section Codes
variable (hc : Closed D)

/-- The tuple of some names. -/
noncomputable def tpl {b : Ordinal.{u}} : ∀ {m : ℕ}, (Fin m → Nm D b) → Ordinal.{u}
  | 0, _ => 0
  | _+1, a => pr (tpl (Fin.init a)) (a (Fin.last _)).1

include hc

theorem tpl_shape {b : Ordinal.{u}} : ∀ m : ℕ, Shape D b m tpl
  | 0 => .const 0 hc.zero
  | m+1 => ((tpl_shape m).init).app (Fin.last m)

theorem tpl_lt {b : Ordinal.{u}} {m : ℕ} (a : Fin m → Nm D b) : tpl a < D := (tpl_shape hc m).lt hc a

theorem tru_cd {b e1 e2 w : Ordinal.{u}} (ho : eo < D) (hb : b < D) (h1 : e1 < D) (h2 : e2 < D) (hw : w < D) (k : ℕ) :
    Tru N D eo b (cd k e1 e2) w ↔ Clause N D eo (Tru N D eo) b (cd k e1 e2) w :=
  tru_iff hc ho hb (cd_lt hc k h1 h2) (lim_pr _ _) hw

theorem tru_imp {b e1 e2 w : Ordinal.{u}} (ho : eo < D) (hb : b < D) (h1 : e1 < D) (h2 : e2 < D) (hw : w < D) :
    Tru N D eo b (cd 5 e1 e2) w ↔ (Tru N D eo b e1 w → Tru N D eo b e2 w) := by
  rw [tru_cd hc ho hb h1 h2 hw]; simp [Clause, cd]
theorem tru_all {b e1 w : Ordinal.{u}} (ho : eo < D) (hb : b < D) (h1 : e1 < D) (hw : w < D) :
    Tru N D eo b (cd 6 e1 0) w ↔ ∀ a : Nm D b, Tru N D eo b e1 (pr w a) := by
  rw [tru_cd hc ho hb h1 hc.zero hw]; simp [Clause, cd]
theorem tru_pop {b e1 w : Ordinal.{u}} (ho : eo < D) (hb : b < D) (h1 : e1 < D) (hw : w < D) :
    Tru N D eo b (cd 7 e1 0) w ↔ Tru N D eo b e1 (pi1 w) := by
  rw [tru_cd hc ho hb h1 hc.zero hw]; simp [Clause, cd]
theorem tru_drop {b e1 w : Ordinal.{u}} (ho : eo < D) (hb : b < D) (h1 : e1 < D) (hw : w < D) :
    Tru N D eo b (cd 8 e1 0) w ↔ Tru N D eo b e1 (pr (pi1 (pi1 w)) (pi2 w)) := by
  rw [tru_cd hc ho hb h1 hc.zero hw]; simp [Clause, cd]
theorem tru_bot {b w : Ordinal.{u}} (ho : eo < D) (hb : b < D) (hw : w < D) : ¬ Tru N D eo b (cd 0 0 0) w := by
  rw [tru_cd hc ho hb hc.zero hc.zero hw]; simp [Clause, cd]

/-- The three relations of two names. -/
def Bin (N : Set (Set Ordinal.{u})) (D eo : Ordinal.{u}) : Fin 3 → Ordinal.{u} → Ordinal.{u} → Prop
  | 0, x, y => nam N D eo x ∈ nam N D eo y
  | 1, x, y => nam N D eo y ∈ nam N D eo x
  | 2, x, y => nam N D eo x = nam N D eo y

theorem tru_bin {b : Ordinal.{u}} (L : Lvl N D eo b) (k : Fin 3) {w : Ordinal.{u}} (hw : w < D) (x y : Nm D b) :
    Tru N D eo b (cd (k.1+1) 0 0) (pr (pr w x) y) ↔ Bin N D eo k x y := by
  rw [tru_cd hc L.ho L.lt hc.zero hc.zero (hc.pr (hc.pr hw x.2.1) y.2.1)]
  have m1 := L.mem x y
  have m2 := L.mem y x
  have m3 := L.eq x y
  match k with
  | 0 => simp [Clause, cd, x.2.2, y.2.2, m1, Bin]
  | 1 => simp [Clause, cd, x.2.2, y.2.2, m2, Bin]
  | 2 => simp [Clause, cd, x.2.2, y.2.2, m3, Bin]

theorem tru_big {b : Ordinal.{u}} (L : Lvl N D eo b) {w : Ordinal.{u}} (hw : w < D) (y : Nm D b) :
    Tru N D eo b (cd 4 0 0) (pr w y) ↔ nam N D eo y ∈ cls N := by
  rw [tru_cd hc L.ho L.lt hc.zero hc.zero (hc.pr hw y.2.1)]
  simp [Clause, cd, y.2.2, L.big y]

theorem code_last (k : Fin 3) : ∀ (m : ℕ) (i : Fin m), ∃ e < D, ∀ (eo b : Ordinal.{u}), Lvl N D eo b →
    ∀ (a : Fin m → Nm D b) (x : Nm D b), Tru N D eo b e (pr (tpl a) x) ↔ Bin N D eo k (a i) x
  | 0, i => i.elim0
  | m+1, i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact ⟨_, cd_lt hc (k.1+1) hc.zero hc.zero, fun eo b L a x => tru_bin hc L k (tpl_lt hc _) _ _⟩
    · obtain ⟨e, he, h⟩ := code_last k m i
      refine ⟨_, cd_lt hc 8 he hc.zero, fun eo b L a x => ?_⟩
      rw [tru_drop hc L.ho L.lt he (hc.pr (tpl_lt hc a) x.2.1), tpl, pi1_pr, pi1_pr, pi2_pr, h eo b L]
      exact Iff.rfl

theorem code_two (k : Fin 3) : ∀ (m : ℕ) (i j : Fin m), i < j → ∃ e < D, ∀ (eo b : Ordinal.{u}), Lvl N D eo b →
    ∀ a : Fin m → Nm D b, Tru N D eo b e (tpl a) ↔ Bin N D eo k (a i) (a j)
  | 0, i, _, _ => i.elim0
  | m+1, i, j, l => by
    obtain ⟨i, rfl⟩ : ∃ i' : Fin m, i = i'.castSucc := ⟨i.castPred (ne_of_lt (l.trans_le (Fin.le_last j))), by simp⟩
    induction j using Fin.lastCases with
    | last =>
      obtain ⟨e, he, h⟩ := code_last (N := N) hc k m i
      exact ⟨e, he, fun eo b L a => h eo b L (Fin.init a) _⟩
    | cast j =>
      obtain ⟨e, he, h⟩ := code_two k m i j (by simpa using l)
      refine ⟨_, cd_lt hc 7 he hc.zero, fun eo b L a => ?_⟩
      rw [tru_pop hc L.ho L.lt he (tpl_lt hc a), tpl, pi1_pr, h eo b L]
      exact Iff.rfl

theorem code_big : ∀ (m : ℕ) (i : Fin m), ∃ e < D, ∀ (eo b : Ordinal.{u}), Lvl N D eo b →
    ∀ a : Fin m → Nm D b, Tru N D eo b e (tpl a) ↔ nam N D eo (a i) ∈ cls N
  | 0, i => i.elim0
  | m+1, i => by
    refine Fin.lastCases ?_ (fun i => ?_) i
    · exact ⟨_, cd_lt hc 4 hc.zero hc.zero, fun eo b L a => tru_big hc L (tpl_lt hc _) _⟩
    · obtain ⟨e, he, h⟩ := code_big m i
      refine ⟨_, cd_lt hc 7 he hc.zero, fun eo b L a => ?_⟩
      rw [tru_pop hc L.ho L.lt he (tpl_lt hc a), tpl, pi1_pr, h eo b L]
      exact Iff.rfl

/-- **Each formula has a code**, the same for all levels. -/
theorem code' : ∀ (m : ℕ) (φ : F m), ∃ e < D, ∀ (eo b : Ordinal.{u}) (L : Lvl N D eo b) (a : Fin m → Nm D b),
    Tru N D eo b e (tpl a) ↔ In' (cls N) (Lev (cls N) b) φ fun i => L.el (a i) := by
  have bot (m : ℕ) : ∃ e < D, ∀ (eo b : Ordinal.{u}) (L : Lvl N D eo b) (a : Fin m → Nm D b),
      Tru N D eo b e (tpl a) ↔ False :=
    ⟨_, cd_lt hc 0 hc.zero hc.zero, fun eo b L a => iff_false_intro (tru_bot hc L.ho L.lt (tpl_lt hc a))⟩
  refine Rel.formula_ind bot ?_ ?_ ?_ ?_ ?_
  · intro m i j
    rcases lt_trichotomy i j with l | rfl | l
    · obtain ⟨e, he, h⟩ := code_two (N := N) hc 2 m i j l
      exact ⟨e, he, fun eo b L a => (h eo b L a).trans (Subtype.ext_iff (a1 := L.el (a i)) (a2 := L.el (a j))).symm⟩
    · obtain ⟨e, he, h⟩ := bot m
      refine ⟨_, cd_lt hc 5 he he, fun eo b L a => ?_⟩
      rw [tru_imp hc L.ho L.lt he he (tpl_lt hc a)]
      exact iff_of_true id rfl
    · obtain ⟨e, he, h⟩ := code_two (N := N) hc 2 m j i l
      exact ⟨e, he, fun eo b L a => (h eo b L a).trans
        (eq_comm.trans (Subtype.ext_iff (a1 := L.el (a i)) (a2 := L.el (a j))).symm)⟩
  · intro m i j
    rcases lt_trichotomy i j with l | rfl | l
    · obtain ⟨e, he, h⟩ := code_two (N := N) hc 0 m i j l
      exact ⟨e, he, fun eo b L a => h eo b L a⟩
    · obtain ⟨e, he, h⟩ := bot m
      exact ⟨e, he, fun eo b L a => (h eo b L a).trans (iff_of_false id (ZFSet.mem_irrefl _))⟩
    · obtain ⟨e, he, h⟩ := code_two (N := N) hc 1 m j i l
      exact ⟨e, he, fun eo b L a => h eo b L a⟩
  · intro m i
    obtain ⟨e, he, h⟩ := code_big (N := N) hc m i
    exact ⟨e, he, fun eo b L a => h eo b L a⟩
  · rintro m φ ψ ⟨e, he, h⟩ ⟨e', he', h'⟩
    refine ⟨_, cd_lt hc 5 he he', fun eo b L a => ?_⟩
    rw [tru_imp hc L.ho L.lt he he' (tpl_lt hc a), h eo b L, h' eo b L]
    exact Iff.rfl
  · rintro m φ ⟨e, he, h⟩
    refine ⟨_, cd_lt hc 6 he hc.zero, fun eo b L a => ?_⟩
    rw [tru_all hc L.ho L.lt he (tpl_lt hc a)]
    have key (x : Nm D b) : Tru N D eo b e (pr (tpl a) x) ↔ In' (cls N) (Lev (cls N) b) φ
        (Fin.snoc (fun i => L.el (a i)) (L.el x)) := by
      have := h eo b L (Fin.snoc a x)
      simp only [tpl, Fin.init_snoc, Fin.snoc_last] at this
      rw [this]
      refine iff_of_eq (congrArg _ ?_)
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
    constructor
    · rintro k ⟨y, hy⟩
      obtain ⟨x, rfl⟩ := L.onto y hy
      exact (key x).mp (k x)
    · exact fun k x => (key x).mpr (k _)

end Codes

/-! ### All levels -/

section Levels
variable (hc : Closed D)

variable (N D eo) in
/-- The code eo says "is an ordinal". -/
def Eo : Prop := ∀ b, Lvl N D eo b → ∀ a : Fin 1 → Nm D b,
  Tru N D eo b eo (tpl a) ↔ (nam N D eo (a 0)).IsOrdinal

include hc

theorem exists_eo : ∃ eo < D, Eo N D eo := by
  obtain ⟨e, he, h⟩ := code' (N := N) hc 1 (Rel.ordF 0)
  exact ⟨e, he, fun b L a => (h e b L a).trans (Rel.tr_ordF (Rel.lev_transitive b) _ _)⟩

variable {b : Ordinal.{u}}

/-- Truth depends on the set only, not on its name. -/
theorem Lvl.inv (L : Lvl N D eo b) {e p : Ordinal.{u}} (he : e < D) (hp : p < D) {x y : Nm D b}
    (h : nam N D eo x = nam N D eo y) : Tru N D eo b e (pr p x) ↔ Tru N D eo b e (pr p y) := by
  obtain ⟨Q, -, k⟩ := definable L hc e he 1 _ ((Shape.const p hp).app 0)
  have := k fun _ => x
  have k2 := k fun _ => y
  have e : L.el x = L.el y := Subtype.ext h
  simp only [e] at this k2
  exact this.trans k2.symm

theorem Lvl.in1 (L : Lvl N D eo b) {a : Ordinal.{u}} (ha : a < D) (h : pi1 a = b) (x : Nm D b) :
    In1 (Tru N D eo) a x ↔ nam N D eo x ∈ nam N D eo a := by
  subst h
  rw [mem_nam]
  constructor
  · exact fun k => ⟨x, x.2.1, x.2.2, k, rfl⟩
  · rintro ⟨c, h1, h2, h3, e⟩
    exact (L.inv hc (pi1_bd (pi2_bd ha)) (pi2_bd (pi2_bd ha)) (x := x) (y := ⟨c, h1, h2⟩) e.symm).mpr h3

/-- **The names of level b denote the definable subsets.** -/
theorem Lvl.def_iff (L : Lvl N D eo b) (y : ZFSet.{u}) :
    y ∈ Def (cls N) (Lev (cls N) b) ↔ ∃ a, a < D ∧ pi1 a = b ∧ nam N D eo a = y := by
  constructor
  · rintro ⟨n, φ, p, h⟩
    choose q hq using fun i => L.onto _ (p i).2
    obtain ⟨e, he, k⟩ := code' (N := N) hc (n+1) φ
    refine ⟨pr b (pr e (tpl q)), hc.pr L.lt (hc.pr he (tpl_lt hc q)), pi1_pr _ _, ?_⟩
    ext z
    rw [mem_nam, h]
    have key (x : Nm D b) : In1 (Tru N D eo) (pr b (pr e (tpl q))) x ↔
        In' (cls N) (Lev (cls N) b) φ (Fin.snoc p (L.el x)) := by
      have := k eo b L (Fin.snoc q x)
      simp only [tpl, Fin.init_snoc, Fin.snoc_last] at this
      simp only [In1, pi1_pr, pi2_pr]
      rw [this]
      refine iff_of_eq (congrArg _ ?_)
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · simp
      · simp only [Fin.snoc_castSucc]; exact Subtype.ext (hq i)
    rw [pi1_pr]
    constructor
    · rintro ⟨c, h1, h2, h3, rfl⟩
      exact ⟨L.into ⟨c, h1, h2⟩, (key ⟨c, h1, h2⟩).mp h3⟩
    · rintro ⟨hz, h3⟩
      obtain ⟨x, rfl⟩ := L.onto z hz
      exact ⟨x, x.2.1, x.2.2, (key x).mpr h3, rfl⟩
  · rintro ⟨a, ha, rfl, rfl⟩
    obtain ⟨Q, ⟨n, χ, p, hχ⟩, k⟩ := definable L hc _ (pi1_bd (pi2_bd ha)) 1 _
      ((Shape.const _ (pi2_bd (pi2_bd ha))).app 0)
    refine ⟨n, χ, p, fun z => ?_⟩
    have key (x : Nm D (pi1 a)) : In1 (Tru N D eo) a x ↔
        In' (cls N) (Lev (cls N) (pi1 a)) χ (Fin.snoc p (L.el x)) := by
      refine (k fun _ => x).trans ((hχ _).trans (iff_of_eq (congrArg _ ?_)))
      funext i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · rw [Fin.snoc_last]; exact Fin.append_right p _ (0 : Fin 1)
      · rw [Fin.snoc_castSucc]; exact Fin.append_left p _ i
    rw [mem_nam]
    constructor
    · rintro ⟨c, h1, h2, h3, rfl⟩
      exact ⟨L.into ⟨c, h1, h2⟩, (key ⟨c, h1, h2⟩).mp h3⟩
    · rintro ⟨hz, h3⟩
      obtain ⟨x, rfl⟩ := L.onto z hz
      exact ⟨x, x.2.1, x.2.2, (key x).mpr h3, rfl⟩

theorem Lvl.memC (L : Lvl N D eo b) (x : Nm D b) {a : Ordinal.{u}} (ha : a < D) (h : pi1 a ≤ b) :
    MemC (Tru N D eo) b x a ↔ nam N D eo x ∈ nam N D eo a := by
  rcases h.lt_or_eq with l | e
  · simp only [MemC, l.ne, false_and, false_or, l, true_and]
    have c1 : cd (((0 : Fin 3) : ℕ)+1) 0 0 < D := cd_lt hc _ hc.zero hc.zero
    have w := hc.pr (hc.pr hc.zero x.2.1) ha
    rw [tru_iff hc L.ho L.lt (hc.pr hc.zero (one_bd hc)) (lim_pr _ _) w]
    have := L.mem x ⟨a, ha, l⟩
    simp [Clause, x.2.2, l, this]
  · simp only [MemC, e, true_and, lt_irrefl, false_and, or_false]
    exact L.in1 hc ha e x

/-- The names of the ordinals. -/
theorem Lvl.nm_eq (L : Lvl N D eo b) (hE : Eo N D eo) : nam N D eo (nm eo b) = b.toZFSet := by
  ext z
  rw [mem_nam, Ordinal.mem_toZFSet_iff, nm, pi1_pr]
  have key (x : Nm D b) : In1 (Tru N D eo) (pr b (pr eo 0)) x ↔ (nam N D eo x).IsOrdinal := by
    have := hE b L fun _ => x
    simp only [tpl] at this
    simpa only [In1, pi1_pr, pi2_pr] using this
  constructor
  · rintro ⟨c, h1, h2, h3, rfl⟩
    have o := (key ⟨c, h1, h2⟩).mp h3
    exact ⟨_, Rel.rank_lt (L.into ⟨c, h1, h2⟩), o.toZFSet_rank_eq⟩
  · rintro ⟨o, ho, rfl⟩
    obtain ⟨x, hx⟩ := L.onto _ ((Rel.ord_mem _ _).mpr ho)
    exact ⟨x, x.2.1, x.2.2, (key x).mpr (hx ▸ ZFSet.isOrdinal_toZFSet o), hx⟩

/-- The ordinals in a set, from its name. -/
theorem ordN_eq (he : eo < D) (hE : Eo N D eo) (a : Nm D b) (ih : ∀ m < b, Lvl N D eo m) :
    OrdN D eo (Tru N D eo) a = {o | o.toZFSet ∈ nam N D eo a} := by
  have L := ih _ a.2.2
  ext o
  constructor
  · rintro ⟨h1, h2, h3⟩
    have := (L.in1 hc a.2.1 rfl ⟨nm eo o, hc.pr h1 (hc.pr he hc.zero), by rw [nm, pi1_pr]; exact h2⟩).mp h3
    rwa [(ih o (h2.trans a.2.2)).nm_eq hc hE] at this
  · intro h
    have h2 : o < pi1 a.1 := by
      obtain ⟨c, h1, h2, -, e⟩ := mem_nam.mp (show o.toZFSet ∈ nam N D eo a from h)
      rw [← Rel.ord_mem (V := cls N), ← e]
      exact L.into ⟨c, h1, h2⟩
    have h1 := h2.trans (pi1_bd a.2.1)
    refine ⟨h1, h2, (L.in1 hc a.2.1 rfl ⟨nm eo o, hc.pr h1 (hc.pr he hc.zero), by rw [nm, pi1_pr]; exact h2⟩).mpr ?_⟩
    rw [(ih o (h2.trans a.2.2)).nm_eq hc hE]
    exact h

/-- **All levels below D are named.** -/
theorem all_levels (he : eo < D) (hE : Eo N D eo) : ∀ b < D, Lvl N D eo b := by
  intro b
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    intro hb
    have ih := fun m (hm : m < b) => ih m hm (hm.trans hb)
    have eqn (a a' : Nm D b) : EqN D (Tru N D eo) a a' ↔ nam N D eo a = nam N D eo a' := by
      have L := ih _ (max_lt a.2.2 a'.2.2)
      constructor
      · intro k
        ext z
        constructor
        · intro hz
          obtain ⟨c, h1, h2, -, rfl⟩ := mem_nam.mp hz
          have h2 := h2.trans_le (le_max_left _ (pi1 a'.1))
          exact (L.memC hc ⟨c, h1, h2⟩ a'.2.1 (le_max_right _ _)).mp ((k c h1 h2).mp
            ((L.memC hc ⟨c, h1, h2⟩ a.2.1 (le_max_left _ _)).mpr hz))
        · intro hz
          obtain ⟨c, h1, h2, -, rfl⟩ := mem_nam.mp hz
          have h2 := h2.trans_le (le_max_right (pi1 a.1) _)
          exact (L.memC hc ⟨c, h1, h2⟩ a.2.1 (le_max_left _ _)).mp ((k c h1 h2).mpr
            ((L.memC hc ⟨c, h1, h2⟩ a'.2.1 (le_max_right _ _)).mpr hz))
      · intro e c h1 h2
        rw [L.memC hc ⟨c, h1, h2⟩ a.2.1 (le_max_left _ _), L.memC hc ⟨c, h1, h2⟩ a'.2.1 (le_max_right _ _), e]
    refine ⟨he, hb, eqn, fun a a' => ?_, fun a => ?_, fun a => ?_, fun y hy => ?_⟩
    · rw [mem_nam]
      refine exists_congr fun c => and_congr_right fun h1 => and_congr_right fun h2 => and_congr_right fun _ => ?_
      exact (eqn a ⟨c, h1, h2.trans a'.2.2⟩).trans eq_comm
    · rw [ordN_eq hc he hE a ih]
      refine and_congr Iff.rfl ?_
      have nmb (o : Ordinal.{u}) (ho : o < pi1 a.1) : nm eo o < D ∧ pi1 (nm eo o) < b :=
        ⟨hc.pr (ho.trans (pi1_bd a.2.1)) (hc.pr he hc.zero), by rw [nm, pi1_pr]; exact ho.trans a.2.2⟩
      constructor
      · intro k z hz
        obtain ⟨c, h1, h2, h3, rfl⟩ := mem_nam.mp hz
        obtain ⟨o, ho, e⟩ := k c h1 h2 h3
        refine ⟨o, ?_⟩
        rw [← (ih o (ho.trans a.2.2)).nm_eq hc hE]
        exact ((eqn ⟨c, h1, h2.trans a.2.2⟩ ⟨_, nmb o ho⟩).mp e).symm
      · intro k c h1 h2 h3
        obtain ⟨o, e⟩ := k _ (mem_nam.mpr ⟨c, h1, h2, h3, rfl⟩)
        have ho : o < pi1 a.1 := by
          rw [← Rel.ord_mem (V := cls N), e]
          exact (ih _ a.2.2).into ⟨c, h1, h2⟩
        refine ⟨o, ho, (eqn ⟨c, h1, h2.trans a.2.2⟩ ⟨_, nmb o ho⟩).mpr ?_⟩
        rw [(ih o (ho.trans a.2.2)).nm_eq hc hE]
        exact e.symm
    · exact Rel.mem_lev.mpr ⟨_, a.2.2, ((ih _ a.2.2).def_iff hc _).mpr ⟨a.1, a.2.1, rfl, rfl⟩⟩
    · obtain ⟨m, hm, h⟩ := Rel.mem_lev.mp hy
      obtain ⟨a, h1, rfl, h3⟩ := ((ih m hm).def_iff hc _).mp h
      exact ⟨⟨a, h1, hm⟩, h3⟩

end Levels
end LogicUnity.CrossRepo.MainCoitPart
