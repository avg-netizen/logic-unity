import LogicUnity.CrossRepo.RoadWeakBaseGtsTrm
import LogicUnity.CrossRepo.RoadWeakBaseGtzRed

/-!
# WEAK BASE, the system S with set variables: which numbers are formulas, and their values, in every model of RCA₀

* **`Fm k j A`: A is a formula of S** with bound number variables below k and bound set variables below j. Its clauses: `w_Eq` to `w_Es`, `sw_fX`, `sw_bX`, `sw_Cm`. The terms are those of PAT (`Tm`).
  **Set terms**: in t ∈ X and t ∉ X, X is a free or bound set variable or {x : A}. **A may be exactly a formula of S with `sh A = 0`, that is, without quantifiers over sets**, also in the set terms inside A; it may contain
  free variables of both sorts and variables that are bound outside.
* `Cl k j A`: the same for evaluated formulas: numbers as constants, no free variables, each closed term replaced by its value. `Vs B`: B is a value for a set variable: {x : A} with A evaluated, `sh A = 0`, without variables but x.
* `ev ρ x`: **x under the assignment ρ**. ρ gives numbers to number variables and values to set variables; `nrm`: an entry for a set variable that is not a value counts as {x : 0 ≠ 0}. So each number is an assignment.
* `cl_rep`: an evaluated formula without loose variables does not change when something is put for a variable; so the values do not change (`vs_rep`). `cl_inst`: a number for a loose variable.
* **`ev_ins`**: to put a term for a variable and then to take values is to put the value; for both sorts. **`ev_upd`**: the value of a variable that does not occur does not matter. `ev_ng`, `sh_ev`, `cl_ev`.
* The rank `fr` is NOT kept by `ev`: the value of a set variable can have any rank.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Relations by recursion with two counts -/

theorem sig_ap4 {P : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (k : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => P (v 0) (v 1) (v 2) (v 3)) {a b c d : (Fin m → 𝔐.N) → 𝔐.N} (ha : Fn a) (hb : Fn b) (hc : Fn c) (hd : Fn d) :
    Sig0 𝔐 fun v => P (a v) (b v) (c v) (d v) := k.fn (σ := ![a, b, c, d]) (by intro i; fin_cases i; exacts [ha, hb, hc, hd])
open Classical in
theorem rel_ex2 {T : 𝔐.N → 𝔐.N → 𝔐.N → 𝔐.N → Prop} (hT : Sig0 𝔐 fun v : Fin 4 → 𝔐.N => T (v 0) (v 1) (v 2) (v 3)) :
    ∃ R : 𝔐.N → 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) ∧
      ∀ k j x, ∃ s, (R k j x ↔ T k j x s) ∧ ∀ k' j' x', k' ≤ k + 1 → j' ≤ j + 1 → x' < x → (ent s (pair (pair k' j') x') = 1 ↔ R k' j' x') := by
  obtain ⟨F, hF, e⟩ := Gtz.rec_call (𝔐 := 𝔐) (H := fun p x s => if T (fst p) (snd p) x s then 1 else 0) (B := fun p _ => pair (fst p + 1) (snd p + 1)) (.ite (sig_ap4 hT (by rdd) (by rdd) (.var 1) (.var 2)) (.const _) (.const _)) (by rdd)
  refine ⟨fun k j x => F (pair k j) x = 1, by rdd [hF.app2], fun k j x => ?_⟩
  obtain ⟨s, h, val⟩ := e (pair k j) x
  refine ⟨s, ?_, fun k' j' x' l l' l'' => by rw [val _ _ (by rw [fst_pair, snd_pair]; exact pair_mono l l') l'']⟩
  beta_reduce; rw [h, fst_pair, snd_pair]; split_ifs with c
  · exact iff_of_true rfl c
  · exact iff_of_false one_ne.symm c

/-! ### Terms -/

theorem ct_ex : ∃ R : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) ∧ ∀ k t, R k t ↔
    t = cst (p1 t) ∨ (t = bv (p1 t) ∧ p1 t < k) ∨ (t = Sc (p1 t) ∧ t = Gtz.mk (L 3) (p1 t) 0 ∧ R k (p1 t)) ∨
    (((t = Ad (p1 t) (p2 t) ∧ t = Gtz.mk (L 4) (p1 t) (p2 t)) ∨ (t = Mu (p1 t) (p2 t) ∧ t = Gtz.mk (L 5) (p1 t) (p2 t))) ∧ R k (p1 t) ∧ R k (p2 t)) := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun _ k t s => t = cst (p1 t) ∨ (t = bv (p1 t) ∧ p1 t < k) ∨ (t = Sc (p1 t) ∧ t = Gtz.mk (L 3) (p1 t) 0 ∧ ent s (pair 0 (pair k (p1 t))) = 1) ∨
    (((t = Ad (p1 t) (p2 t) ∧ t = Gtz.mk (L 4) (p1 t) (p2 t)) ∨ (t = Mu (p1 t) (p2 t) ∧ t = Gtz.mk (L 5) (p1 t) (p2 t))) ∧ ent s (pair 0 (pair k (p1 t))) = 1 ∧ ent s (pair 0 (pair k (p2 t))) = 1)) (by gdd [fn_mk.app3])
  refine ⟨fun k t => R 0 k t, hR.ap3 (.const 0) (.var 0) (.var 1), fun k t => ?_⟩
  obtain ⟨s, h, val⟩ := e 0 k t
  beta_reduce; rw [h]
  by_cases t0 : t = 0
  · subst t0; simp [eq_comm (a := (0 : 𝔐.N))]
  rw [val _ _ le_self_add (p1_lt t0), val _ _ le_self_add (p2_lt t0)]
/-- **t is an evaluated term** with bound variables below k: built from constants and bound variables, each closed part a constant. -/
def Ct (k t : 𝔐.N) : Prop := ct_ex.choose k t
theorem sig_ct : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Ct (v 0) (v 1) := ct_ex.choose_spec.1
theorem ct_iff {k t : 𝔐.N} : Ct k t ↔ t = cst (p1 t) ∨ (t = bv (p1 t) ∧ p1 t < k) ∨ (t = Sc (p1 t) ∧ t = Gtz.mk (L 3) (p1 t) 0 ∧ Ct k (p1 t)) ∨
    (((t = Ad (p1 t) (p2 t) ∧ t = Gtz.mk (L 4) (p1 t) (p2 t)) ∨ (t = Mu (p1 t) (p2 t) ∧ t = Gtz.mk (L 5) (p1 t) (p2 t))) ∧ Ct k (p1 t) ∧ Ct k (p2 t)) := ct_ex.choose_spec.2 k t
section
variable {k t s a : 𝔐.N}
@[simp] theorem ct_cst : Ct k (cst a) := ct_iff.mpr (.inl (by simp))
@[simp] theorem ct_bv : Ct k (bv a) ↔ a < k := by rw [ct_iff]; simp
theorem ct_S (h : Ct k t) : Ct k (Gtz.mk (L 3) t 0) := by
  rcases mk_cases (L 3) t 0 with ⟨c, e, -⟩ | e
  · rw [e]; exact ct_cst
  · rw [e, ndN_L]; exact ct_iff.mpr (.inr (.inr (.inl ⟨by simp, by rw [p1_nd, e, ndN_L], by simpa using h⟩)))
theorem ct_A (h : Ct k s) (h' : Ct k t) : Ct k (Gtz.mk (L 4) s t) := by
  rcases mk_cases (L 4) s t with ⟨c, e, -⟩ | e
  · rw [e]; exact ct_cst
  · rw [e, ndN_L]; exact ct_iff.mpr (.inr (.inr (.inr ⟨.inl ⟨by simp, by rw [p1_nd, p2_nd, e, ndN_L]⟩, by simpa using h, by simpa using h'⟩)))
theorem ct_M (h : Ct k s) (h' : Ct k t) : Ct k (Gtz.mk (L 5) s t) := by
  rcases mk_cases (L 5) s t with ⟨c, e, -⟩ | e
  · rw [e]; exact ct_cst
  · rw [e, ndN_L]; exact ct_iff.mpr (.inr (.inr (.inr ⟨.inr ⟨by simp, by rw [p1_nd, p2_nd, e, ndN_L]⟩, by simpa using h, by simpa using h'⟩)))
end
/-- Induction on evaluated terms, and on terms. -/
theorem ct_ind {R : 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (c : ∀ a k, R (cst a) k) (b : ∀ a k, a < k → R (bv a) k) (s : ∀ t k, Ct k t → R t k → R (Gtz.mk (L 3) t 0) k)
    (ad : ∀ s t k, Ct k s → Ct k t → R s k → R t k → R (Gtz.mk (L 4) s t) k ∧ R (Gtz.mk (L 5) s t) k) : ∀ t k, Ct k t → R t k := by
  refine strong2 (R := fun t k => Ct k t → R t k) (by rdd [sig_ct.ap2, h.ap2]) fun t ih k w => ?_
  by_cases t0 : t = 0
  · subst t0; rw [ct_iff] at w; simp [eq_comm (a := (0 : 𝔐.N))] at w
  have i1 := ih _ (p1_lt t0) k
  have i2 := ih _ (p2_lt t0) k
  rcases ct_iff.mp w with e | ⟨e, l⟩ | ⟨-, e, w1⟩ | ⟨⟨-, e⟩ | ⟨-, e⟩, w1, w2⟩ <;> rw [e]
  exacts [c _ _, b _ _ l, s _ _ w1 (i1 w1), (ad _ _ _ w1 w2 (i1 w1) (i2 w2)).1, (ad _ _ _ w1 w2 (i1 w1) (i2 w2)).2]
theorem tm_ind {R : 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) (z : ∀ k, R (cst 0) k) (f : ∀ a k, R (fv a) k) (b : ∀ a k, a < k → R (bv a) k) (s : ∀ t k, Tm k t → R t k → R (Sc t) k)
    (ad : ∀ s t k, Tm k s → Tm k t → R s k → R t k → R (Ad s t) k ∧ R (Mu s t) k) : ∀ t k, Tm k t → R t k := by
  refine strong2 (R := fun t k => Tm k t → R t k) (by rdd [sig_tm.ap2, h.ap2]) fun t ih k w => ?_
  by_cases t0 : t = 0
  · subst t0; rw [tm_iff] at w; simp [eq_comm (a := (0 : 𝔐.N))] at w
  have i1 := ih _ (p1_lt t0) k
  have i2 := ih _ (p2_lt t0) k
  rcases tm_iff.mp w with e | e | ⟨e, l⟩ | ⟨e, w1⟩ | ⟨e | e, w1, w2⟩ <;> rw [e]
  exacts [z _, f _ _, b _ _ l, s _ _ w1 (i1 w1), (ad _ _ _ w1 w2 (i1 w1) (i2 w2)).1, (ad _ _ _ w1 w2 (i1 w1) (i2 w2)).2]
theorem ct_closed {t : 𝔐.N} (h : Ct 0 t) : t = cst (p1 t) := by
  have : ∀ t k : 𝔐.N, Ct k t → k = 0 → t = cst (p1 t) := by
    refine ct_ind (R := fun t k => k = 0 → t = cst (p1 t)) (by gdd) ?_ ?_ ?_ ?_
    · intro a k _; simp
    · intro a k l e; exact absurd (e ▸ l) (not_lt_zero _)
    · intro t k _ i e; rw [i e, mk_S]; simp
    · intro s t k _ _ i j; rw [← forall_and]; intro e; rw [i e, j e, mk_A, mk_M]; simp
  exact this t 0 h rfl
/-- Nothing changes when something is put for a variable that is not there. -/
theorem ct_rep {v i : 𝔐.N} : ∀ t k : 𝔐.N, Ct k t → rep false v (k + i) t = t ∧ rep true v i t = t := by
  refine ct_ind (R := fun t k => rep false v (k + i) t = t ∧ rep true v i t = t) (by gdd [(fn_rep _).app3]) ?_ ?_ ?_ ?_
  · intro a k; simp
  · intro a k l; rw [rep_bv, if_neg (l.trans_le le_self_add).ne]; simp
  · intro t k _ i; rw [rep_mk (by simp), rep_mk (by simp), i.1, i.2]; simp
  · intro s t k _ _ i j; rw [rep_mk (by simp), rep_mk (by simp), rep_mk (by simp), rep_mk (by simp), i.1, i.2, j.1, j.2]; simp
/-- A number for the last loose variable. -/
theorem ct_inst {t k : 𝔐.N} (n : 𝔐.N) (h : Ct (k + 1) t) : Ct k (rep false (cst n) k t) := by
  have : ∀ t k' : 𝔐.N, Ct k' t → k' = k + 1 → Ct k (rep false (cst n) k t) := by
    refine ct_ind (R := fun t k' => k' = k + 1 → Ct k (rep false (cst n) k t)) (by gdd [(fn_rep _).app3, sig_ct.ap2]) ?_ ?_ ?_ ?_
    · intro a _ _; rw [rep_cst]; exact ct_cst
    · intro a _ l e; rw [rep_bv]; split_ifs with c
      · exact ct_cst
      · exact ct_bv.mpr (((lt_succ_le _ _).mp (e ▸ l)).lt_of_ne c)
    · intro t _ _ i e; rw [rep_mk (by simp), rep_zero]; exact ct_S (i e)
    · intro s t _ _ _ i j; rw [← forall_and]; intro e; rw [rep_mk (by simp), rep_mk (by simp)]; exact ⟨ct_A (i e) (j e), ct_M (i e) (j e)⟩
  exact this t _ h rfl

/-! ### Formulas -/

/-- The terms of S (e = false) and the evaluated terms (e = true). -/
def TT (e : Bool) (k t : 𝔐.N) : Prop := if e then Ct k t else Tm k t
theorem sig_tt (e : Bool) : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => TT e (v 0) (v 1) := by cases e <;> [exact sig_tm; exact sig_ct]
/-- X may stand on the right of ∈: a variable, or {x : A} with A as D says and without quantifiers over sets. Free set variables only for e = false. -/
def SwT (e : Bool) (D : 𝔐.N → 𝔐.N → 𝔐.N → Prop) (k j X : 𝔐.N) : Prop :=
  (X = (if e then Cm 0 else fX (p1 X)) ∧ ¬ X = Cm 0) ∨ (X = bX (p1 X) ∧ p1 X < j) ∨ (X = Cm (p1 X) ∧ sh (p1 X) = 0 ∧ D (k + 1) j (p1 X))
def WT (e : Bool) (D : 𝔐.N → 𝔐.N → 𝔐.N → Prop) (k j A : 𝔐.N) : Prop :=
  ((A = Eq' (p1 A) (p2 A) ∨ A = Ne' (p1 A) (p2 A)) ∧ TT e k (p1 A) ∧ TT e k (p2 A)) ∨ ((A = El (p1 A) (p2 A) ∨ A = Nl (p1 A) (p2 A)) ∧ TT e k (p1 A) ∧ SwT e D k j (p2 A)) ∨
  ((A = An (p1 A) (p2 A) ∨ A = Or' (p1 A) (p2 A)) ∧ D k j (p1 A) ∧ D k j (p2 A)) ∨ ((A = Al (p1 A) ∨ A = Ex' (p1 A)) ∧ D (k + 1) j (p1 A)) ∨ ((A = As (p1 A) ∨ A = Es (p1 A)) ∧ D k (j + 1) (p1 A))
theorem w_ex (e : Bool) : ∃ R : 𝔐.N → 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) ∧ ∀ k j A, R k j A ↔ WT e R k j A := by
  obtain ⟨R, hR, h⟩ := rel_ex2 (𝔐 := 𝔐) (T := fun k j A s => WT e (fun k j x => ent s (pair (pair k j) x) = 1) k j A)
    (by unfold WT SwT; cases e <;> simp only [if_true, Bool.false_eq_true, if_false] <;> gdd [(sig_tt _).ap2, fn_sh.app1])
  refine ⟨R, hR, fun k j A => ?_⟩
  obtain ⟨s, h, val⟩ := h k j A
  rw [h]
  by_cases A0 : A = 0
  · subst A0; simp [WT, eq_comm (a := (0 : 𝔐.N))]
  have l1 := p1_lt A0
  have l3 : p1 (p2 A) < A := by
    by_cases c : p2 A = 0
    · rw [c]; exact ((hd_le _).trans (tl_le _)).trans_lt (pos_iff_ne_zero.mpr A0)
    · exact (p1_lt c).trans (p2_lt A0)
  unfold WT SwT; beta_reduce
  rw [val _ _ _ le_rfl le_self_add l3, val _ _ _ le_self_add le_self_add l1, val _ _ _ le_self_add le_self_add (p2_lt A0), val _ _ _ le_rfl le_self_add l1, val _ _ _ le_self_add le_rfl l1]
/-- The formulas of S (e = false) and the evaluated formulas (e = true). -/
def W (e : Bool) (k j A : 𝔐.N) : Prop := (w_ex e).choose k j A
theorem sig_w (e : Bool) : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => W e (v 0) (v 1) (v 2) := (w_ex e).choose_spec.1
theorem w_iff {e : Bool} {k j A : 𝔐.N} : W e k j A ↔ WT e (W e) k j A := (w_ex e).choose_spec.2 k j A
/-- The same for what stands on the right of ∈. -/
def Sw (e : Bool) (k j X : 𝔐.N) : Prop := SwT e (W e) k j X
theorem sig_sw (e : Bool) : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => Sw e (v 0) (v 1) (v 2) := by
  unfold Sw SwT; cases e <;> simp only [if_true, Bool.false_eq_true, if_false] <;> gdd [(sig_w _).ap3, fn_sh.app1]
/-- **A is a formula of S**, with bound number variables below k and bound set variables below j; **X is a set term or set variable of S**. -/
abbrev Fm (k j A : 𝔐.N) : Prop := W false k j A
abbrev St (k j X : 𝔐.N) : Prop := Sw false k j X
/-- **A is an evaluated formula**, with loose number variables below k and loose set variables below j. -/
abbrev Cl (k j A : 𝔐.N) : Prop := W true k j A
/-- **B is a value for a set variable**: {x : A}, A evaluated, without quantifiers over sets, without variables but x. -/
abbrev Vs (B : 𝔐.N) : Prop := Sw true 0 0 B
section
variable {e : Bool} {k j s t X A B F a : 𝔐.N}
theorem tt_tm : TT false k t ↔ Tm k t := Iff.rfl
theorem tt_ct : TT true k t ↔ Ct k t := Iff.rfl
/-- The clauses. -/
@[simp] theorem w_Eq : W e k j (Eq' s t) ↔ TT e k s ∧ TT e k t := by rw [w_iff]; simp [WT]
@[simp] theorem w_Ne : W e k j (Ne' s t) ↔ TT e k s ∧ TT e k t := by rw [w_iff]; simp [WT]
@[simp] theorem w_El : W e k j (El t X) ↔ TT e k t ∧ Sw e k j X := by rw [w_iff]; simp [WT, Sw]
@[simp] theorem w_Nl : W e k j (Nl t X) ↔ TT e k t ∧ Sw e k j X := by rw [w_iff]; simp [WT, Sw]
@[simp] theorem w_An : W e k j (An A B) ↔ W e k j A ∧ W e k j B := by rw [w_iff]; simp [WT]
@[simp] theorem w_Or : W e k j (Or' A B) ↔ W e k j A ∧ W e k j B := by rw [w_iff]; simp [WT]
@[simp] theorem w_Al : W e k j (Al F) ↔ W e (k + 1) j F := by rw [w_iff]; simp [WT]
@[simp] theorem w_Ex : W e k j (Ex' F) ↔ W e (k + 1) j F := by rw [w_iff]; simp [WT]
@[simp] theorem w_As : W e k j (As F) ↔ W e k (j + 1) F := by rw [w_iff]; simp [WT]
@[simp] theorem w_Es : W e k j (Es F) ↔ W e k (j + 1) F := by rw [w_iff]; simp [WT]
@[simp] theorem sw_fX : Sw e k j (fX a) ↔ e = false := by cases e <;> simp [Sw, SwT]
@[simp] theorem sw_bX : Sw e k j (bX a) ↔ a < j := by cases e <;> simp [Sw, SwT]
@[simp] theorem sw_Cm : Sw e k j (Cm A) ↔ sh A = 0 ∧ W e (k + 1) j A := by cases e <;> simp [Sw, SwT]
theorem sw_cases (h : Sw e k j X) : (e = false ∧ ∃ a, X = fX a) ∨ (∃ a, X = bX a ∧ a < j) ∨ ∃ A, X = Cm A ∧ sh A = 0 ∧ W e (k + 1) j A := by
  rcases h with ⟨h, c⟩ | h | h
  · cases e
    · exact .inl ⟨rfl, _, by simpa using h⟩
    · exact absurd (by simpa using h) c
  · exact .inr (.inl ⟨_, h⟩)
  · exact .inr (.inr ⟨_, h⟩)
end
/-- **Induction on formulas.** -/
theorem w_ind {e : Bool} {R : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : Sig0 𝔐 fun v : Fin 3 → 𝔐.N => R (v 0) (v 1) (v 2)) (eq : ∀ k j s t, TT e k s → TT e k t → R (Eq' s t) k j ∧ R (Ne' s t) k j)
    (el : ∀ k j t X, TT e k t → Sw e k j X → (∀ A, X = Cm A → R A (k + 1) j) → R (El t X) k j ∧ R (Nl t X) k j) (an : ∀ k j A B, W e k j A → W e k j B → R A k j → R B k j → R (An A B) k j ∧ R (Or' A B) k j)
    (al : ∀ k j F, W e (k + 1) j F → R F (k + 1) j → R (Al F) k j ∧ R (Ex' F) k j) (as : ∀ k j F, W e k (j + 1) F → R F k (j + 1) → R (As F) k j ∧ R (Es F) k j) : ∀ A k j, W e k j A → R A k j := by
  refine strong3 (R := fun A k j => W e k j A → R A k j) (by rdd [(sig_w e).ap3, h.ap3]) fun A ih k j w => ?_
  have A0 : A ≠ 0 := by rintro rfl; rw [w_iff] at w; simp [WT, eq_comm (a := (0 : 𝔐.N))] at w
  have i1 := ih _ (p1_lt A0)
  have i2 := ih _ (p2_lt A0)
  rcases w_iff.mp w with ⟨c, w1, w2⟩ | ⟨c, w1, w2⟩ | ⟨c, w1, w2⟩ | ⟨c, w1⟩ | ⟨c, w1⟩
  · have := eq k j _ _ w1 w2; rcases c with c | c <;> rw [c]; exacts [this.1, this.2]
  · have := el k j _ _ w1 w2 fun B b => by
      have l : B < A := by
        have h1 : B < Cm B := by simpa using p1_lt (nd_ne 12 B 0)
        rw [← b] at h1; exact h1.trans (p2_lt A0)
      refine ih B l _ _ ?_
      have w2 : Sw e k j (p2 A) := w2
      rw [b, sw_Cm] at w2; exact w2.2
    rcases c with c | c <;> rw [c]; exacts [this.1, this.2]
  · have := an k j _ _ w1 w2 (i1 _ _ w1) (i2 _ _ w2); rcases c with c | c <;> rw [c]; exacts [this.1, this.2]
  · have := al k j _ w1 (i1 _ _ w1); rcases c with c | c <;> rw [c]; exacts [this.1, this.2]
  · have := as k j _ w1 (i1 _ _ w1); rcases c with c | c <;> rw [c]; exacts [this.1, this.2]

/-! ### Negation of formulas -/

/-- **Negation of a formula**: a formula, twice gives the formula back, with the same ranks. -/
theorem w_ng {e : Bool} : ∀ A k j : 𝔐.N, W e k j A → W e k j (ng A) ∧ ng (ng A) = A ∧ sh (ng A) = sh A ∧ fr (ng A) = fr A := by
  refine w_ind (R := fun A k j => W e k j (ng A) ∧ ng (ng A) = A ∧ sh (ng A) = sh A ∧ fr (ng A) = fr A) (by gdd [(sig_w e).ap3, fn_ng.app1, fn_sh.app1, fn_fr.app1]) ?_ ?_ ?_ ?_ ?_
  · intro k j s t h h'; simp [h, h']
  · intro k j t X h h' _; simp [h, h']
  · intro k j A B _ _ a b; simp [a, b]
  · intro k j F _ a; simp [a]
  · intro k j F _ a; simp [a]

/-! ### Evaluated formulas -/

/-- **Nothing changes when something is put for a variable that is not loose.** -/
theorem cl_rep {v i : 𝔐.N} : ∀ A k j : 𝔐.N, Cl k j A → rep false v (k + i) A = A ∧ rep true v (j + i) A = A := by
  have c (k i : 𝔐.N) : k + i + 1 = k + 1 + i := by rw [add_assoc, add_comm i 1, add_assoc]
  refine w_ind (R := fun A k j => rep false v (k + i) A = A ∧ rep true v (j + i) A = A) (by gdd [(fn_rep _).app3]) ?_ ?_ ?_ ?_ ?_
  · intro k j s t h h'
    have a := ct_rep (v := v) (i := i) s k h; have b := ct_rep (v := v) (i := i) t k h'
    have a' := (ct_rep (v := v) (i := j + i) s k h).2; have b' := (ct_rep (v := v) (i := j + i) t k h').2
    simp [a.1, b.1, a', b']
  · intro k j t X h h' a
    have b := ct_rep (v := v) (i := i) t k h
    have b' := (ct_rep (v := v) (i := j + i) t k h).2
    rcases sw_cases h' with ⟨e, -⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, -, -⟩
    · cases e
    · rw [rep_El, rep_El, rep_Nl, rep_Nl, b.1, b', rep_bX, if_neg (l.trans_le le_self_add).ne]; simp
    · have := a A rfl; simp [b.1, b', c, this.1, this.2]
  · intro k j A B _ _ a b; simp [a.1, a.2, b.1, b.2]
  · intro k j F _ a; simp [a.1, a.2, c]
  · intro k j F _ a; simp [a.1, a.2, c]
/-- **The values of set variables do not change.** -/
theorem vs_rep {b : Bool} {v k B : 𝔐.N} (h : Vs B) : rep b v k B = B := by
  rcases sw_cases h with ⟨e, -⟩ | ⟨x, -, l⟩ | ⟨A, rfl, -, a⟩
  · cases e
  · exact absurd l (not_lt_zero _)
  · have := cl_rep (v := v) (i := k) A _ _ a
    cases b
    · rw [rep_Cm, ic_n3, show k + 1 = 0 + 1 + k by rw [_root_.zero_add, add_comm], this.1]
    · rw [rep_Cm, ic_s3, _root_.add_zero, show rep true v k A = A by have := this.2; rwa [_root_.zero_add] at this]
/-- **A number for the last loose number variable.** -/
theorem cl_inst {A k j : 𝔐.N} (n : 𝔐.N) (h : Cl (k + 1) j A) : Cl k j (rep false (cst n) k A) := by
  have q : ∀ A k' j : 𝔐.N, Cl k' j A → k' = pd k' + 1 → Cl (pd k') j (rep false (cst n) (pd k') A) := by
    refine w_ind (R := fun A k' j => k' = pd k' + 1 → Cl (pd k') j (rep false (cst n) (pd k') A)) (by gdd [(sig_w _).ap3, (fn_rep _).app3]) ?_ ?_ ?_ ?_ ?_
    · intro k' j s t h h'; rw [← forall_and]; intro e
      rw [e] at h h'; simp only [rep_Eq, rep_Ne, w_Eq, w_Ne]; exact ⟨⟨ct_inst n h, ct_inst n h'⟩, ct_inst n h, ct_inst n h'⟩
    · intro k' j t X h h' a
      rw [← forall_and]; intro e
      rw [e] at h
      have : Sw true (pd k') j (rep false (cst n) (pd k') X) := by
        rcases sw_cases h' with ⟨e, -⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, s, w⟩
        · cases e
        · rw [rep_bX']; exact sw_bX.mpr l
        · have := a A rfl (by rw [pd_succ]); rw [pd_succ] at this
          rw [rep_Cm, ic_n3, sw_Cm, sh_rep (sh_cst _), ← e]; exact ⟨s, this⟩
      simp only [rep_El, rep_Nl, w_El, w_Nl]; exact ⟨⟨ct_inst n h, this⟩, ct_inst n h, this⟩
    · intro k' j A B _ _ a b; rw [← forall_and]; intro e; simp only [rep_An, rep_Or, w_An, w_Or]; exact ⟨⟨a e, b e⟩, a e, b e⟩
    · intro k' j F _ a; rw [← forall_and]; intro e
      have := a (by rw [pd_succ]); rw [pd_succ] at this
      simp only [rep_Al, rep_Ex, w_Al, w_Ex, ic_n1, ic_n2]; rw [← e]; exact ⟨this, this⟩
    · intro k' j F _ a; rw [← forall_and]; intro e; simp only [rep_As, rep_Es, w_As, w_Es, ic_n4, ic_n5, _root_.add_zero]; exact ⟨a e, a e⟩
  have := q A (k + 1) j h (by rw [pd_succ]); rwa [pd_succ] at this
theorem ct_weak {i : 𝔐.N} : ∀ t k : 𝔐.N, Ct k t → Ct (k + i) t := by
  refine ct_ind (R := fun t k => Ct (k + i) t) (by gdd [sig_ct.ap2]) ?_ ?_ ?_ ?_
  · intro a k; exact ct_cst
  · intro a k l; exact ct_bv.mpr (l.trans_le le_self_add)
  · intro t k _ h; exact ct_S h
  · intro s t k _ _ h h'; exact ⟨ct_A h h', ct_M h h'⟩
/-- More loose variables may be allowed. -/
theorem cl_weak {i i' : 𝔐.N} : ∀ A k j : 𝔐.N, Cl k j A → Cl (k + i) (j + i') A := by
  have c (k i : 𝔐.N) : k + 1 + i = k + i + 1 := by rw [add_assoc, add_comm 1 i, add_assoc]
  refine w_ind (R := fun A k j => Cl (k + i) (j + i') A) (by gdd [(sig_w _).ap3]) ?_ ?_ ?_ ?_ ?_
  · intro k j s t h h'; simp only [w_Eq, w_Ne]; exact ⟨⟨ct_weak _ _ h, ct_weak _ _ h'⟩, ct_weak _ _ h, ct_weak _ _ h'⟩
  · intro k j t X h h' a
    have : Sw true (k + i) (j + i') X := by
      rcases sw_cases h' with ⟨e, -⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, s, -⟩
      · cases e
      · exact sw_bX.mpr (l.trans_le le_self_add)
      · exact sw_Cm.mpr ⟨s, by rw [← c]; exact a A rfl⟩
    simp only [w_El, w_Nl]; exact ⟨⟨ct_weak _ _ h, this⟩, ct_weak _ _ h, this⟩
  · intro k j A B _ _ a b; simp only [w_An, w_Or]; exact ⟨⟨a, b⟩, a, b⟩
  · intro k j F _ a; rw [c] at a; simp only [w_Al, w_Ex]; exact ⟨a, a⟩
  · intro k j F _ a; rw [c] at a; simp only [w_As, w_Es]; exact ⟨a, a⟩

/-! ### Assignments -/

/-- The empty set {x : 0 ≠ 0}. -/
def emp : 𝔐.N := Cm (Ne' (cst 0) (cst 0))
theorem vs_emp : Vs (emp : 𝔐.N) := sw_Cm.mpr ⟨by simp, by simp [tt_ct]⟩
open Classical in
/-- **y as a value for a set variable**: y itself if it is one, otherwise the empty set. -/
noncomputable def nrm (y : 𝔐.N) : 𝔐.N := if Vs y then y else emp
open Classical in
theorem fn_nrm : Fn fun v : Fin 1 → 𝔐.N => nrm (v 0) := by unfold nrm; gdd [(sig_sw _).ap3]
theorem vs_nrm (y : 𝔐.N) : Vs (nrm y) := by unfold nrm; split_ifs with h; exacts [h, vs_emp]
theorem nrm_vs {y : 𝔐.N} (h : Vs y) : nrm y = y := if_pos h
theorem Vs.lab {B : 𝔐.N} (h : Vs B) : ∃ A, B = Cm A ∧ sh A = 0 ∧ Cl 1 0 A := by
  rcases sw_cases h with ⟨e, -⟩ | ⟨x, -, l⟩ | ⟨A, h, s, a⟩
  · cases e
  · exact absurd l (not_lt_zero _)
  · exact ⟨A, h, s, by rwa [_root_.zero_add] at a⟩
open Classical in
/-- The value of a leaf under the assignment ρ. The entries of ρ stand under the codes `fv a` and `fX a`. -/
noncomputable def evG (ρ _k x : 𝔐.N) : 𝔐.N :=
  if hd x = L 0 then cst (p1 x) else if hd x = L 1 then cst (get ρ (fv (p1 x))) else if hd x = L 2 then bv (p1 x) else if hd x = L 13 then nrm (get ρ (fX (p1 x))) else bX (p1 x)
open Classical in
theorem fn_evG : Fn fun v : Fin 3 → 𝔐.N => evG (v 0) (v 1) (v 2) := by unfold evG; gdd [fn_get.app2, fn_nrm.app1]
/-- The same as `ev`; the number k is not used. -/
noncomputable def evk (ρ k x : 𝔐.N) : 𝔐.N := sbR fn_evG fn_mk ρ k x
/-- **x with the values of the assignment ρ**, closed terms replaced by their values. -/
noncomputable def ev (ρ x : 𝔐.N) : 𝔐.N := evk ρ 0 x
theorem fn_evk : Fn fun v : Fin 3 → 𝔐.N => evk (v 0) (v 1) (v 2) := fn_sbR
theorem fn_ev : Fn fun v : Fin 2 → 𝔐.N => ev (v 0) (v 1) := fn_evk.app3 (.var 0) (.const 0) (.var 1)
theorem evk_eq (ρ x k : 𝔐.N) : evk ρ k x = ev ρ x := by
  refine sb_ind (R := fun x k => evk ρ k x = evk ρ 0 x) (by gdd [fn_evk.app3]) ?_ ?_ ?_ ?_ ?_ x k <;> unfold evk
  · intro k; rw [sbR_zero, sbR_zero]
  · intro x k x0 h; rw [sbR_lf x0 h, sbR_lf x0 h]; rfl
  · intro x k x0 h a b; rw [sbR_bin x0 h, sbR_bin x0 h, a, b]
  · intro x k x0 h a; rw [sbR_qu x0 h, sbR_qu x0 h, a, a (0 + _)]
  · intro x k h1 h2 h3; rw [sbR_junk h1 h2 h3, sbR_junk h1 h2 h3]
section
variable {ρ x : 𝔐.N}
@[simp] theorem ev_zero : ev ρ 0 = 0 := sbR_zero (hG := fn_evG) (hM := fn_mk)
theorem ev_lf (x0 : x ≠ 0) (h : Lf (hd x)) : ev ρ x = evG ρ 0 x := sbR_lf (hG := fn_evG) (hM := fn_mk) x0 h
theorem ev_bin (x0 : x ≠ 0) (h : Bin (hd x)) : ev ρ x = Gtz.mk (hd x) (ev ρ (p1 x)) (ev ρ (p2 x)) := sbR_bin (hG := fn_evG) (hM := fn_mk) x0 h
theorem ev_qu (x0 : x ≠ 0) (h : Qu (hd x)) : ev ρ x = ndN (hd x) (ev ρ (p1 x)) 0 := by rw [← evk_eq ρ (p1 x) (0 + dp ρ (hd x))]; exact (sbR_qu (hG := fn_evG) (hM := fn_mk) x0 h).trans (mk_qu h)
theorem ev_junk (h : ¬ Lf (hd x)) (h' : ¬ Bin (hd x)) (h'' : ¬ Qu (hd x)) : ev ρ x = 0 := sbR_junk (hG := fn_evG) (hM := fn_mk) h h' h''
end
section
variable (ρ A B F t X a : 𝔐.N)
theorem ev_nd {j : ℕ} (h : Bin (L j : 𝔐.N)) (l : 6 ≤ j) : ev ρ (nd j A B) = nd j (ev ρ A) (ev ρ B) := by rw [ev_bin (nd_ne _ _ _) (by rwa [hd_nd])]; simp [mk_ndN l]
theorem ev_qd {j : ℕ} (h : Qu (L j : 𝔐.N)) : ev ρ (nd j F 0) = nd j (ev ρ F) 0 := by rw [ev_qu (nd_ne _ _ _) (by rwa [hd_nd])]; simp
@[simp] theorem ev_Eq : ev ρ (Eq' A B) = Eq' (ev ρ A) (ev ρ B) := ev_nd _ _ _ (by simp) (by norm_num)
@[simp] theorem ev_Ne : ev ρ (Ne' A B) = Ne' (ev ρ A) (ev ρ B) := ev_nd _ _ _ (by simp) (by norm_num)
@[simp] theorem ev_An : ev ρ (An A B) = An (ev ρ A) (ev ρ B) := ev_nd _ _ _ (by simp) (by norm_num)
@[simp] theorem ev_Or : ev ρ (Or' A B) = Or' (ev ρ A) (ev ρ B) := ev_nd _ _ _ (by simp) (by norm_num)
@[simp] theorem ev_El : ev ρ (El A B) = El (ev ρ A) (ev ρ B) := ev_nd _ _ _ (by simp) (by norm_num)
@[simp] theorem ev_Nl : ev ρ (Nl A B) = Nl (ev ρ A) (ev ρ B) := ev_nd _ _ _ (by simp) (by norm_num)
@[simp] theorem ev_Al : ev ρ (Al F) = Al (ev ρ F) := ev_qd _ _ (by simp)
@[simp] theorem ev_Ex : ev ρ (Ex' F) = Ex' (ev ρ F) := ev_qd _ _ (by simp)
@[simp] theorem ev_Cm : ev ρ (Cm F) = Cm (ev ρ F) := ev_qd _ _ (by simp)
@[simp] theorem ev_As : ev ρ (As F) = As (ev ρ F) := ev_qd _ _ (by simp)
@[simp] theorem ev_Es : ev ρ (Es F) = Es (ev ρ F) := ev_qd _ _ (by simp)
@[simp] theorem ev_cst : ev ρ (cst a) = cst a := by rw [ev_lf (nd_ne _ _ _) (by simp), evG]; simp
@[simp] theorem ev_fv : ev ρ (fv a) = cst (get ρ (fv a)) := by rw [ev_lf (nd_ne _ _ _) (by simp), evG]; simp
@[simp] theorem ev_bv : ev ρ (bv a) = bv a := by rw [ev_lf (nd_ne _ _ _) (by simp), evG]; simp
@[simp] theorem ev_fX : ev ρ (fX a) = nrm (get ρ (fX a)) := by rw [ev_lf (nd_ne _ _ _) (by simp), evG]; simp
@[simp] theorem ev_bX : ev ρ (bX a) = bX a := by rw [ev_lf (nd_ne _ _ _) (by simp), evG]; simp
theorem ev_S : ev ρ (Sc t) = Gtz.mk (L 3) (ev ρ t) 0 := by rw [ev_bin (nd_ne _ _ _) (by simp)]; simp
theorem ev_A : ev ρ (Ad A B) = Gtz.mk (L 4) (ev ρ A) (ev ρ B) := by rw [ev_bin (nd_ne _ _ _) (by simp)]; simp
theorem ev_M : ev ρ (Mu A B) = Gtz.mk (L 5) (ev ρ A) (ev ρ B) := by rw [ev_bin (nd_ne _ _ _) (by simp)]; simp
end
section
variable {ρ s t u v : 𝔐.N}
theorem ev_Sc (h : ev ρ t = cst v) : ev ρ (Sc t) = cst (v + 1) := by rw [ev_S, h, mk_S]
theorem ev_Ad (h : ev ρ s = cst u) (k : ev ρ t = cst v) : ev ρ (Ad s t) = cst (u + v) := by rw [ev_A, h, k, mk_A]
theorem ev_Mu (h : ev ρ s = cst u) (k : ev ρ t = cst v) : ev ρ (Mu s t) = cst (u * v) := by rw [ev_M, h, k, mk_M]
end
/-- **The value is an evaluated formula**; the same for terms and set terms. -/
theorem ct_ev {ρ : 𝔐.N} : ∀ t k : 𝔐.N, Tm k t → Ct k (ev ρ t) := by
  refine tm_ind (R := fun t k => Ct k (ev ρ t)) (by gdd [sig_ct.ap2, fn_ev.app2]) ?_ ?_ ?_ ?_ ?_
  · intro k; simp
  · intro a k; simp
  · intro a k l; simpa using l
  · intro t k _ i; rw [ev_S]; exact ct_S i
  · intro s t k _ _ i j; rw [ev_A, ev_M]; exact ⟨ct_A i j, ct_M i j⟩
theorem ev_tm {ρ t : 𝔐.N} (h : Tm 0 t) : ∃ v, ev ρ t = cst v := ⟨_, ct_closed (ct_ev _ _ h)⟩
/-- An assignment does not change the height of the quantifiers over sets. -/
theorem sh_ev (ρ x : 𝔐.N) : sh (ev ρ x) = sh x := by
  refine comm_sh (O := fun _ x => ev ρ x) (fn_ev.app2 (.const _) (.var 1)) (fun k _ => k) (fun _ => ev_zero) (fun x k x0 h => ?_) (fun _ _ => ev_bin) (fun _ _ => ev_qu) (fun _ _ => ev_junk) x 0
  obtain ⟨j, e, h'⟩ := h.lab
  rw [ev_lf x0 h, evG]; split_ifs
  · exact sh_cst _
  · exact sh_cst _
  · exact sh_lab (hd_nd _ _ _) (by norm_num)
  · obtain ⟨A, c, -⟩ := (vs_nrm (get ρ (fX (p1 x)))).lab; rw [c]; exact sh_Cm _
  · exact sh_lab (hd_nd _ _ _) (by norm_num)
theorem ev_ng (ρ x : 𝔐.N) : ev ρ (ng x) = ng (ev ρ x) := by
  refine comm_ng (O := fun _ x => ev ρ x) (fn_ev.app2 (.const _) (.var 1)) (fun k _ => k) (fun _ => ev_zero) (fun x k x0 h => ?_) (fun _ _ => ev_bin) (fun _ _ => ev_qu) (fun _ => ⟨rfl, rfl⟩) (fun _ _ => ev_junk) x 0
  rw [ev_lf x0 h, evG]; split_ifs
  · exact ng_lab (hd_nd _ _ _) (by norm_num)
  · exact ng_lab (hd_nd _ _ _) (by norm_num)
  · exact ng_lab (hd_nd _ _ _) (by norm_num)
  · obtain ⟨A, c, -⟩ := (vs_nrm (get ρ (fX (p1 x)))).lab; rw [c]; exact ng_lab (hd_nd _ _ _) (by norm_num)
  · exact ng_lab (hd_nd _ _ _) (by norm_num)
theorem cl_ev {ρ : 𝔐.N} : ∀ A k j : 𝔐.N, Fm k j A → Cl k j (ev ρ A) := by
  refine w_ind (R := fun A k j => Cl k j (ev ρ A)) (by gdd [(sig_w _).ap3, fn_ev.app2]) ?_ ?_ ?_ ?_ ?_
  · intro k j s t h h'; simp [tt_ct, ct_ev _ _ h, ct_ev _ _ h']
  · intro k j t X h h' a
    have : Sw true k j (ev ρ X) := by
      rcases sw_cases h' with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, s, -⟩
      · obtain ⟨A, c, s, w⟩ := (vs_nrm (get ρ (fX x))).lab
        rw [ev_fX, c, sw_Cm]; refine ⟨s, ?_⟩
        have := cl_weak (i := k) (i' := j) _ _ _ w; rwa [add_comm 1 k, _root_.zero_add] at this
      · rw [ev_bX]; exact sw_bX.mpr l
      · rw [ev_Cm, sw_Cm, sh_ev]; exact ⟨s, a A rfl⟩
    simp [tt_ct, ct_ev _ _ h, this]
  · intro k j A B _ _ a b; simp [a, b]
  · intro k j F _ a; simp [a]
  · intro k j F _ a; simp [a]

/-! ### The two laws of substitution -/

/-- **Put a term for a variable and take the values: the value of the term is put for the variable.** For numbers and for sets. -/
theorem ev_ins {b : Bool} {ρ t v : 𝔐.N} (ht : ev ρ t = v) (x k : 𝔐.N) : ev ρ (ins b t k x) = rep b v k (ev ρ x) := by
  refine sb_ind (R := fun x k => ev ρ (ins b t k x) = rep b v k (ev ρ x)) (by gdd [fn_ev.app2, (fn_ins b).app3, (fn_rep b).app3]) ?_ ?_ ?_ ?_ ?_ x k
  · intro k; simp
  · intro x k x0 h
    obtain ⟨i, hi, -⟩ := vl_eq (𝔐 := 𝔐) b
    rw [ins_lf x0 h, ev_lf x0 h, insG, fst_pair, snd_pair]
    by_cases c : hd x = vl b ∧ p1 x = k
    · rw [if_pos c, ht]
      cases b
      · have e : hd x = L 2 := c.1
        rw [evG, if_neg (by rw [e]; simp), if_neg (by rw [e]; simp), if_pos e, rep_bv, if_pos c.2]
      · have e : hd x = L 14 := c.1
        rw [evG, if_neg (by rw [e]; simp), if_neg (by rw [e]; simp), if_neg (by rw [e]; simp), if_neg (by rw [e]; simp), rep_bX, if_pos c.2]
    · rw [if_neg c, ev_lf x0 h, evG]
      split_ifs with c1 c2 c3 c4
      · rw [rep_cst]
      · rw [rep_cst]
      · cases b
        · rw [rep_bv, if_neg fun e => c ⟨c3, e⟩]
        · rw [rep_bv']
      · rw [vs_rep (vs_nrm _)]
      · have e : hd x = L 14 := (((h.resolve_left c1).resolve_left c2).resolve_left c3).resolve_left c4
        cases b
        · rw [rep_bX']
        · rw [rep_bX, if_neg fun e' => c ⟨e, e'⟩]
  · intro x k x0 h a b
    rw [ins_bin x0 h, ev_bin ndN_ne (by rwa [hd_ndN]), hd_ndN, p1_ndN, p2_ndN, a, b, ev_bin x0 h, rep_mk h]
  · intro x k x0 h a
    rw [ins_qu x0 h, ev_qu ndN_ne (by rwa [hd_ndN]), hd_ndN, p1_ndN, a, ev_qu x0 h, rep_qu ndN_ne (by rwa [hd_ndN]), hd_ndN, p1_ndN]
    obtain ⟨j, e, -⟩ := h.lab; rw [e, dp_vl, dp_vl]
  · intro x k h1 h2 h3; rw [ins_junk h1 h2 h3, ev_junk h1 h2 h3]; simp

theorem oc_ex : ∃ R : 𝔐.N → 𝔐.N → Prop, Sig0 𝔐 (fun v : Fin 2 → 𝔐.N => R (v 0) (v 1)) ∧
    ∀ a x, R a x ↔ x ≠ 0 ∧ ((hd x = L 1 ∧ fv (p1 x) = a) ∨ (hd x = L 13 ∧ fX (p1 x) = a) ∨ (Bin (hd x) ∧ (R a (p1 x) ∨ R a (p2 x))) ∨ (Qu (hd x) ∧ R a (p1 x))) := by
  obtain ⟨R, hR, e⟩ := rel_ex (𝔐 := 𝔐) (T := fun a _ x s => x ≠ 0 ∧ ((hd x = L 1 ∧ fv (p1 x) = a) ∨ (hd x = L 13 ∧ fX (p1 x) = a) ∨ (Bin (hd x) ∧ (ent s (pair a (pair 0 (p1 x))) = 1 ∨ ent s (pair a (pair 0 (p2 x))) = 1)) ∨
    (Qu (hd x) ∧ ent s (pair a (pair 0 (p1 x))) = 1))) (by simp only [ne_eq]; gdd [sig_bin, sig_qu])
  refine ⟨fun a x => R a 0 x, hR.ap3 (.var 0) (.const 0) (.var 1), fun a x => ?_⟩
  obtain ⟨s, h, val⟩ := e a 0 x
  beta_reduce; rw [h]
  refine and_congr_right fun x0 => ?_
  rw [val _ _ zero_le (p1_lt x0), val _ _ zero_le (p2_lt x0)]
/-- **The free variable a occurs in x**; a is the code `fv i` or `fX i`. -/
def Oc (a x : 𝔐.N) : Prop := oc_ex.choose a x
theorem sig_oc : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Oc (v 0) (v 1) := oc_ex.choose_spec.1
theorem oc_iff {a x : 𝔐.N} : Oc a x ↔ x ≠ 0 ∧ ((hd x = L 1 ∧ fv (p1 x) = a) ∨ (hd x = L 13 ∧ fX (p1 x) = a) ∨ (Bin (hd x) ∧ (Oc a (p1 x) ∨ Oc a (p2 x))) ∨ (Qu (hd x) ∧ Oc a (p1 x))) := oc_ex.choose_spec.2 a x
/-- **The value of a variable that does not occur does not matter.** -/
theorem ev_upd {ρ a m : 𝔐.N} (x : 𝔐.N) : ¬ Oc a x → ev (upd ρ a m) x = ev ρ x := by
  refine sb_ind (R := fun x _ => ¬ Oc a x → ev (upd ρ a m) x = ev ρ x) (by gdd [fn_ev.app2, sig_oc.ap2]) ?_ ?_ ?_ ?_ ?_ x 0
  · intro _ _; simp
  · intro x _ x0 h o
    rw [ev_lf x0 h, ev_lf x0 h, evG, evG]
    split_ifs with c1 c2 c3 c4
    · rfl
    · rw [get_other fun e => o (oc_iff.mpr ⟨x0, .inl ⟨c2, e.symm⟩⟩)]
    · rfl
    · rw [get_other fun e => o (oc_iff.mpr ⟨x0, .inr (.inl ⟨c4, e.symm⟩)⟩)]
    · rfl
  · intro x _ x0 h a b o
    rw [ev_bin x0 h, ev_bin x0 h, a fun k => o (oc_iff.mpr ⟨x0, .inr (.inr (.inl ⟨h, .inl k⟩))⟩), b fun k => o (oc_iff.mpr ⟨x0, .inr (.inr (.inl ⟨h, .inr k⟩))⟩)]
  · intro x _ x0 h a o
    rw [ev_qu x0 h, ev_qu x0 h, a 0 fun k => o (oc_iff.mpr ⟨x0, .inr (.inr (.inr ⟨h, k⟩))⟩)]
  · intro x _ h1 h2 h3 _; rw [ev_junk h1 h2 h3, ev_junk h1 h2 h3]
end LogicUnity.CrossRepo.WeakBase.Gts
