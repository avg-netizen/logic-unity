import LogicUnity.CrossRepo.RoadWeakBaseSoundPath
import LogicUnity.CrossRepo.RoadWeakBaseSigComp

/-!
# WEAK BASE, the system PAT: derivable existential formulas are true, in every model of RCA₀ with the finite form of the tree theorem

* `E v φ`: the code `gc` of φ with the numerals of v, evaluated. `ev_nm`, `E_eq`, `E_lt`, `E_not`, `E_and`, `E_all`; `part`: the part m of ∀x φ is the code of φ at (m, v).
* `Own φ v`: the one of the codes of φ and ¬φ that is false at v. **`fam`**: for each bounded formula θ there is a set of false formulas (`Cls`) that contains `Own θ v` for all v, with one Σ⁰₀ definition for all v.
* **`dv_true`**: let θ be bounded, without set variables. If the formula ∃x θ with the numerals of v has a coded derivation in PAT, then ∃x θ holds at v; hypothesis: `Fin3 Tcf`, the finite form of the tree theorem for terms over a constant and one symbol with three places.
  `dv_true_all`: the same for ∀y ∃x θ.
-/

namespace LogicUnity.CrossRepo.WeakBase.Sound
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Gtz.Std LogicUnity.CrossRepo.WeakBase.Unprov
variable {𝔐 : Model.{0}} [RCA0 𝔐] {n k : ℕ}

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### Rules for the conditions -/

theorem Cls.bot : Cls fun _ _ : 𝔐.N => False := ⟨fun _ h => h, fun h => h.elim, fun h => h.elim, fun h => h.elim⟩
theorem Cls.or {W W' : 𝔐.N → 𝔐.N → Prop} (h : Cls W) (k : Cls W') : Cls fun S X => W S X ∨ W' S X where
  mono l := Or.imp (h.mono l) (k.mono l)
  ntru := Or.rec h.ntru k.ntru
  cj := by
    rintro S P (a | a) c
    · obtain ⟨m, l, b⟩ := h.cj a c; exact ⟨m, l, .inl b⟩
    · obtain ⟨m, l, b⟩ := k.cj a c; exact ⟨m, l, .inr b⟩
  dj := by
    rintro S P (a | a) c m
    · exact .inl (h.dj a c m)
    · exact .inr (k.dj a c m)
/-- One number x ≤ S as a parameter. -/
theorem Cls.ex {W : 𝔐.N → 𝔐.N → 𝔐.N → Prop} (h : ∀ x, Cls (W x)) : Cls fun S X => ∃ x, x ≤ S ∧ W x S X where
  mono l := fun ⟨x, a, b⟩ => ⟨x, a.trans l, (h x).mono l b⟩
  ntru := fun ⟨x, _, b⟩ => (h x).ntru b
  cj := by
    rintro S P ⟨x, a, b⟩ c
    obtain ⟨m, l, b⟩ := (h x).cj b c
    exact ⟨m, l, x, a.trans le_self_add, b⟩
  dj := fun ⟨x, a, b⟩ c m => ⟨x, a.trans le_self_add, (h x).dj b c m⟩
/-- New formulas whose parts are there. -/
theorem Cls.add {W : 𝔐.N → 𝔐.N → Prop} (h : Cls W) {U : 𝔐.N → Prop} (nt : ∀ X, U X → ¬ Tru X) (cj : ∀ P, U P → Cj P → ∃ m, m ≤ P ∧ W m (Sub P m)) (dj : ∀ P, U P → Dj P → ∀ m, W m (Sub P m)) :
    Cls fun S X => U X ∨ W S X where
  mono l := Or.imp id (h.mono l)
  ntru := Or.rec (nt _) h.ntru
  cj := by
    rintro S P (a | a) c
    · obtain ⟨m, l, b⟩ := cj P a c; exact ⟨m, l, .inr (h.mono le_add_self b)⟩
    · obtain ⟨m, l, b⟩ := h.cj a c; exact ⟨m, l, .inr b⟩
  dj := by
    rintro S P (a | a) c m
    · exact .inr (h.mono le_add_self (dj P a c m))
    · exact .inr (h.dj a c m)

/-! ### The evaluated codes -/

theorem ev_nm (x : 𝔐.N) : Gtz.ev 0 (nm x) = cst x := by
  refine ind0 (P := fun x => Gtz.ev 0 (nm x) = cst x) (by simp) (fun x h => ?_) x (by gdd [Gtz.fn_ev.app2, fn_nm.app1])
  rw [nm_succ, ev_Ad h (ev_Sc (ev_cst _ _)), _root_.zero_add]
/-- **The code of φ with the numerals of v, evaluated.** -/
noncomputable def E (v : Fin n → 𝔐.N) (φ : Fml Syn.Tm n k) : 𝔐.N := Gtz.ev 0 (gc (fun i => nm (v i)) φ)
theorem ev_cT (v : Fin n → 𝔐.N) (t : Syn.Tm n) : Gtz.ev 0 (cT (fun i => nm (v i)) t) = cst (Syn.ev t v) := by
  induction t with
  | var i => exact ev_nm _
  | zero => exact ev_cst _ _
  | one => rw [cT, ev_Sc (ev_cst _ _), _root_.zero_add]; rfl
  | add _ _ a b => exact ev_Ad a b
  | mul _ _ a b => exact ev_Mu a b
theorem nm_cons (x : 𝔐.N) (v : Fin n → 𝔐.N) : (Fin.cons (nm x) fun i => nm (v i) : Fin (n+1) → 𝔐.N) = fun i => nm ((cns x v : Fin (n+1) → 𝔐.N) i) := funext fun i => Fin.cases rfl (fun _ => rfl) i
section
variable (v : Fin n → 𝔐.N) (s t : Syn.Tm n) (φ ψ : Fml Syn.Tm n k) (χ : Fml Syn.Tm (n+1) k) (m : 𝔐.N)
theorem E_eq : E v (s ≐ t : Fml Syn.Tm n k) = Eq' (cst (Syn.ev s v)) (cst (Syn.ev t v)) := by rw [E, gc_eq, ev_Eq, ev_cT, ev_cT]
theorem E_not : E v ∼φ = ng (E v φ) := by rw [E, gc_not, ev_ng, E]
theorem ng_ng_E : ng (ng (E v φ)) = E v φ := by rw [E, ← ev_ng, ← ev_ng, nn_gc]
theorem E_and : E v (φ ⋏ ψ) = An (E v φ) (E v ψ) := by rw [E, gc_and, ev_An, E, E]
theorem E_all : E v χ.all = Al (Gtz.ev 0 (go (fun i => nm (v i)) χ)) := by rw [E, gc_all, ev_Al]
theorem E_ex : E v χ.ex = Ex' (Gtz.ev 0 (go (fun i => nm (v i)) χ)) := by rw [E, gc_ex, ev_Ex]
/-- **The part m.** -/
theorem part : num m 0 (Gtz.ev 0 (go (fun i => nm (v i)) χ)) = E (cns m v) χ := by
  rw [← ev_ins (ev_nm m), (ins_go (fun i => cd_nm (v i)) χ (nm m)).1, nm_cons, E]
theorem E_lt : E v (s ≺ t : Fml Syn.Tm n k) = Ex' (Eq' (Gtz.mk (L 4) (cst (Syn.ev s v)) (Gtz.mk (L 3) (bv 0) 0)) (cst (Syn.ev t v))) := by
  rw [E, gc_lt, ev_Ex, ev_Eq, ev_cT, ev_bin (nd_ne _ _ _) (by simp), hd_nd, p1_nd, p2_nd, ev_cT, ev_bin (nd_ne _ _ _) (by simp), hd_nd, p1_nd, p2_nd, Gtz.ev_zero, ev_lf (nd_ne _ _ _) (by simp), evG]
  simp
theorem part_lt : num m 0 (Eq' (Gtz.mk (L 4) (cst (Syn.ev s v)) (Gtz.mk (L 3) (bv 0) 0)) (cst (Syn.ev t v))) = Eq' (cst (Syn.ev s v + (m + 1))) (cst (Syn.ev t v)) := by
  rw [num_Eq, num_mk (by simp), num_mk (by simp), num_cst, num_cst, num_lf (nd_ne _ _ _) (by simp), numG, if_pos ⟨hd_nd _ _ _, p1_nd _ _ _⟩, mk_S, mk_A]
end
theorem fn_E (φ : Fml Syn.Tm n k) : Fn fun v : Fin n → 𝔐.N => E v φ := by
  unfold E gc
  exact Gtz.fn_ev.app2 (.const 0) (fn_cF φ 0 fun i _ => fn_nm.app1 (.var i))

/-! ### The false one of φ and ¬φ -/

/-- **The one of the codes of φ and ¬φ that is false at v.** -/
def Own (V : Fin k → 𝔐.sets) (φ : Fml Syn.Tm n k) (v : Fin n → 𝔐.N) (X : 𝔐.N) : Prop := (X = E v φ ∧ ¬ Sat φ v V) ∨ (X = ng (E v φ) ∧ Sat φ v V)
section
variable {V : Fin k → 𝔐.sets}
theorem own_not {φ : Fml Syn.Tm n k} {v : Fin n → 𝔐.N} {X : 𝔐.N} : Own V ∼φ v X ↔ Own V φ v X := by
  unfold Own; rw [E_not, ng_ng_E, sat_not, not_not]; exact or_comm
theorem own_sig {φ : Fml Syn.Tm n k} (b : Bdd φ) {m : ℕ} {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N} (h : ∀ i, Fn (σ i)) {F : (Fin m → 𝔐.N) → 𝔐.N} (hF : Fn F) : Sig0 𝔐 fun w => Own V φ (fun i => σ i w) (F w) := by
  have a : Sig0 𝔐 fun w => Sat φ (fun i => σ i w) V := (b.sig0 V).fn h
  have e : Fn fun w => E (fun i => σ i w) φ := (fn_E φ).comp h
  exact ((Fn.eqF hF e).and a.not).or ((Fn.eqF hF (Gtz.fn_ng.app1 e)).and a)

/-- **A family of sets of false formulas for θ.** -/
structure Fam (V : Fin k → 𝔐.sets) (θ : Fml Syn.Tm n k) (Q : 𝔐.N → (Fin n → 𝔐.N) → 𝔐.N → Prop) : Prop where
  sig : Sig0 𝔐 fun w : Fin (n+2) → 𝔐.N => Q (w 0) (fun i => w i.succ.succ) (w 1)
  cls : ∀ v, Cls fun S X => Q S v X
  own : ∀ S v X, Own V θ v X → Q S v X
/-- The family with other functions as arguments. -/
theorem Fam.app {θ : Fml Syn.Tm n k} {Q : 𝔐.N → (Fin n → 𝔐.N) → 𝔐.N → Prop} (h : Fam V θ Q) {m : ℕ} {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N} (hσ : ∀ i, Fn (σ i)) {F G : (Fin m → 𝔐.N) → 𝔐.N} (hF : Fn F) (hG : Fn G) :
    Sig0 𝔐 fun w => Q (F w) (fun i => σ i w) (G w) :=
  h.sig.fn (σ := Fin.cons F (Fin.cons G σ)) fun i => Fin.cases hF (fun i => Fin.cases hG hσ i) i

theorem lit_ncj {a b : 𝔐.N} : ¬ Cj (Eq' a b) ∧ ¬ Dj (Eq' a b) ∧ ¬ Cj (Ne' a b) ∧ ¬ Dj (Ne' a b) := by simp [Cj, Dj]
/-- A false equation or inequation has no parts. -/
theorem lit_cls {U : 𝔐.N → Prop} (h : ∀ X, U X → ∃ a b, (X = Eq' (cst a) (cst b) ∧ a ≠ b) ∨ (X = Ne' (cst a) (cst b) ∧ a = b)) : Cls fun _ X => U X where
  mono _ := id
  ntru u := by obtain ⟨a, b, ⟨rfl, k⟩ | ⟨rfl, k⟩⟩ := h _ u <;> simpa using k
  cj u c := by obtain ⟨a, b, ⟨rfl, k⟩ | ⟨rfl, k⟩⟩ := h _ u; exacts [absurd c lit_ncj.1, absurd c lit_ncj.2.2.1]
  dj u c := by obtain ⟨a, b, ⟨rfl, k⟩ | ⟨rfl, k⟩⟩ := h _ u; exacts [absurd c lit_ncj.2.1, absurd c lit_ncj.2.2.2]

theorem fam_eq (s t : Syn.Tm n) : Fam V (s ≐ t) fun _ v X => Own V (s ≐ t) v X where
  sig := own_sig (.eq s t) (fun i => .var _) (.var _)
  cls v := lit_cls fun X u => ⟨Syn.ev s v, Syn.ev t v, by
    rcases u with ⟨e, k⟩ | ⟨e, k⟩
    · exact .inl ⟨e.trans (E_eq v s t), k⟩
    · exact .inr ⟨e.trans (by rw [E_eq, ng_Eq]), k⟩⟩
  own _ _ _ := id
theorem fam_not {φ : Fml Syn.Tm n k} {Q : 𝔐.N → (Fin n → 𝔐.N) → 𝔐.N → Prop} (h : Fam V φ Q) : Fam V ∼φ Q := ⟨h.sig, h.cls, fun S v X u => h.own S v X (own_not.mp u)⟩
/-- A sum of formulas is positive. -/
theorem nd_pos (j : ℕ) (x y : 𝔐.N) : 1 ≤ nd j x y := Gtz.one_le (nd_ne _ _ _)
theorem fam_and {φ ψ : Fml Syn.Tm n k} (bφ : Bdd φ) (bψ : Bdd ψ) {Q Q' : 𝔐.N → (Fin n → 𝔐.N) → 𝔐.N → Prop} (h : Fam V φ Q) (h' : Fam V ψ Q') :
    Fam V (φ ⋏ ψ) fun S v X => Own V (φ ⋏ ψ) v X ∨ (Q S v X ∨ Q' S v X) where
  sig := (own_sig (.and bφ bψ) (fun i => .var _) (.var _)).or (h.sig.or h'.sig)
  cls v := by
    refine ((h.cls v).or (h'.cls v)).add ?_ ?_ ?_
    · rintro X (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · rw [E_and]; exact cj_ntru (.inl (by simp [Cj]))
      · rw [E_and, ng_An]; exact cj_ntru (.inr (by simp [Dj]))
    · rintro P (⟨rfl, k⟩ | ⟨rfl, -⟩) c
      · rw [E_and] at c ⊢
        by_cases a : Sat φ v V
        · exact ⟨1, nd_pos _ _ _, .inr (h'.own _ _ _ (.inl ⟨by rw [sub_An, if_neg one_ne], fun b => k ⟨a, b⟩⟩))⟩
        · exact ⟨0, zero_le, .inl (h.own _ _ _ (.inl ⟨by rw [sub_An, if_pos rfl], a⟩))⟩
      · rw [E_and, ng_An] at c; simp [Cj] at c
    · rintro P (⟨rfl, k⟩ | ⟨rfl, a, b⟩) c m
      · rw [E_and] at c; simp [Dj] at c
      · rw [E_and, ng_An, sub_Or]
        by_cases m0 : m = 0
        · rw [if_pos m0]; exact .inl (h.own _ _ _ (.inr ⟨rfl, a⟩))
        · rw [if_neg m0]; exact .inr (h'.own _ _ _ (.inr ⟨rfl, b⟩))
  own _ _ _ := .inl
/-- A quantifier; f bounds the number for which χ is false. -/
theorem fam_all {χ : Fml Syn.Tm (n+1) k} (s : ∀ {m : ℕ} {σ : Fin n → (Fin m → 𝔐.N) → 𝔐.N} {F : (Fin m → 𝔐.N) → 𝔐.N}, (∀ i, Fn (σ i)) → Fn F → Sig0 𝔐 fun w => Own V χ.all (fun i => σ i w) (F w))
    (bd : ∀ v : Fin n → 𝔐.N, ¬ Sat χ.all v V → ∃ m, m ≤ E v χ.all ∧ ¬ Sat χ (cns m v) V) {Q : 𝔐.N → (Fin (n+1) → 𝔐.N) → 𝔐.N → Prop} (h : Fam V χ Q) :
    Fam V χ.all fun S v X => Own V χ.all v X ∨ ∃ x, x ≤ S ∧ Q S (cns x v) X where
  sig := by
    refine (s (fun i => .var _) (.var _)).or ?_
    refine (Fn.exF (F := fun w : Fin (n+2) → 𝔐.N => w 0 + 1) (.add (.var 0) (.const 1)) (R := fun w x => Q (w 0) (cns x fun i => w i.succ.succ) (w 1)) ?_).of_iff fun w => ?_
    · refine (h.app (σ := Fin.cons (fun w : Fin (n+3) → 𝔐.N => w 0) fun i w => w i.succ.succ.succ) (fun i => Fin.cases (.var 0) (fun i => .var _) i) (.var 1) (.var 2)).of_iff fun w => ?_
      exact iff_of_eq (congrArg (fun u => Q (w 1) u (w 2)) (funext fun i => Fin.cases rfl (fun _ => rfl) i))
    · exact exists_congr fun x => and_congr_left fun _ => (lt_succ_le _ _).symm
  cls v := by
    refine (Cls.ex (W := fun x S X => Q S (cns x v) X) fun x => h.cls (cns x v)).add ?_ ?_ ?_
    · rintro X (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · rw [E_all]; exact cj_ntru (.inl (by simp [Cj]))
      · rw [E_all, ng_Al]; exact cj_ntru (.inr (by simp [Dj]))
    · rintro P (⟨rfl, a⟩ | ⟨rfl, -⟩) c
      · obtain ⟨m, l, a⟩ := bd v a
        refine ⟨m, l, m, le_rfl, h.own _ _ _ (.inl ⟨?_, a⟩)⟩
        rw [E_all, sub_Al, part]
      · rw [E_all, ng_Al] at c; simp [Cj] at c
    · rintro P (⟨rfl, -⟩ | ⟨rfl, a⟩) c m
      · rw [E_all] at c; simp [Dj] at c
      · refine ⟨m, le_rfl, h.own _ _ _ (.inr ⟨?_, a m⟩)⟩
        rw [E_all, ng_Al, sub_Ex, num_ng, part]
  own _ _ _ := .inl

theorem nd_l (j : ℕ) (x y : 𝔐.N) : x ≤ nd j x y := (le_self_add.trans le_self_add).trans (Fnf.nd_ge j x y)
theorem nd_r (j : ℕ) (x y : 𝔐.N) : y ≤ nd j x y := (le_add_self.trans le_self_add).trans (Fnf.nd_ge j x y)
theorem cst_ge (x : 𝔐.N) : x ≤ cst x := nd_l _ _ _
theorem al_ge (x b : 𝔐.N) : b ≤ Al (ng (Eq' x (cst b))) := by
  rw [ng_Eq]; exact (cst_ge b).trans ((nd_r _ _ _).trans (nd_l _ _ _))
/-- The parts of s < t: the equations a + (m + 1) = b, one for each m. -/
def Pl (a b m X : 𝔐.N) : Prop := (X = Eq' (cst (a + (m + 1))) (cst b) ∧ a + (m + 1) ≠ b) ∨ (X = Ne' (cst (a + (m + 1))) (cst b) ∧ a + (m + 1) = b)
theorem fam_lt (s t : Syn.Tm n) : Fam V (s ≺ t) fun S v X => Own V (s ≺ t) v X ∨ ∃ m, m ≤ S ∧ Pl (Syn.ev s v) (Syn.ev t v) m X where
  sig := by
    refine (own_sig (.lt s t) (fun i => .var _) (.var _)).or ?_
    have f (t : Syn.Tm n) : Fn fun w : Fin (n+2) → 𝔐.N => Syn.ev t fun i => w i.succ.succ := ⟨Sig0.eq (.var 0) ((termFn t).subst fun i => .var _)⟩
    have p : Sig0 𝔐 fun w : Fin 4 → 𝔐.N => Pl (w 0) (w 1) (w 2) (w 3) := by unfold Pl; simp only [ne_eq]; gdd
    have q : Sig0 𝔐 fun w : Fin 4 → 𝔐.N => ∃ m, m ≤ w 0 ∧ Pl (w 1) (w 2) m (w 3) :=
      (Fn.exF (F := fun w : Fin 4 → 𝔐.N => w 0 + 1) (.add (.var 0) (.const 1)) (R := fun w m => Pl (w 1) (w 2) m (w 3)) (Sig0.fn (σ := ![fun w : Fin 5 → 𝔐.N => w 2, fun w => w 3, fun w => w 0, fun w => w 4]) (by intro i; fin_cases i; exacts [.var 2, .var 3, .var 0, .var 4]) p)).of_iff fun w => exists_congr fun m => and_congr_left fun _ => (lt_succ_le _ _).symm
    exact q.fn (σ := ![fun w : Fin (n+2) → 𝔐.N => w 0, fun w => Syn.ev s fun i => w i.succ.succ, fun w => Syn.ev t fun i => w i.succ.succ, fun w => w 1]) (by intro i; fin_cases i; exacts [.var 0, f s, f t, .var 1])
  cls v := by
    refine (Cls.ex (W := fun m _ X => Pl (Syn.ev s v) (Syn.ev t v) m X) fun m => lit_cls fun X u => ⟨_, _, u⟩).add ?_ ?_ ?_
    · rintro X (⟨rfl, -⟩ | ⟨rfl, -⟩)
      · rw [E_lt]; exact cj_ntru (.inr (by simp [Dj]))
      · rw [E_lt, ng_Ex]; exact cj_ntru (.inl (by simp [Cj]))
    · rintro P (⟨rfl, -⟩ | ⟨rfl, a⟩) c
      · rw [E_lt] at c; simp [Cj] at c
      · obtain ⟨m, e⟩ := (lt_iff _ _).mp a
        rw [_root_.add_assoc] at e; have e := e.symm
        refine ⟨m, ?_, m, le_rfl, .inr ⟨?_, e⟩⟩
        · rw [E_lt, ng_Ex]
          have l : m ≤ Syn.ev t v := by rw [← e]; exact le_self_add.trans le_add_self
          exact l.trans (al_ge _ _)
        · rw [E_lt, ng_Ex, sub_Al, num_ng, part_lt, ng_Eq]
    · rintro P (⟨rfl, a⟩ | ⟨rfl, -⟩) c m
      · refine ⟨m, le_rfl, .inl ⟨?_, fun e => a ?_⟩⟩
        · rw [E_lt, sub_Ex, part_lt]
        · exact (lt_iff _ _).mpr ⟨m, by rw [_root_.add_assoc]; exact e.symm⟩
      · rw [E_lt, ng_Ex] at c; simp [Dj] at c
  own _ _ _ := .inl

/-- The bound t of ∀x < t φ is a number in the code. -/
theorem ball_ge (v : Fin n → 𝔐.N) (t : Syn.Tm n) (φ : Fml Syn.Tm (n+1) k) : Syn.ev t v ≤ E v (φ.ball t) := by
  have T (j : ℕ) : cT (fun i => (Fin.cons (bnd 0) (fun i _ => nm (v i)) : Fin (n+1) → ℕ → 𝔐.N) i j) (up t) = cT (fun i => nm (v i)) t := cT_sub _ _ t
  have e : go (fun i => nm (v i)) (Fml.imp (Fml.lt v0 (up t)) φ) = ng (An (Ex' (Eq' (Ad (cT (fun i => (Fin.cons (bnd 0) (fun i _ => nm (v i)) : Fin (n+1) → ℕ → 𝔐.N) i 2) (v0 : Syn.Tm (n+1))) (Sc (bv (L 0)))) (cT (fun i => nm (v i)) t))) (ng (go (fun i => nm (v i)) φ))) := by rw [← T 2]; rfl
  rw [Fml.ball, E_all, e, ev_ng, ev_An, ev_Ex, ev_Eq, ev_cT, ng_An, ng_Ex, ng_Eq]
  exact (cst_ge _).trans ((nd_r _ _ _).trans ((nd_l _ _ _).trans ((nd_l _ _ _).trans (nd_l _ _ _))))

/-- **Each bounded formula has a family of sets of false formulas.** The set variables have to be empty, since `gc` reads them so. -/
theorem fam {θ : Fml Syn.Tm n k} (b : Bdd θ) : ∀ {V : Fin k → 𝔐.sets}, (∀ i, (V i).1 = ∅) → ∃ Q, Fam V θ Q := by
  induction b with
  | eq s t => exact fun _ => ⟨_, fam_eq s t⟩
  | lt s t => exact fun _ => ⟨_, fam_lt s t⟩
  | @mem n k t X =>
    intro V h
    have m (v : Fin n → 𝔐.N) : ¬ Sat (t ε X) v V := by rw [sat_mem, h X]; exact id
    refine ⟨fun _ v Y => Own V (t ε X) v Y, own_sig (.mem t X) (fun i => .var _) (.var _), fun v => lit_cls fun Y u => ⟨0, 0, .inr ⟨?_, rfl⟩⟩, fun _ _ _ => id⟩
    rcases u with ⟨e, -⟩ | ⟨-, k⟩
    · rw [e, E]; change Gtz.ev 0 (Ne' (cst 0) (cst 0)) = _; simp
    · exact absurd k (m v)
  | not _ a => exact fun h => (a h).imp fun _ q => fam_not q
  | and bφ bψ a b => intro V h; obtain ⟨Q, q⟩ := a h; obtain ⟨Q', q'⟩ := b h; exact ⟨_, fam_and bφ bψ q q'⟩
  | @ball n k t φ bφ a =>
    intro V h
    obtain ⟨Q, q⟩ := a h
    have b1 : Bdd (Fml.lt (v0 : Syn.Tm (n+1)) (up t) : Fml Syn.Tm (n+1) k) := .lt _ _
    have q' := fam_not (fam_and b1 (.not bφ) (fam_lt (V := V) v0 (up t)) (fam_not q))
    refine ⟨_, fam_all (fun hσ hF => own_sig (.ball t bφ) hσ hF) (fun v H => ?_) q'⟩
    have H' : ¬ Sat (φ.ball t) v V := H
    rw [sat_ball] at H'; push Not at H'
    obtain ⟨m, l, H'⟩ := H'
    refine ⟨m, l.le.trans (ball_ge v t φ), fun H => H' ?_⟩
    exact sat_imp.mp H (by rw [sat_lt, ev_up, ev_v0]; exact l)

/-! ### The theorem -/

/-- **What has a derivation is true**, for ∃x θ with θ bounded and the numerals of v, in a model of RCA₀ with the finite form of the tree theorem. Set variables are empty. -/
theorem dv_true (f : Ftm.Fin3 (𝔐 := 𝔐) Ftm.Tcf) {θ : Fml Syn.Tm (n+1) k} (b : Bdd θ) (h : ∀ i, (V i).1 = ∅) (v : Fin n → 𝔐.N) (d : Dv {gc (fun i => nm (v i)) θ.ex}) : Sat θ.ex v V := by
  by_contra H
  rw [sat_ex] at H; push Not at H
  obtain ⟨Q, q⟩ := fam b h
  have ee : E v θ.ex = Ex' (Gtz.ev 0 (go (fun i => nm (v i)) θ)) := E_ex v θ
  refine Sound.no_safe f (W := fun S X => X = E v θ.ex ∨ ∃ x, x ≤ S ∧ Q S (cns x v) X) ⟨?_, ?_⟩ ?_
  · refine (Cls.ex (W := fun x S X => Q S (cns x v) X) fun x => q.cls (cns x v)).add ?_ ?_ ?_
    · rintro X rfl; rw [ee]; exact cj_ntru (.inr (by simp [Dj]))
    · rintro P rfl c; rw [ee] at c; simp [Cj] at c
    · rintro P rfl c m
      exact ⟨m, le_rfl, q.own _ _ _ (.inl ⟨by rw [ee, sub_Ex, part], H m⟩)⟩
  · refine (Fn.eqF (.var 1) (.const _)).or ((Fn.exF (F := fun w : Fin 2 → 𝔐.N => w 0 + 1) (.add (.var 0) (.const 1)) (R := fun w x => Q (w 0) (cns x v) (w 1)) ?_).of_iff fun w => exists_congr fun x => and_congr_left fun _ => (lt_succ_le _ _).symm)
    refine (q.app (σ := Fin.cons (fun w : Fin 3 → 𝔐.N => w 0) fun i _ => v i) (fun i => Fin.cases (.var 0) (fun i => .const _) i) (.var 1) (.var 2)).of_iff fun w => ?_
    exact iff_of_eq (congrArg (fun u => Q (w 1) u (w 2)) (funext fun i => Fin.cases rfl (fun _ => rfl) i))
  · obtain ⟨d, hd, m⟩ := d
    exact ⟨d, hd, fun Y y => .inl (by rw [show Y = _ from m Y y, E])⟩
end
end LogicUnity.CrossRepo.WeakBase.Sound
#print axioms LogicUnity.CrossRepo.WeakBase.Sound.dv_true
