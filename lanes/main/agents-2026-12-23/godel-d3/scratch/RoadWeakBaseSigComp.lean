import LogicUnity.CrossRepo.RoadWeakBaseUnprovCode
import LogicUnity.CrossRepo.RoadWeakBasePitSen

/-!
# WEAK BASE: a true formula ∃x θ has a coded derivation (the third condition)

In every model of RCA₀, also for nonstandard numbers of the model. "Has a derivation" is `Dv {A}`: some coded derivation of the system PAT (`Der`) whose end sequent has no formula except A.

* `Gen`: the first condition with free variables: a formula without set variables that is true in all models of RCA₀ for all values has a derivation, for all closed codes in place of its variables. **It is a hypothesis of all the main theorems here.** The laws of arithmetic inside PAT are taken from it (`con`).
* `add_nm`, `mul_nm`: PAT derives nm x + nm y = nm (x+y) and nm x · nm y = nm (x·y), by Σ⁰₁ induction in the model. `val_nm`: a term at numerals is equal to the numeral of its value.
* `lt_nm`, `nlt_nm`, `ne_nm`: a < b, ¬ a < b, a ≠ b for numerals.
* **`bdd_comp`**: a bounded formula without set variables, at numerals, is derivable if it is true in the model, and its negation if it is false. The induction on the formula is outside the model; at ∀x < t there is one Σ⁰₁ induction inside.
* **`sig_comp`**: ∃x θ with θ bounded, true in the model, is derivable at the numerals of the values. `sig_comp_sent`: for sentences. `sig_comp_at`: for β(m), m a natural number.
* **`d3_of`**: B φ → B(B φ) is derivable in RCA₀ and in Peano arithmetic, for each B of that form that says "φ has a coded derivation" in every model of RCA₀.
-/

namespace LogicUnity.CrossRepo.WeakBase.Unprov
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Gtz.Std

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **What is true in all models of RCA₀ is derivable in PAT**, for formulas without set variables, at closed codes, in every model. -/
def Gen : Prop := ∀ {n : ℕ} (φ : Fml Syn.Tm n 0), Ar φ = true → (∀ (𝔑 : Model.{0}) [RCA0 𝔑] (v : Fin n → 𝔑.N), Sat φ v nil) →
  ∀ (𝔐 : Model.{0}) [RCA0 𝔐] (c : Fin n → 𝔐.N), (∀ i, Cd (c i)) → Dv {gc c φ}

variable {𝔐 : Model.{0}} [RCA0 𝔐] {n k : ℕ}

/-! ### Rules -/

section
variable {c : Fin n → 𝔐.N}
theorem fo_gc (h : ∀ i, Cd (c i)) (φ : Fml Syn.Tm n k) : Fo (gc c φ) := Hil.fo_fm (fm_gc h φ)
theorem dv_and {φ ψ : Fml Syn.Tm n k} (hc : ∀ i, Cd (c i)) (h : Dv {gc c φ}) (g : Dv {gc c ψ}) : Dv {gc c (φ ⋏ ψ)} :=
  (Dv.and (Γ := ∅) (A := gc c φ) (B := gc c ψ) (h.mono (by simp)) (g.mono (by simp)) (fm_gc hc (φ ⋏ ψ))).mono (by rw [gc_and, insert_empty_eq])
theorem dv_mp {φ ψ : Fml Syn.Tm n k} (hc : ∀ i, Cd (c i)) (h : Dv {gc c (φ ⟹ ψ)}) (g : Dv {gc c φ}) : Dv {gc c ψ} := by
  rw [Fml.imp, gc_not, gc_and, gc_not, ng_An, nn_gc] at h
  have q := Dv.impE (Γ := ∅) (h.mono (by simp)) (fo_gc hc φ) (fo_gc hc ψ)
  exact (Dv.cut (C := gc c φ) (Γ := {gc c ψ}) (g.mono (by simp)) (q.mono (by intro X; simp)) (fm_gc hc φ))
/-- **What follows in all models of RCA₀ from a derivable formula is derivable.** -/
theorem con (G : Gen) (φ ψ : Fml Syn.Tm n 0) (a : Ar φ = true) (b : Ar ψ = true) (hc : ∀ i, Cd (c i)) (h : Dv {gc c φ})
    (s : ∀ (𝔑 : Model.{0}) [RCA0 𝔑] (v : Fin n → 𝔑.N), Sat φ v nil → Sat ψ v nil) : Dv {gc c ψ} :=
  dv_mp hc (G (φ ⟹ ψ) (ar_and.mpr ⟨a, b⟩) (fun 𝔑 _ v => sat_imp.mpr (s 𝔑 v)) 𝔐 c hc) h
end

theorem dv_one {A : 𝔐.N} : Dv {A} ↔ ∃ e, Der e ∧ ∀ X, X < need e → Mem X (need e) → X = A :=
  exists_congr fun _ => and_congr_right fun _ => ⟨fun h X _ m => h X m, fun h X m => h X (mem_lt m) m⟩
/-- "If x ≤ B, then F(x) is derivable" is Σ⁰₁. -/
theorem sig_dv {F : 𝔐.N → 𝔐.N} (hF : Fn fun v : Fin 1 → 𝔐.N => F (v 0)) (B : 𝔐.N) : Sig1 𝔐 fun v : Fin 1 → 𝔐.N => v 0 ≤ B → Dv {F (v 0)} := by
  refine (Sig1.mk (R := fun (v : Fin 1 → 𝔐.N) e => v 0 < B + 1 → Der e ∧ ∀ X, X < need e → Mem X (need e) → X = F (v 0)) ?_).of_iff fun v => ?_
  · gdd [sig_der.ap1, fn_need.app1, sig_mem.ap2, hF.app1]
  · rw [dv_one, lt_succ_le]
    by_cases l : v 0 ≤ B
    · simp only [l, forall_const]
    · simp [l]
theorem dv_ind {F : 𝔐.N → 𝔐.N} (hF : Fn fun v : Fin 1 → 𝔐.N => F (v 0)) (B : 𝔐.N) (z : Dv {F 0}) (s : ∀ x, x < B → Dv {F x} → Dv {F (x + 1)}) (x : 𝔐.N) (l : x ≤ B) : Dv {F x} :=
  RCA0.induction (fun x => x ≤ B → Dv {F x}) (sig_dv hF B) (fun _ => z) (fun x h l => s x ((lt_succ_self x).trans_le l) (h ((lt_succ_self x).le.trans l))) x l

/-! ### Closed codes for one, two, … variables -/

section
variable {a b c d : 𝔐.N}
theorem cd1 (ha : Cd a) : ∀ i, Cd ((cns a nil : Fin 1 → 𝔐.N) i) := cd_cons (fun i => i.elim0) ha
theorem cd2 (ha : Cd a) (hb : Cd b) : ∀ i, Cd ((cns a (cns b nil) : Fin 2 → 𝔐.N) i) := cd_cons (cd1 hb) ha
theorem cd3 (ha : Cd a) (hb : Cd b) (hc : Cd c) : ∀ i, Cd ((cns a (cns b (cns c nil)) : Fin 3 → 𝔐.N) i) := cd_cons (cd2 hb hc) ha
theorem cd4 (ha : Cd a) (hb : Cd b) (hc : Cd c) (hd : Cd d) : ∀ i, Cd ((cns a (cns b (cns c (cns d nil))) : Fin 4 → 𝔐.N) i) := cd_cons (cd3 hb hc hd) ha
end

/-! ### Numerals -/

section
variable (G : Gen) (x y : 𝔐.N)
include G
theorem dv_refl {a : 𝔐.N} (h : Cd a) : Dv {Eq' a a} := G (n := 1) (.eq (.var 0) (.var 0)) rfl (fun _ _ _ => rfl) 𝔐 (cns a nil) (cd1 h)
/-- **nm x + nm y = nm (x + y)** has a derivation. -/
theorem add_nm : Dv {Eq' (Ad (nm x) (nm y)) (nm (x + y))} := by
  refine dv_ind (F := fun y => Eq' (Ad (nm x) (nm y)) (nm (x + y))) (by gdd [fn_nm.app1]) y ?_ (fun y _ h => ?_) y le_rfl
  · rw [nm_zero, _root_.add_zero]
    exact G (n := 1) (.eq (.add (.var 0) .zero) (.var 0)) rfl (fun 𝔑 _ v => _root_.add_zero (v 0)) 𝔐 (cns (nm x) nil) (cd1 (cd_nm x))
  · rw [nm_succ, ← add_assoc, nm_succ]
    exact (con G (n := 3) (c := cns (nm x) (cns (nm y) (cns (nm (x + y)) nil))) (.eq (.add (.var 0) (.var 1)) (.var 2)) (.eq (.add (.var 0) (.add (.var 1) .one)) (.add (.var 2) .one)) rfl rfl
      (cd3 (cd_nm _) (cd_nm _) (cd_nm _)) h fun 𝔑 _ v (e : v 0 + v 1 = v 2) => show v 0 + (v 1 + 1) = v 2 + 1 by rw [← add_assoc, e] :)
/-- **nm x · nm y = nm (x · y)** has a derivation. -/
theorem mul_nm : Dv {Eq' (Mu (nm x) (nm y)) (nm (x * y))} := by
  refine dv_ind (F := fun y => Eq' (Mu (nm x) (nm y)) (nm (x * y))) (by gdd [fn_nm.app1]) y ?_ (fun y _ h => ?_) y le_rfl
  · rw [MulZeroClass.mul_zero, nm_zero]
    exact G (n := 1) (.eq (.mul (.var 0) .zero) .zero) rfl (fun 𝔑 _ v => MulZeroClass.mul_zero (v 0)) 𝔐 (cns (nm x) nil) (cd1 (cd_nm x))
  · rw [nm_succ, mul_add, mul_one]
    have c := cd4 (cd_nm x) (cd_nm y) (cd_nm (x * y)) (cd_nm (x * y + x))
    exact (con G (n := 4) (.eq (.mul (.var 0) (.var 1)) (.var 2) ⋏ .eq (.add (.var 2) (.var 0)) (.var 3)) (.eq (.mul (.var 0) (.add (.var 1) .one)) (.var 3)) rfl rfl
      c (dv_and c h (add_nm G (x * y) x)) fun 𝔑 _ v (e : v 0 * v 1 = v 2 ∧ v 2 + v 0 = v 3) => show v 0 * (v 1 + 1) = v 3 by rw [mul_add, mul_one, e.1, e.2] :)
end

section
variable (G : Gen)
include G
/-- **A term at numerals is equal to the numeral of its value.** -/
theorem val_nm (v : Fin n → 𝔐.N) (t : Syn.Tm n) : Dv {Eq' (cT (fun i => nm (v i)) t) (nm (t.val v))} := by
  have C (t : Syn.Tm n) : Cd (cT (fun i => nm (v i)) t) := cd_cT (fun i => cd_nm _) t
  induction t with
  | var i => exact dv_refl G (cd_nm _)
  | zero => rw [show (Tm.zero : Syn.Tm n).val v = 0 from rfl, nm_zero]; exact dv_refl G cd_zero
  | one =>
    rw [show (Tm.one : Syn.Tm n).val v = 0 + 1 from (zero_add _).symm, nm_succ, nm_zero]
    exact G (n := 0) (.eq .one (.add .zero .one)) rfl (fun 𝔑 _ v => (zero_add (1 : 𝔑.N)).symm) 𝔐 nil fun i => i.elim0
  | add s t a b =>
    have c := cd_cons (cd4 (cd_nm (s.val v)) (C t) (cd_nm (t.val v)) (cd_nm (s.val v + t.val v))) (C s)
    exact (con G (n := 5) ((.eq (.var 0) (.var 1) ⋏ .eq (.var 2) (.var 3)) ⋏ .eq (.add (.var 1) (.var 3)) (.var 4)) (.eq (.add (.var 0) (.var 2)) (.var 4)) rfl rfl
      c (dv_and c (dv_and c a b) (add_nm G _ _)) fun 𝔑 _ v (e : (v 0 = v 1 ∧ v 2 = v 3) ∧ v 1 + v 3 = v 4) => show v 0 + v 2 = v 4 by rw [e.1.1, e.1.2, e.2] :)
  | mul s t a b =>
    have c := cd_cons (cd4 (cd_nm (s.val v)) (C t) (cd_nm (t.val v)) (cd_nm (s.val v * t.val v))) (C s)
    exact (con G (n := 5) ((.eq (.var 0) (.var 1) ⋏ .eq (.var 2) (.var 3)) ⋏ .eq (.mul (.var 1) (.var 3)) (.var 4)) (.eq (.mul (.var 0) (.var 2)) (.var 4)) rfl rfl
      c (dv_and c (dv_and c a b) (mul_nm G _ _)) fun 𝔑 _ v (e : (v 0 = v 1 ∧ v 2 = v 3) ∧ v 1 * v 3 = v 4) => show v 0 * v 2 = v 4 by rw [e.1.1, e.1.2, e.2] :)

/-- The code of s < t, for codes of closed terms. -/
noncomputable def Lq (s t : 𝔐.N) : 𝔐.N := gc (cns s (cns t nil)) (.lt (.var 0) (.var 1) : Fml Syn.Tm 2 0)
omit G in
theorem lq_eq {c : Fin n → 𝔐.N} (s t : Syn.Tm n) : gc c (.lt s t : Fml Syn.Tm n k) = Lq (cT c s) (cT c t) := by rw [Lq, gc_lt, gc_lt]; rfl
/-- **a < b** for numerals. -/
theorem lt_nm {a b : 𝔐.N} (h : a < b) : Dv {Lq (nm a) (nm b)} := by
  obtain ⟨d, rfl⟩ := (lt_iff _ _).mp h
  have c := cd3 (cd_nm a) (cd_nm (a + d + 1)) (cd_nm d)
  have q := add_nm G a (d + 1)
  rw [nm_succ, ← add_assoc] at q
  have := con G (n := 3) (.eq (.add (.var 0) (.add (.var 2) .one)) (.var 1)) (.lt (.var 0) (.var 1)) rfl rfl c q
    fun 𝔑 _ v (e : v 0 + (v 2 + 1) = v 1) => show v 0 < v 1 from (lt_iff _ _).mpr ⟨v 2, by rw [← e, add_assoc]⟩
  rwa [lq_eq] at this
/-- **¬ a < b** for numerals with b ≤ a. -/
theorem nlt_nm {a b : 𝔐.N} (h : b ≤ a) : Dv {ng (Lq (nm a) (nm b))} := by
  obtain ⟨d, rfl⟩ := exists_add_of_le h
  have c := cd3 (cd_nm (b + d)) (cd_nm b) (cd_nm d)
  have := con G (n := 3) (.eq (.add (.var 1) (.var 2)) (.var 0)) (∼(.lt (.var 0) (.var 1))) rfl rfl c (add_nm G b d)
    fun 𝔑 _ v (e : v 1 + v 2 = v 0) => show ¬ v 0 < v 1 from not_lt.mpr (e ▸ le_self_add)
  rwa [gc_not, lq_eq] at this
/-- The same for closed terms that are equal to numerals. -/
theorem lt_tm {s t a b : 𝔐.N} (hs : Cd s) (ht : Cd t) (p : Dv {Eq' s (nm a)}) (q : Dv {Eq' t (nm b)}) : (a < b → Dv {Lq s t}) ∧ (¬ a < b → Dv {ng (Lq s t)}) := by
  have c := cd4 hs ht (cd_nm a) (cd_nm b)
  have pq := dv_and (n := 4) (k := 0) (φ := .eq (.var 0) (.var 2)) (ψ := .eq (.var 1) (.var 3)) c p q
  constructor
  · intro h
    have := con G (n := 4) ((.eq (.var 0) (.var 2) ⋏ .eq (.var 1) (.var 3)) ⋏ .lt (.var 2) (.var 3)) (.lt (.var 0) (.var 1)) rfl rfl c (dv_and c pq (by rw [lq_eq]; exact lt_nm G h))
      fun 𝔑 _ v (e : (v 0 = v 2 ∧ v 1 = v 3) ∧ v 2 < v 3) => show v 0 < v 1 by rw [e.1.1, e.1.2]; exact e.2
    rwa [lq_eq] at this
  · intro h
    have := con G (n := 4) ((.eq (.var 0) (.var 2) ⋏ .eq (.var 1) (.var 3)) ⋏ ∼(.lt (.var 2) (.var 3))) (∼(.lt (.var 0) (.var 1))) rfl rfl c (dv_and c pq (by rw [gc_not, lq_eq]; exact nlt_nm G (not_lt.mp h)))
      fun 𝔑 _ v (e : (v 0 = v 2 ∧ v 1 = v 3) ∧ ¬ v 2 < v 3) => show ¬ v 0 < v 1 by rw [e.1.1, e.1.2]; exact e.2
    rwa [gc_not, lq_eq] at this
/-- **Equations and inequations** between closed terms that are equal to numerals. -/
theorem eq_tm {s t a b : 𝔐.N} (hs : Cd s) (ht : Cd t) (p : Dv {Eq' s (nm a)}) (q : Dv {Eq' t (nm b)}) : (a = b → Dv {Eq' s t}) ∧ (a ≠ b → Dv {ng (Eq' s t)}) := by
  have c := cd4 hs ht (cd_nm a) (cd_nm b)
  have pq := dv_and (n := 4) (k := 0) (φ := .eq (.var 0) (.var 2)) (ψ := .eq (.var 1) (.var 3)) c p q
  constructor
  · rintro rfl
    exact (con G (n := 4) ((.eq (.var 0) (.var 2) ⋏ .eq (.var 1) (.var 3)) ⋏ .eq (.var 2) (.var 3)) (.eq (.var 0) (.var 1)) rfl rfl c (dv_and c pq (dv_refl G (cd_nm a)))
      fun 𝔑 _ v (e : (v 0 = v 2 ∧ v 1 = v 3) ∧ v 2 = v 3) => show v 0 = v 1 by rw [e.1.1, e.1.2]; exact e.2 :)
  · intro h
    rcases lt_or_gt_of_ne h with h | h
    · exact (con G (n := 4) ((.eq (.var 0) (.var 2) ⋏ .eq (.var 1) (.var 3)) ⋏ .lt (.var 2) (.var 3)) (∼(.eq (.var 0) (.var 1))) rfl rfl c (dv_and c pq (by rw [lq_eq]; exact lt_nm G h))
        fun 𝔑 _ v (e : (v 0 = v 2 ∧ v 1 = v 3) ∧ v 2 < v 3) => show ¬ v 0 = v 1 by rw [e.1.1, e.1.2]; exact e.2.ne :)
    · exact (con G (n := 4) ((.eq (.var 0) (.var 2) ⋏ .eq (.var 1) (.var 3)) ⋏ .lt (.var 3) (.var 2)) (∼(.eq (.var 0) (.var 1))) rfl rfl c (dv_and c pq (by rw [lq_eq]; exact lt_nm G h))
        fun 𝔑 _ v (e : (v 0 = v 2 ∧ v 1 = v 3) ∧ v 3 < v 2) => show ¬ v 0 = v 1 by rw [e.1.1, e.1.2]; exact e.2.ne' :)
end

/-! ### The code of a formula as a function of the codes of its variables -/

/-- `Fn.nd` of `RoadWeakBaseGtzTrm`. -/
theorem fn_node {m : ℕ} {F H : (Fin m → 𝔐.N) → 𝔐.N} (j : ℕ) (h : Fn F) (k : Fn H) : Fn fun v => nd j (F v) (H v) := .cons (.const _) (.cons h k)
theorem fn_cT {m : ℕ} (t : Syn.Tm n) {e : (Fin m → 𝔐.N) → Fin n → 𝔐.N} (h : ∀ i, Fn fun w => e w i) : Fn fun w => cT (e w) t := by
  induction t with
  | var i => exact h i
  | zero | one => exact .const _
  | add _ _ a b => exact fn_node 4 a b
  | mul _ _ a b => exact fn_node 5 a b
theorem fn_cF {m : ℕ} (φ : Fml Syn.Tm n k) : ∀ {e : (Fin m → 𝔐.N) → Fin n → ℕ → 𝔐.N} (d : ℕ), (∀ i j, Fn fun w => e w i j) → Fn fun w => cF (e w) d φ := by
  induction φ with
  | eq s t => exact fun d h => fn_node 6 (fn_cT s fun i => h i d) (fn_cT t fun i => h i d)
  | lt s t => exact fun d h => fn_node 11 (fn_node 6 (fn_node 4 (fn_cT s fun i => h i _) (.const _)) (fn_cT t fun i => h i _)) (.const _)
  | mem => exact fun d h => .const _
  | not _ a => exact fun d h => fn_ng.app1 (a d h)
  | and _ _ a b => exact fun d h => fn_node 8 (a d h) (b d h)
  | all _ a =>
    intro e d h
    refine fn_node 10 (a (e := fun w => Fin.cons (bnd d) (e w)) (d+1) fun i j => ?_) (.const _)
    induction i using Fin.cases with
    | zero => exact .const _
    | succ i => exact h i j
  | allS _ a => exact fun d h => a d h

/-! ### Bounded formulas -/

theorem nm_cons (x : 𝔐.N) (v : Fin n → 𝔐.N) : (fun i => nm ((cns x v : Fin (n+1) → 𝔐.N) i)) = cns (nm x) fun i => nm (v i) := funext fun i => Fin.cases rfl (fun _ => rfl) i
theorem sat_upN' {𝔑 : Model.{0}} (φ : Fml Syn.Tm n k) (x : 𝔑.N) (v : Fin n → 𝔑.N) (V : Fin k → 𝔑.sets) : Sat φ.upN (cns x v) V ↔ Sat φ v V := sat_sub _ _ _ _ _
theorem ar_upN (φ : Fml Syn.Tm n k) (h : Ar φ = true) : Ar φ.upN = true := (ar_sub _ _ _).trans h
theorem cns_eta {α : Type} (v : Fin (n+1) → α) : v = cns (v 0) fun i => v i.succ := funext fun i => Fin.cases rfl (fun _ => rfl) i

/-- φ(x, v) in the variables x, b, v. -/
def wk (φ : Fml Syn.Tm (n+1) 0) : Fml Syn.Tm (n+2) 0 := φ.sub (Fin.cons (.var 0) fun i => .var i.succ.succ) id
theorem sat_wk {𝔑 : Model.{0}} (φ : Fml Syn.Tm (n+1) 0) (x b : 𝔑.N) (v : Fin n → 𝔑.N) : Sat (wk φ) (cns x (cns b v)) nil ↔ Sat φ (cns x v) nil := by
  refine (sat_sub φ _ _ _ _).trans (iff_of_eq (congrArg (Sat φ · _) (funext fun i => ?_)))
  exact Fin.cases rfl (fun _ => rfl) i
/-- ∀x < b φ(x, v) in the variables b, v. -/
def bl (φ : Fml Syn.Tm (n+1) 0) : Fml Syn.Tm (n+1) 0 := (wk φ).ball (.var 0)
theorem sat_bl {𝔑 : Model.{0}} (φ : Fml Syn.Tm (n+1) 0) (b : 𝔑.N) (v : Fin n → 𝔑.N) : Sat (bl φ) (cns b v) nil ↔ ∀ x, x < b → Sat φ (cns x v) nil :=
  sat_ball.trans (forall_congr' fun x => imp_congr Iff.rfl (sat_wk φ x b v))
theorem ar_bl {φ : Fml Syn.Tm (n+1) 0} (h : Ar φ = true) : Ar (bl φ) = true := ar_and.mpr ⟨rfl, (ar_sub _ _ _).trans h⟩

section
variable (G : Gen)
include G
/-- **The step for ∀x < b.** If φ(nm a) is derivable for all a < b, then so is ∀x < nm b φ(x). By Σ⁰₁ induction up to b. -/
theorem all_lt {φ : Fml Syn.Tm (n+1) 0} (a : Ar φ = true) {c : Fin n → 𝔐.N} (hc : ∀ i, Cd (c i)) {b : 𝔐.N} (h : ∀ x, x < b → Dv {gc (cns (nm x) c) φ}) : Dv {gc (cns (nm b) c) (bl φ)} := by
  refine dv_ind (F := fun x => gc (cns (nm x) c) (bl φ)) ?_ b ?_ (fun x l ih => ?_) b le_rfl
  · refine fn_cF (e := fun (w : Fin 1 → 𝔐.N) i _ => (cns (nm (w 0)) c : Fin (n+1) → 𝔐.N) i) _ 0 fun i j => ?_
    exact Fin.cases fn_nm (fun _ => .const _) i
  · refine con G (.eq (.var 0) .zero) (bl φ) rfl (ar_bl a) (cd_cons hc (cd_nm 0)) (by rw [gc_eq]; change Dv {Eq' (nm 0) (cst 0)}; rw [nm_zero]; exact dv_refl G cd_zero) fun 𝔑 _ v e => ?_
    rw [cns_eta v, sat_bl]
    intro x l; rw [show v 0 = 0 from e] at l; exact absurd l (RCA0.not_lt_zero x)
  · have hx := cd_cons hc (cd_nm x)
    have := con G (bl φ ⋏ φ) (bl φ).next (ar_and.mpr ⟨ar_bl a, a⟩) ((ar_sub _ _ _).trans (ar_bl a)) hx (dv_and hx ih (h x l)) fun 𝔑 _ v e => by
      rw [cns_eta v, sat_and, sat_bl] at e
      rw [cns_eta v, sat_next, sat_bl]
      intro y l
      rcases (RCA0.lt_succ _ _).mp l with l | rfl
      exacts [e.1 y l, e.2]
    rw [gc_next] at this
    rwa [nm_succ]

/-- **Bounded formulas without set variables**: derivable at numerals if true in the model, refutable if false. -/
theorem bdd_comp {θ : Fml Syn.Tm n k} (b : Bdd θ) (hk : k = 0) (v : Fin n → 𝔐.N) (V : Fin k → 𝔐.sets) :
    (Sat θ v V → Dv {gc (fun i => nm (v i)) θ}) ∧ (¬ Sat θ v V → Dv {ng (gc (fun i => nm (v i)) θ)}) := by
  have C {n : ℕ} (v : Fin n → 𝔐.N) : ∀ i, Cd (nm (v i)) := fun i => cd_nm _
  induction b with
  | eq s t => exact eq_tm G (cd_cT (C v) s) (cd_cT (C v) t) (val_nm G v s) (val_nm G v t)
  | lt s t => rw [lq_eq]; exact lt_tm G (cd_cT (C v) s) (cd_cT (C v) t) (val_nm G v s) (val_nm G v t)
  | mem t X => subst hk; exact X.elim0
  | not _ a => rw [gc_not, nn_gc]; exact ⟨(a hk v V).2, fun h => (a hk v V).1 (not_not.mp h)⟩
  | @and n k φ ψ p q a b =>
    subst hk
    obtain rfl := nil_eq V
    refine ⟨fun h => dv_and (C v) ((a rfl v _).1 h.1) ((b rfl v _).1 h.2), fun h => ?_⟩
    have ap := Fnf.Pit.ar_bdd p rfl
    have aq := Fnf.Pit.ar_bdd q rfl
    rw [← gc_not]
    rcases not_and_or.mp h with h | h
    · exact (con G (∼φ) (∼(φ ⋏ ψ)) ap (ar_and.mpr ⟨ap, aq⟩) (C v) ((a rfl v _).2 h) fun 𝔑 _ w e g => e g.1 :)
    · exact (con G (∼ψ) (∼(φ ⋏ ψ)) aq (ar_and.mpr ⟨ap, aq⟩) (C v) ((b rfl v _).2 h) fun 𝔑 _ w e g => e g.2 :)
  | @ball n k t φ p a =>
    subst hk
    obtain rfl := nil_eq V
    have ap := Fnf.Pit.ar_bdd p rfl
    have ab : Ar (φ.ball t) = true := ar_and.mpr ⟨rfl, ap⟩
    have T (x : 𝔐.N) : cT (cns (nm x) fun i => nm (v i)) (up t) = cT (fun i => nm (v i)) t := cT_sub _ _ t
    have tv := val_nm G v t
    have ih (x : 𝔐.N) := a rfl (cns x v) nil
    simp only [nm_cons] at ih
    constructor
    · intro h
      have hB := cd_cons (C v) (cd_nm (t.val v))
      have q := all_lt G ap (C v) fun x l => (ih x).1 (sat_ball.mp h x l)
      have := con G (bl φ ⋏ .eq (up t) (.var 0)) (φ.ball t).upN (ar_and.mpr ⟨ar_bl ap, rfl⟩) (ar_upN _ ab) hB (dv_and hB q (by rw [gc_eq, T]; exact tv)) fun 𝔑 _ w e => by
        rw [cns_eta w, sat_and, sat_bl, sat_eq, ev_up] at e
        rw [cns_eta w, sat_upN', sat_ball, e.2]
        exact e.1
      rwa [gc_upN] at this
    · intro h
      rw [sat_ball] at h; push Not at h
      obtain ⟨x, l, h⟩ := h
      have hx := cd_cons (C v) (cd_nm x)
      have l' := (lt_tm G (cd_nm x) (cd_cT (C v) t) (dv_refl G (cd_nm x)) tv).1 l
      have := con G (.lt (.var 0) (up t) ⋏ ∼φ) (∼(φ.ball t).upN) (ar_and.mpr ⟨rfl, ap⟩) (ar_upN _ ab) hx (dv_and hx (by rw [lq_eq, T]; exact l') ((ih x).2 h)) fun 𝔑 _ w e => by
        rw [cns_eta w, sat_and, sat_lt, ev_up, sat_not] at e
        rw [cns_eta w, sat_not, sat_upN', sat_ball]
        exact fun g => e.2 (g _ e.1)
      rwa [gc_not, gc_upN] at this

/-- **The third condition, on formulas ∃x θ with θ bounded and without set variables**, in every model of RCA₀: if it is true at v in the model, then the formula with the numerals of v has a coded derivation in the model. -/
theorem sig_comp {θ : Fml Syn.Tm (n+1) 0} (b : Bdd θ) (v : Fin n → 𝔐.N) (h : Sat θ.ex v nil) : Dv {gc (fun i => nm (v i)) θ.ex} := by
  obtain ⟨x, h⟩ := sat_ex.mp h
  have q := (bdd_comp G b rfl (cns x v) nil).1 h
  rw [nm_cons] at q
  have a := Fnf.Pit.ar_bdd b rfl
  have := con G θ θ.ex.upN a (ar_upN θ.ex a) (cd_cons (fun i => cd_nm (v i)) (cd_nm x)) q fun 𝔑 _ w e => by
    rw [cns_eta w] at e ⊢
    rw [sat_upN', sat_ex]; exact ⟨_, e⟩
  rwa [gc_upN] at this
/-- For a sentence ∃x θ. -/
theorem sig_comp_sent {θ : Fml Syn.Tm 1 0} (b : Bdd θ) (h : Syn.Tru 𝔐 θ.ex) : Dv {(cS θ.ex : 𝔐.N)} :=
  (iff_of_eq (congrArg (fun c : Fin 0 → 𝔐.N => Dv {gc c θ.ex}) (nil_eq _))).mp (sig_comp G b (nil : Fin 0 → 𝔐.N) h)
/-- For β(m), β = ∃x θ with θ bounded, m the numeral of a natural number. -/
theorem sig_comp_at {θ : Fml Syn.Tm 2 0} (b : Bdd θ) (m : ℕ) (h : Syn.Tru 𝔐 (θ.ex.at (nT m))) : Dv {(cS (θ.ex.at (nT m)) : 𝔐.N)} :=
  sig_comp_sent G (θ := θ.sub (lft (Fin.cons (nT m) Tm.var)) id) (b.sub _ _) h
end

/-! ### The third condition for a provability predicate -/

/-- **The third condition**, in the form of `Cond.D3`, over RCA₀ and over Peano arithmetic: for each B with B φ of the form ∃x θ, θ bounded, that says in each model of RCA₀ "φ has a coded derivation". Hypothesis: `Gen`. -/
theorem d3_of (G : Gen) {B : Sentence → Sentence} (sh : ∀ φ, ∃ θ : Fml Syn.Tm 1 0, Bdd θ ∧ B φ = θ.ex) (sp : ∀ (𝔑 : Model.{0}) [RCA0 𝔑] φ, Syn.Tru 𝔑 (B φ) ↔ Dv {(cS φ : 𝔑.N)}) (φ : Sentence) :
    Prv RCA (B φ ⟹ B (B φ)) ∧ Prv PAx (B φ ⟹ B (B φ)) := by
  have r : Prv RCA (B φ ⟹ B (B φ)) := Fnf.Pit.prv_impl fun 𝔑 _ h => by
    rw [sp 𝔑 (B φ)]
    obtain ⟨θ, b, e⟩ := sh φ
    rw [e] at h ⊢
    exact sig_comp_sent G b h
  have a (φ : Sentence) : Ar (B φ) = true := by
    obtain ⟨θ, b, e⟩ := sh φ
    have := Fnf.Pit.ar_bdd b rfl
    rw [e]; exact this
  exact ⟨r, cons_rca r (ar_and.mpr ⟨a _, a _⟩)⟩
end LogicUnity.CrossRepo.WeakBase.Unprov
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.sig_comp
#print axioms LogicUnity.CrossRepo.WeakBase.Unprov.d3_of
