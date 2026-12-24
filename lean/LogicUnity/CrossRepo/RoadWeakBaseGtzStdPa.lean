import LogicUnity.CrossRepo.RoadWeakBaseGtzStdTr

/-!
# WEAK BASE: what the usual Peano arithmetic derives, PAT derives

* `Dv Γ`: some derivation d of PAT has all formulas of its end sequent in Γ. `Dv.or`, `Dv.and`, `Dv.exi`, `Dv.all`, `Dv.ind`, `Dv.cut`, `Dv.ax`: the rules in this form; weakening is `Dv.mono`.
* `idn`: A, ¬A for the code A of every formula.
* **`pa_pat`: if `UsualPa.PA φ`, there is d with `Der d` whose end sequent contains at most the code of φ.** One case for each axiom and rule of the reference.
* **`pa_bot_pat`: if the usual system derives ⊥, PAT has a derivation with empty end sequent.**

Both in every model of RCA₀, so in particular on ℕ. The converse, that PAT derives no more than the usual system, is not claimed.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gtz.Std
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Gtz RCA0
open FirstOrder FirstOrder.Language
open LogicUnity.CrossRepo.UsualPa (LA Form Form1 PA)
variable {𝔐 : Model.{u}} [RCA0 𝔐]

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- **PAT derives Γ**: some derivation has all formulas of its end sequent in Γ. -/
def Dv (Γ : Set 𝔐.N) : Prop := ∃ d, Der d ∧ ∀ X, Mem X (need d) → X ∈ Γ

namespace Dv
variable {Γ Δ : Set 𝔐.N} {A B C s t u v a : 𝔐.N}
theorem mono (h : Dv Γ) (k : Γ ⊆ Δ) : Dv Δ := by obtain ⟨d, h, m⟩ := h; exact ⟨d, h, fun X x => k (m X x)⟩
theorem ax (j : ℕ) (hj : Ix (L j : 𝔐.N)) (hs : Tm 0 s) (ht : Tm 0 t) (hu : Tm 0 u) (hv : Tm 0 v) (h : ∀ X, Mem X (axl (L j) s t u v) → X ∈ Γ) : Dv Γ :=
  ⟨dAx (L j) s t u v, der_ax.mpr ⟨hj, hs, ht, hu, hv⟩, fun X m => h X (by rwa [need_ax] at m)⟩
theorem orl (h : Dv (insert A Γ)) (f : Fm 0 (Or' A B)) : Dv (insert (Or' A B) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dOr 0 A B d, der_or.mpr ⟨.inl rfl, f, h⟩, fun X x => ?_⟩
  rcases need_or.mp x with e | ⟨x, n⟩
  · exact .inl e
  · rw [if_pos rfl] at n; exact .inr ((m X x).resolve_left n)
theorem orr (h : Dv (insert B Γ)) (f : Fm 0 (Or' A B)) : Dv (insert (Or' A B) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dOr 1 A B d, der_or.mpr ⟨.inr rfl, f, h⟩, fun X x => ?_⟩
  rcases need_or.mp x with e | ⟨x, n⟩
  · exact .inl e
  · rw [if_neg one_ne] at n; exact .inr ((m X x).resolve_left n)
theorem or (h : Dv (insert A (insert B Γ))) (f : Fm 0 (Or' A B)) : Dv (insert (Or' A B) Γ) :=
  (((h.orl f).mono (Set.insert_comm _ _ _).subset).orr f).mono (by simp)
theorem and (h : Dv (insert A Γ)) (k : Dv (insert B Γ)) (f : Fm 0 (An A B)) : Dv (insert (An A B) Γ) := by
  obtain ⟨d, h, m⟩ := h
  obtain ⟨e, k, n⟩ := k
  refine ⟨dAnd A B d e, der_and.mpr ⟨f, h, k⟩, fun X x => ?_⟩
  rcases need_and.mp x with e | ⟨x, q⟩ | ⟨x, q⟩
  exacts [.inl e, .inr ((m X x).resolve_left q), .inr ((n X x).resolve_left q)]
theorem exi (h : Dv (insert (ins t 0 A) Γ)) (f : Fm 0 (Ex' A)) (ht : Tm 0 t) : Dv (insert (Ex' A) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dEx A t d, der_ex.mpr ⟨f, ht, h⟩, fun X x => ?_⟩
  rcases need_exi.mp x with e | ⟨x, q⟩
  exacts [.inl e, .inr ((m X x).resolve_left q)]
theorem all (h : Dv (insert (ins (fv a) 0 A) Γ)) (f : Fm 0 (Al A)) (oA : ¬ Oc a A) (o : ∀ X ∈ Γ, ¬ Oc a X) : Dv (insert (Al A) Γ) := by
  obtain ⟨d, h, m⟩ := h
  refine ⟨dAl A a d, der_all.mpr ⟨f, h, oA, fun X x q => o X ((m X x).resolve_left q)⟩, fun X x => ?_⟩
  rcases need_all.mp x with e | ⟨x, q⟩
  exacts [.inl e, .inr ((m X x).resolve_left q)]
theorem ind (h : Dv (insert (ins (cst 0) 0 A) Γ)) (k : Dv (insert (ng (ins (fv a) 0 A)) (insert (ins (Sc (fv a)) 0 A) Γ))) (f : Fm 1 A) (ht : Tm 0 t) (oA : ¬ Oc a A)
    (o : ∀ X ∈ Γ, ¬ Oc a X) : Dv (insert (ins t 0 A) Γ) := by
  obtain ⟨d, h, m⟩ := h
  obtain ⟨e, k, n⟩ := k
  refine ⟨dInd A a t d e, der_ind.mpr ⟨f, ht, h, k, oA, fun X x q q' => o X (((n X x).resolve_left q).resolve_left q')⟩, fun X x => ?_⟩
  rcases need_ind.mp x with e | ⟨x, q⟩ | ⟨x, q, q'⟩
  exacts [.inl e, .inr ((m X x).resolve_left q), .inr (((n X x).resolve_left q).resolve_left q')]
theorem cut (h : Dv (insert C Γ)) (k : Dv (insert (ng C) Γ)) (f : Fm 0 C) : Dv Γ := by
  obtain ⟨d, h, m⟩ := h
  obtain ⟨e, k, n⟩ := k
  refine ⟨dCut C d e, der_cut.mpr ⟨f, h, k⟩, fun X x => ?_⟩
  rcases need_cut.mp x with ⟨x, q⟩ | ⟨x, q⟩
  exacts [(m X x).resolve_left q, (n X x).resolve_left q]
theorem empty (h : Dv (∅ : Set 𝔐.N)) : ∃ d : 𝔐.N, Der d ∧ need d = 0 := by
  obtain ⟨d, h, m⟩ := h
  exact ⟨d, h, nil_iff.mpr fun X x => m X x⟩
end Dv

/-! ### A, ¬A -/

/-- What is used of the code c of a term without bound variables. -/
structure Cd (c : 𝔐.N) : Prop where
  tm : ∀ j : ℕ, Tm (L j) c
  ins : ∀ s k, ins s k c = c
theorem cd_fv (a : 𝔐.N) : Cd (fv a) := ⟨fun _ => tm_fv, fun _ _ => ins_fv _ _ _⟩
theorem cd_zero : Cd (cst 0 : 𝔐.N) := ⟨fun _ => tm_zero, fun _ _ => ins_cst _ _ _⟩
theorem Cd.succ {c : 𝔐.N} (h : Cd c) : Cd (Sc c) := ⟨fun j => tm_Sc.mpr (h.tm j), fun s k => by rw [ins_Sc, h.ins]⟩
theorem cd_ct (t : LA.Term ℕ) : Cd (ct t : 𝔐.N) := ⟨fun _ => tm_ct t _, fun _ _ => ins_tT (fun _ => ins_fv _ _ _) t⟩
theorem Cd.tm0 {c : 𝔐.N} (h : Cd c) : Tm 0 c := by have := h.tm 0; rwa [L_zero] at this

section
variable (s t : LA.Term ℕ)
theorem ct_O : (ct UsualPa.O : 𝔐.N) = cst 0 := rfl
theorem ct_S : (ct (UsualPa.S s) : 𝔐.N) = Sc (ct s) := rfl
theorem ct_plus : (ct (UsualPa.plus s t) : 𝔐.N) = Ad (ct s) (ct t) := rfl
theorem ct_times : (ct (UsualPa.times s t) : 𝔐.N) = Mu (ct s) (ct t) := rfl
end

/-- **A, ¬A**, by induction on the formula, with a new variable at each quantifier. -/
theorem idn {n : ℕ} (φ : LA.BoundedFormula ℕ n) : ∀ {b : Fin n → 𝔐.N}, (∀ i, Cd (b i)) → Dv {tF e0 (fun i _ => b i) 0 φ, ng (tF e0 (fun i _ => b i) 0 φ)} := by
  induction φ with
  | falsum =>
    intro b h
    exact Dv.ax (s := cst 0) (t := cst 0) (u := cst 0) (v := cst 0) 0 (.inl rfl) tm_zero tm_zero tm_zero tm_zero fun X m => by simp [axl, tF] at m ⊢; tauto
  | equal t t' =>
    intro b h
    have q : ∀ x : ℕ ⊕ Fin _, Tm (L 0 : 𝔐.N) (Sum.elim (fun a => e0 a 0) (fun i => b i) x) := by rintro (a | i); exacts [tm_fv, (h i).tm 0]
    have q := fun t => tm_tT q t
    rw [L_zero] at q
    exact Dv.ax (s := _) (t := _) (u := cst 0) (v := cst 0) 0 (.inl rfl) (q t) (q t') tm_zero tm_zero fun X m => by simpa [axl, tF] using m
  | rel R => exact R.elim
  | imp f g hf hg =>
    intro b h
    have F := fun φ => fm_tF (𝔐 := 𝔐) (e := e0) (b := fun i _ => b i) (d := 0) φ (fun _ _ _ => tm_fv) fun i j _ => (h i).tm j
    simp only [L_zero] at F
    have hf := hf h; have hg := hg h
    simp only [tF, ng_Or, ng_ng_tF]
    refine Dv.or (Γ := {_}) ?_ (fm_Or.mpr ⟨(F f).2, (F g).1⟩)
    refine (Dv.and (hf.mono (Δ := insert _ {ng (tF e0 (fun i _ => b i) 0 f), tF e0 (fun i _ => b i) 0 g}) (by intro X; simp; tauto)) (hg.mono (by intro X; simp; tauto)) (fm_An.mpr ⟨(F f).1, (F g).2⟩)).mono (by intro X; simp; tauto)
  | @all n f hf =>
    intro b h
    let F : 𝔐.N := tF e0 (Fin.snoc (fun i _ => b i) (lv 0)) 1 f
    let a : 𝔐.N := F + ng F
    have o1 : ¬ Oc a F := fun o => (oc_lt o).not_ge le_self_add
    have o2 : ¬ Oc a (ng F) := fun o => (oc_lt o).not_ge le_add_self
    have fF := fm_tF (𝔐 := 𝔐) (e := e0) (b := fun i _ => b i) (d := 0) f.all (fun _ _ _ => tm_fv) fun i j _ => (h i).tm j
    rw [L_zero] at fF
    have I : ins (fv a) (L 0) F = tF e0 (fun i _ => (Fin.snoc b (fv a) : Fin (n+1) → 𝔐.N) i) 0 f ∧ ins (fv a) (L 0) (ng F) = ng (tF e0 (fun i _ => (Fin.snoc b (fv a) : Fin (n+1) → 𝔐.N) i) 0 f) := by
      refine ins_tF f (fun _ _ _ => ins_fv _ _ _) fun i j _ => ?_
      induction i using Fin.lastCases with
      | last => simp only [Fin.snoc_last]; exact ins_bv_same _ _
      | cast i => simp only [Fin.snoc_castSucc]; exact (h i).ins _ _
    rw [L_zero] at I
    have D := hf (b := Fin.snoc b (fv a)) (snoc_forall h (cd_fv a))
    rw [← I.2, ← I.1] at D
    have g : tF e0 (fun i _ => b i) 0 f.all = Al F := rfl
    rw [g] at fF ⊢
    rw [ng_Al] at fF ⊢
    have E := Dv.exi (A := ng F) (Γ := {ins (fv a) 0 F}) (D.mono (by intro X; simp; tauto)) fF.2 tm_fv
    exact Dv.all (Γ := {Ex' (ng F)}) (E.mono (by intro X; simp; tauto)) fF.1 o1 fun X hX => by rw [Set.mem_singleton_iff.mp hX, oc_Ex]; exact o2

/-- What is used of the code A of a formula. -/
structure Fo (A : 𝔐.N) : Prop where
  f : Fm 0 A
  g : Fm 0 (ng A)
  nn : ng (ng A) = A
  idn : Dv {A, ng A}
theorem fo_co (ψ : Form) : Fo (co ψ : 𝔐.N) := by
  refine ⟨(fm_co ψ).1, (fm_co ψ).2, ng_ng_tF ψ, ?_⟩
  have := Std.idn (𝔐 := 𝔐) ψ (b := fun i => i.elim0) fun i => i.elim0
  have e : (fun (i : Fin 0) (_ : ℕ) => (i.elim0 : 𝔐.N)) = fun i => i.elim0 := funext fun i => i.elim0
  rwa [e] at this
theorem fo_cl (φ : Form1) {c : 𝔐.N} (h : Cd c) : Fo (cl φ c) := ⟨(fm_cl φ h.tm).1, (fm_cl φ h.tm).2, ng_ng_tF φ, Std.idn φ fun _ => h⟩

section
variable {Γ : Set 𝔐.N} {A B : 𝔐.N}
theorem Fo.fimp (a : Fo A) (b : Fo B) : Fm 0 (Or' (ng A) B) := fm_Or.mpr ⟨a.g, b.f⟩
/-- → on the right. -/
theorem Dv.impI (h : Dv (insert (ng A) (insert B Γ))) (a : Fo A) (b : Fo B) : Dv (insert (Or' (ng A) B) Γ) := h.or (a.fimp b)
/-- → on the left. -/
theorem Dv.impL (h : Dv (insert A Γ)) (k : Dv (insert (ng B) Γ)) (a : Fo A) (b : Fo B) : Dv (insert (ng (Or' (ng A) B)) Γ) := by
  rw [ng_Or, a.nn]; exact h.and k (fm_An.mpr ⟨a.f, b.g⟩)
/-- From A → B to ¬A, B. -/
theorem Dv.impE (h : Dv (insert (Or' (ng A) B) Γ)) (a : Fo A) (b : Fo B) : Dv (insert (ng A) (insert B Γ)) := by
  refine Dv.cut (C := Or' (ng A) B) (h.mono (by intro X; simp; tauto)) (Dv.impL ?_ ?_ a b) (a.fimp b)
  · exact a.idn.mono (by intro X; simp; tauto)
  · exact b.idn.mono (by intro X; simp; tauto)
end

/-! ### The theorem -/

/-- **What the usual Peano arithmetic derives, PAT derives.** -/
theorem pa_dv {φ : Form} (h : PA φ) : Dv {(co φ : 𝔐.N)} := by
  have F := fun ψ => fo_co (𝔐 := 𝔐) ψ
  have T := fun t => (cd_ct (𝔐 := 𝔐) t).tm0
  induction h with
  | k1a φ ψ =>
    refine (Dv.impI (Γ := ∅) ?_ (F φ) (F (ψ.imp φ))).mono (by simp [co_imp])
    refine (Dv.impI (Γ := {ng (co φ)}) ?_ (F ψ) (F φ)).mono (by intro X; simp [co_imp]; tauto)
    exact (F φ).idn.mono (by intro X; simp; tauto)
  | k1b φ ψ χ =>
    refine (Dv.impI (Γ := ∅) ?_ (F (φ.imp ψ)) (F ((φ.imp (ψ.imp χ)).imp (φ.imp χ)))).mono (by simp [co_imp])
    refine (Dv.impI (Γ := {ng (co (φ.imp ψ))}) ?_ (F (φ.imp (ψ.imp χ))) (F (φ.imp χ))).mono (by intro X; simp [co_imp]; tauto)
    refine (Dv.impI (Γ := {ng (co (φ.imp ψ)), ng (co (φ.imp (ψ.imp χ)))}) ?_ (F φ) (F χ)).mono (by intro X; simp [co_imp]; tauto)
    refine (Dv.impL (Γ := {ng (co (φ.imp (ψ.imp χ))), ng (co φ), co χ}) ?_ ?_ (F φ) (F ψ)).mono (by intro X; simp [co_imp]; tauto)
    · exact (F φ).idn.mono (by intro X; simp; tauto)
    refine (Dv.impL (Γ := {ng (co ψ), ng (co φ), co χ}) ?_ ?_ (F φ) (F (ψ.imp χ))).mono (by intro X; simp [co_imp]; tauto)
    · exact (F φ).idn.mono (by intro X; simp; tauto)
    refine (Dv.impL (Γ := {ng (co ψ), ng (co φ), co χ}) ?_ ?_ (F ψ) (F χ)).mono (by intro X; simp [co_imp])
    · exact (F ψ).idn.mono (by intro X; simp; tauto)
    · exact (F χ).idn.mono (by intro X; simp; tauto)
  | @k2 φ ψ _ _ a b =>
    have b := Dv.impE (Γ := ∅) (b.mono (by simp [co_imp])) (F φ) (F ψ)
    exact Dv.cut (C := co φ) (a.mono (by intro X; simp; tauto)) (b.mono (by intro X; simp)) (F φ).f
  | k8 φ =>
    refine (Dv.impI (Γ := ∅) ?_ (F ((φ.imp ⊥).imp ⊥)) (F φ)).mono (by simp [co_imp])
    refine (Dv.impL (Γ := {co φ}) ?_ ?_ (F (φ.imp ⊥)) (F ⊥)).mono (by intro X; simp [co_imp])
    · refine (Dv.impI (Γ := {co φ}) ?_ (F φ) (F ⊥)).mono (by intro X; simp [co_imp])
      exact (F φ).idn.mono (by intro X; simp; tauto)
    · rw [co_bot, ng_Ne]
      exact Dv.ax (s := cst 0) (t := cst 0) (u := cst 0) (v := cst 0) 1 (by simp [Ix]) tm_zero tm_zero tm_zero tm_zero fun X m => by simp [axl] at m ⊢; tauto
  | @k9 ψ φ a oψ oφ _ ih =>
    rw [co_imp, co_inst] at ih
    have ih := Dv.impE (Γ := ∅) (ih.mono (by simp)) (F ψ) (fo_cl φ (cd_ct (UsualPa.x a)))
    refine (Dv.impI (Γ := ∅) ?_ (F ψ) (F φ.all)).mono (by simp [co_imp])
    rw [← (ins_op φ _).1] at ih
    rw [co_all]
    refine (Dv.all (a := L a) (A := op φ) (Γ := {ng (co ψ)}) (ih.mono ?_) ?_ (oc_op φ oφ).1 ?_).mono (by intro X; simp; tauto)
    · intro X; simp [ct, tT]; tauto
    · rw [← co_all]; exact (F _).f
    · intro X hX; rw [Set.mem_singleton_iff.mp hX]; exact (oc_co ψ oψ).2
  | k10 φ t =>
    refine (Dv.impI (Γ := ∅) ?_ (F φ.all) (F (UsualPa.inst φ t))).mono (by simp [co_imp])
    have g := (F φ.all).g
    rw [co_all, ng_Al] at g ⊢
    rw [co_inst]
    refine (Dv.exi (t := ct t) (A := ng (op φ)) (Γ := {cl φ (ct t)}) ?_ g (T t)).mono (by intro X; simp)
    rw [(ins_op φ _).2]
    exact (fo_cl φ (cd_ct t)).idn.mono (by intro X; simp; tauto)
  | k13 φ =>
    let B : Form1 := φ.imp (UsualPa.next φ)
    refine (Dv.impI (Γ := ∅) ?_ (F (UsualPa.inst φ UsualPa.O)) (F ((B.all : Form).imp φ.all))).mono (by simp [co_imp, B])
    refine (Dv.impI (Γ := {ng (co (UsualPa.inst φ UsualPa.O))}) ?_ (F B.all) (F φ.all)).mono (by intro X; simp [co_imp]; tauto)
    have g := (F B.all).g
    rw [co_all, ng_Al] at g ⊢
    rw [co_all, co_inst]
    change Dv (insert (Ex' (ng (op B))) (insert (Al (op φ)) {ng (cl φ (cst 0))}))
    let a : 𝔐.N := op φ + Ex' (ng (op B)) + ng (cl φ (cst 0))
    have o1 : ¬ Oc a (op φ) := fun o => (oc_lt o).not_ge (le_self_add.trans le_self_add)
    have o2 : ∀ X ∈ ({Ex' (ng (op B)), ng (cl φ (cst 0))} : Set 𝔐.N), ¬ Oc a X := by
      rintro X (rfl | rfl) o
      · exact (oc_lt o).not_ge (le_add_self.trans le_self_add)
      · exact (oc_lt o).not_ge le_add_self
    have c := cd_fv (𝔐 := 𝔐) a
    refine (Dv.all (a := a) (A := op φ) (Γ := {Ex' (ng (op B)), ng (cl φ (cst 0))}) ?_ (by rw [← co_all]; exact (F _).f) o1 o2).mono (by intro X; simp; tauto)
    refine Dv.ind (a := a) (t := fv a) ?_ ?_ (fm_op φ).1 tm_fv o1 o2
    · rw [(ins_op φ _).1]; exact (fo_cl φ cd_zero).idn.mono (by intro X; simp; tauto)
    · rw [(ins_op φ _).1, (ins_op φ _).1]
      refine (Dv.exi (t := fv a) (A := ng (op B)) (Γ := {ng (cl φ (fv a)), cl φ (Sc (fv a))}) ?_ g tm_fv).mono (by intro X; simp; tauto)
      rw [(ins_op B _).2]
      change Dv (insert (ng (Or' (ng (cl φ (fv a))) (cl (UsualPa.next φ) (fv a)))) _)
      rw [cl_next]
      exact Dv.impL ((fo_cl φ c).idn.mono (by intro X; simp; tauto)) ((fo_cl φ c.succ).idn.mono (by intro X; simp; tauto)) (fo_cl φ c) (fo_cl φ c.succ)
  | k14 s t =>
    refine (Dv.impI (Γ := ∅) ?_ (F ((UsualPa.S s).equal (UsualPa.S t))) (F (s.equal t))).mono (by simp [co_imp])
    rw [co_equal, co_equal, ng_Eq]
    exact Dv.ax 7 (by simp [Ix]) (T s) (T t) tm_zero tm_zero fun X m => by simpa [axl, ct_S, ct_plus, ct_times, ct_O] using m
  | k15 s =>
    refine (Dv.impI (Γ := ∅) ?_ (F ((UsualPa.S s).equal UsualPa.O)) (F ⊥)).mono (by simp [co_imp])
    rw [co_equal, ng_Eq]
    exact Dv.ax 6 (by simp [Ix]) (T s) tm_zero tm_zero tm_zero fun X m => by simp [axl, ct_S, ct_O] at m ⊢; exact .inl m
  | k16 r s t =>
    refine (Dv.impI (Γ := ∅) ?_ (F (r.equal s)) (F ((r.equal t).imp (s.equal t)))).mono (by simp [co_imp])
    refine (Dv.impI (Γ := {ng (co (r.equal s))}) ?_ (F (r.equal t)) (F (s.equal t))).mono (by intro X; simp [co_imp]; tauto)
    simp only [co_equal, ng_Eq]
    exact Dv.ax 2 (by simp [Ix]) (T r) (T s) (T t) tm_zero fun X m => by simp [axl] at m ⊢; tauto
  | k17 s t =>
    refine (Dv.impI (Γ := ∅) ?_ (F (s.equal t)) (F ((UsualPa.S s).equal (UsualPa.S t)))).mono (by simp [co_imp])
    rw [co_equal, co_equal, ng_Eq]
    exact Dv.ax 3 (by simp [Ix]) (T s) (T t) tm_zero tm_zero fun X m => by simpa [axl, ct_S, ct_plus, ct_times, ct_O] using m
  | k18 s => rw [co_equal]; exact Dv.ax 8 (by simp [Ix]) tm_zero (T s) tm_zero tm_zero fun X m => by simpa [axl, ct_S, ct_plus, ct_times, ct_O] using m
  | k19 s t => rw [co_equal]; exact Dv.ax 9 (by simp [Ix]) tm_zero (T s) (T t) tm_zero fun X m => by simpa [axl, ct_S, ct_plus, ct_times, ct_O] using m
  | k20 s => rw [co_equal]; exact Dv.ax 10 (by simp [Ix]) tm_zero (T s) tm_zero tm_zero fun X m => by simpa [axl, ct_S, ct_plus, ct_times, ct_O] using m
  | k21 s t => rw [co_equal]; exact Dv.ax 11 (by simp [Ix]) tm_zero (T s) (T t) tm_zero fun X m => by simpa [axl, ct_S, ct_plus, ct_times, ct_O] using m

/-- The same, written out: a derivation whose end sequent contains at most the code of φ. -/
theorem pa_pat {φ : Form} (h : PA φ) : ∃ d : 𝔐.N, Der d ∧ ∀ X, Mem X (need d) → X = co φ := pa_dv h

/-- **If the usual system derives ⊥, PAT has a derivation with empty end sequent.** The formula 0 ≠ 0 is cut away with the axiom 0 = 0. -/
theorem pa_bot_pat (h : PA ⊥) : ∃ d : 𝔐.N, Der d ∧ need d = 0 := by
  refine Dv.empty (Dv.cut (C := co ⊥) ((pa_dv h).mono (by simp)) ?_ (fo_co ⊥).f)
  rw [co_bot, ng_Ne]
  exact Dv.ax (s := cst 0) (t := cst 0) (u := cst 0) (v := cst 0) 1 (by simp [Ix]) tm_zero tm_zero tm_zero tm_zero fun X m => by simpa [axl, ct_S, ct_plus, ct_times, ct_O] using m
end LogicUnity.CrossRepo.WeakBase.Gtz.Std
