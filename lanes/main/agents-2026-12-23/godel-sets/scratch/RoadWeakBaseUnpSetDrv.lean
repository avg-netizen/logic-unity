import LogicUnity.CrossRepo.RoadWeakBaseUnpSetCode
import LogicUnity.CrossRepo.RoadWeakBaseGtsHilDrv
import LogicUnity.CrossRepo.RoadWeakBaseUnprovCond

/-!
# WEAK BASE: what ACA₀ with induction for all formulas derives, S derives on codes

* **`dv_of_drv`**: each rule of the calculus of `RoadWeakBaseDrvDef`, those for sets included. `leib`: equal terms may be replaced, also in t ∈ X.
* `cxi`: induction for any formula, with set variables and quantifiers over sets. **`cxc`**: comprehension for an arithmetical φ: the set term {x : φ} is put in for X. The axioms of arithmetic come from PAT (`dv_emb`).
* **`dv_ax`**: each axiom of `SOx` has a derivation in S on codes. **`dv_of_prv`**: so what `SOx` derives, S derives on codes, in every model of RCA₀.

The part on numbers follows `RoadWeakBaseUnprovDrv` line by line.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Gts.Unp
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Gtz hiding Tm
open LogicUnity.CrossRepo.WeakBase.Gtz.Std (Cd cd_fv cd_zero L_zero L_succ L_lt')
open LogicUnity.CrossRepo.WeakBase.Unprov (cT cT_sub bnd cF gc go tm_cT tm_bnd cd_cons cd_cT fm_cF SOx)
variable {𝔐 : Model.{u}} [RCA0 𝔐] {Γ Δ : Set 𝔐.N} {A B s t u s' t' a x y : 𝔐.N}

set_option autoImplicit false
set_option linter.unusedSectionVars false
attribute [local simp] tt_tm

/-- Inclusions between sets that are written out. -/
local macro "stt" : tactic => `(tactic| (intro X; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_empty_iff_false, or_false]; tauto))

/-! ### Bounded sets of codes, new variables -/

def Bd (Γ : Set 𝔐.N) : Prop := ∃ b, ∀ X ∈ Γ, X ≤ b
theorem bd_empty : Bd (∅ : Set 𝔐.N) := ⟨0, fun _ h => h.elim⟩
theorem Bd.ins (h : Bd Γ) (A : 𝔐.N) : Bd (insert A Γ) := by
  obtain ⟨b, h⟩ := h
  refine ⟨b + A, ?_⟩
  rintro X (rfl | m)
  exacts [le_add_self, (h X m).trans le_self_add]
/-- A variable for numbers and one for sets that occur in no formula of Γ. -/
theorem Bd.new (h : Bd Γ) : ∃ a, ∀ X ∈ Γ, ¬ Oc (fv a) X ∧ ¬ Oc (fX a) X := by
  obtain ⟨b, h⟩ := h; exact ⟨b, fun X m => ⟨oc_new false (h X m), oc_new true (h X m)⟩⟩
/-- A formula and its negation, both without open variables. -/
structure Fo (A : 𝔐.N) : Prop where
  f : Fm 0 0 A
  g : Fm 0 0 (ng A)
theorem Fo.mk' (h : Fm 0 0 A) : Fo A := ⟨h, (w_ng _ _ _ h).1⟩
theorem Fo.idn (h : Fo A) : Dv {A, ng A} := idn_fm h.f

/-! ### Equality -/

theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.idm (h : Fo A) (p : A ∈ Γ) (q : ng A ∈ Γ) : Dv Γ := h.idn.mono (by rintro X (rfl | rfl); exacts [p, q])
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.refl (hs : Gtz.Tm 0 s) (p : Eq' s s ∈ Γ) : Dv Γ :=
  Dv.ax (s := s) (t := cst 0) (u := cst 0) (v := cst 0) 1 (by simp [Ix]) hs tm_zero tm_zero tm_zero fun X m => by simp [axl] at m; exact m ▸ p
/-- s = t, s = u ⊢ t = u. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.eucl (hs : Gtz.Tm 0 s) (ht : Gtz.Tm 0 t) (hu : Gtz.Tm 0 u) (h : Dv (insert (Eq' s t) Γ)) (k : Dv (insert (Eq' s u) Γ)) : Dv (insert (Eq' t u) Γ) := by
  refine Dv.cut (C := Eq' s t) (h.mono (by stt)) ?_ (by simp [hs, ht])
  refine Dv.cut (C := Eq' s u) (k.mono (by stt)) ?_ (by simp [hs, hu])
  rw [ng_Eq, ng_Eq]
  exact Dv.ax (s := s) (t := t) (u := u) (v := cst 0) 2 (by simp [Ix]) hs ht hu tm_zero fun X m => by simp [axl] at m ⊢; tauto
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.symm (hs : Gtz.Tm 0 s) (ht : Gtz.Tm 0 t) (h : Dv (insert (Eq' s t) Γ)) : Dv (insert (Eq' t s) Γ) := .eucl hs ht hs h (.refl hs (.inl rfl))
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.trans (hs : Gtz.Tm 0 s) (ht : Gtz.Tm 0 t) (hu : Gtz.Tm 0 u) (h : Dv (insert (Eq' s t) Γ)) (k : Dv (insert (Eq' t u) Γ)) : Dv (insert (Eq' s u) Γ) := .eucl ht hs hu (h.symm hs ht) k
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.sc (hs : Gtz.Tm 0 s) (ht : Gtz.Tm 0 t) (h : Dv (insert (Eq' s t) Γ)) : Dv (insert (Eq' (Sc s) (Sc t)) Γ) := by
  refine Dv.cut (C := Eq' s t) (h.mono (by stt)) ?_ (by simp [hs, ht])
  rw [ng_Eq]
  exact Dv.ax (s := s) (t := t) (u := cst 0) (v := cst 0) 3 (by simp [Ix]) hs ht tm_zero tm_zero fun X m => by simp [axl] at m ⊢; tauto
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.ad (hs : Gtz.Tm 0 s) (ht : Gtz.Tm 0 t) (hs' : Gtz.Tm 0 s') (ht' : Gtz.Tm 0 t') (h : Dv (insert (Eq' s t) Γ)) (k : Dv (insert (Eq' s' t') Γ)) : Dv (insert (Eq' (Ad s s') (Ad t t')) Γ) := by
  refine Dv.cut (C := Eq' s t) (h.mono (by stt)) ?_ (by simp [hs, ht])
  refine Dv.cut (C := Eq' s' t') (k.mono (by stt)) ?_ (by simp [hs', ht'])
  rw [ng_Eq, ng_Eq]
  exact Dv.ax (s := s) (t := t) (u := s') (v := t') 4 (by simp [Ix]) hs ht hs' ht' fun X m => by simp [axl] at m ⊢; tauto
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.mu (hs : Gtz.Tm 0 s) (ht : Gtz.Tm 0 t) (hs' : Gtz.Tm 0 s') (ht' : Gtz.Tm 0 t') (h : Dv (insert (Eq' s t) Γ)) (k : Dv (insert (Eq' s' t') Γ)) : Dv (insert (Eq' (Mu s s') (Mu t t')) Γ) := by
  refine Dv.cut (C := Eq' s t) (h.mono (by stt)) ?_ (by simp [hs, ht])
  refine Dv.cut (C := Eq' s' t') (k.mono (by stt)) ?_ (by simp [hs', ht'])
  rw [ng_Eq, ng_Eq]
  exact Dv.ax (s := s) (t := t) (u := s') (v := t') 5 (by simp [Ix]) hs ht hs' ht' fun X m => by simp [axl] at m ⊢; tauto
/-- An equation from its negation in the set. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.hyp (hs : Gtz.Tm 0 s) (ht : Gtz.Tm 0 t) (p : Ne' s t ∈ Γ) : Dv (insert (Eq' s t) Γ) :=
  Dv.ax (s := s) (t := t) (u := cst 0) (v := cst 0) 0 (by simp [Ix]) hs ht tm_zero tm_zero fun X m => by
    simp [axl] at m; rcases m with rfl | rfl; exacts [.inl rfl, .inr p]

section
variable {n k : ℕ} {c c' : Fin n → 𝔐.N} {C : Fin k → 𝔐.N}
theorem fo_gd (h : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (φ : Fml Syn.Tm n k) : Fo (gC C c φ) := .mk' (fm_gC h H φ)
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.cT_congr (h : ∀ i, Cd (c i)) (h' : ∀ i, Cd (c' i)) (e : ∀ i, Dv (insert (Eq' (c i) (c' i)) Γ)) (t : Syn.Tm n) : Dv (insert (Eq' (cT c t) (cT c' t)) Γ) := by
  have T := fun t => (cd_cT h t).tm0
  have T' := fun t => (cd_cT h' t).tm0
  induction t with
  | var i => exact e i
  | zero => exact .refl (T .zero) (.inl rfl)
  | one => exact .refl (T .one) (.inl rfl)
  | add s t a b => exact .ad (T s) (T' s) (T t) (T' t) a b
  | mul s t a b => exact .mu (T s) (T' s) (T t) (T' t) a b

/-- s < t: a closed term in place of z. -/
theorem ins_lt (hs : Cd s) (ht : Cd t) : ins false x 0 (Eq' (Ad s (Sc (bv 0))) t) = Eq' (Ad s (Sc x)) t ∧ ins false x 0 (Ne' (Ad s (Sc (bv 0))) t) = Ne' (Ad s (Sc x)) t := by
  simp only [ins_Eq, ins_Ne, ins_Ad, ins_Sc, insb_cd hs, insb_cd ht, ins_bv, if_true, and_self]
theorem fm_lt (hs : Cd s) (ht : Cd t) : Fm 0 0 (Ex' (Eq' (Ad s (Sc (bv 0))) t)) ∧ Fm 0 0 (Al (Ne' (Ad s (Sc (bv 0))) t)) := by
  have a := hs.tm 1; have b := ht.tm 1
  rw [show (L 1 : 𝔐.N) = 1 by simp [L]] at a b
  have z : (0 : 𝔐.N) < 1 := by have := lt_succ_self (0 : 𝔐.N); rwa [zero_add] at this
  simp [a, b, z]
/-- From the premise with a new variable, for ∀. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.alln {F : 𝔐.N} (b : Bd Γ) (f : Fm 0 0 (Al F)) (h : ∀ a, Dv (insert (ins false (fv a) 0 F) Γ)) : Dv (insert (Al F) Γ) := by
  obtain ⟨a, n⟩ := (b.ins F).new
  exact (h a).all f (n F (.inl rfl)).1 fun X m => (n X (.inr m)).1
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.alsn {F : 𝔐.N} (b : Bd Γ) (f : Fm 0 0 (As F)) (h : ∀ a, Dv (insert (ins true (fX a) 0 F) Γ)) : Dv (insert (As F) Γ) := by
  obtain ⟨a, n⟩ := (b.ins F).new
  exact (h a).als f (n F (.inl rfl)).2 fun X m => (n X (.inr m)).2

/-- **Equal terms may be replaced.** -/
theorem leib (φ : Fml Syn.Tm n k) : ∀ {C : Fin k → 𝔐.N} {c c' : Fin n → 𝔐.N} {Γ : Set 𝔐.N}, (∀ i, CdX (C i)) → (∀ i, Cd (c i)) → (∀ i, Cd (c' i)) → Bd Γ → (∀ i, Dv (insert (Eq' (c i) (c' i)) Γ)) →
    Dv (insert (ng (gC C c φ)) (insert (gC C c' φ) Γ)) := by
  induction φ with
  | eq s t =>
    intro C c c' Γ H h h' b e
    have T := fun t => (cd_cT h t).tm0
    have T' := fun t => (cd_cT h' t).tm0
    rw [gC_eq, gC_eq, ng_Eq]
    have m : Γ ⊆ insert (Ne' (cT c s) (cT c t)) Γ := Set.subset_insert _ _
    have a := (Dv.cT_congr h h' e s).mono (Set.insert_subset_insert m)
    have b := (Dv.cT_congr h h' e t).mono (Set.insert_subset_insert m)
    exact ((a.symm (T s) (T' s)).trans (T' s) (T s) (T' t) ((Dv.hyp (T s) (T t) (.inl rfl)).trans (T s) (T t) (T' t) b)).mono (by stt)
  | lt s t =>
    intro C c c' Γ H h h' b e
    have K := fun t => cd_cT h t
    have K' := fun t => cd_cT h' t
    rw [gC_lt, gC_lt, ng_Ex, ng_Eq]
    refine Dv.alln (b.ins _) (fm_lt (K s) (K t)).2 fun a => ?_
    rw [(ins_lt (K s) (K t)).2]
    refine (Dv.exi (t := fv a) (A := Eq' (Ad (cT c' s) (Sc (bv 0))) (cT c' t)) (Γ := insert (Ne' (Ad (cT c s) (Sc (fv a))) (cT c t)) Γ) ?_ (fm_lt (K' s) (K' t)).1 tm_fv).mono (by stt)
    rw [(ins_lt (K' s) (K' t)).1]
    have m : Γ ⊆ insert (Ne' (Ad (cT c s) (Sc (fv a))) (cT c t)) Γ := Set.subset_insert _ _
    have p := (Dv.cT_congr h h' e s).mono (Set.insert_subset_insert m)
    have q := (Dv.cT_congr h h' e t).mono (Set.insert_subset_insert m)
    have z : Gtz.Tm 0 (Sc (fv a)) := tm_Sc.mpr tm_fv
    have l : Gtz.Tm 0 (Ad (cT c s) (Sc (fv a))) := by simp [(K s).tm0]
    have l' : Gtz.Tm 0 (Ad (cT c' s) (Sc (fv a))) := by simp [(K' s).tm0]
    exact ((Dv.ad (K s).tm0 (K' s).tm0 z z p (.refl z (.inl rfl))).symm l l').trans l' l (K' t).tm0 ((Dv.hyp l (K t).tm0 (.inl rfl)).trans l (K t).tm0 (K' t).tm0 q)
  | mem t X =>
    intro C c c' Γ H h h' b e
    have T := (cd_cT h t).tm0
    have T' := (cd_cT h' t).tm0
    rw [gC_mem, gC_mem, ng_El]
    refine Dv.cut (C := Eq' (cT c t) (cT c' t)) ((Dv.cT_congr h h' e t).mono (by stt)) ?_ (w_Eq.mpr ⟨T, T'⟩)
    rw [ng_Eq]
    exact (Dv.xs T T' ((H X).st 0 0)).mono (by stt)
  | not φ a =>
    intro C c c' Γ H h h' b e
    rw [gC_not, gC_not, nn_gC]
    exact (a H h' h b fun i => (e i).symm (h i).tm0 (h' i).tm0).mono (by stt)
  | and φ ψ p q =>
    intro C c c' Γ H h h' b e
    have F := fo_gd h H (φ ⋏ ψ)
    have F' := fo_gd h' H (φ ⋏ ψ)
    have g := F.g
    rw [gC_and, ng_An] at g ⊢
    rw [gC_and]
    refine (Dv.and (Γ := insert (Or' (ng (gC C c φ)) (ng (gC C c ψ))) Γ) ?_ ?_ F'.f).mono (by stt)
    · exact (Dv.orl (Γ := insert (gC C c' φ) Γ) (p H h h' b e) g).mono (by stt)
    · exact (Dv.orr (Γ := insert (gC C c' ψ) Γ) (q H h h' b e) g).mono (by stt)
  | all φ p =>
    intro C c c' Γ H h h' b e
    have g := (fo_gd h H φ.all).g
    have f' := (fo_gd h' H φ.all).f
    rw [gC_all, ng_Al] at g ⊢
    rw [gC_all] at f' ⊢
    refine (Dv.alln (F := gn C c' φ) (b.ins (Ex' (ng (gn C c φ)))) f' fun a => ?_).mono (by stt)
    rw [(ins_gn h' H φ _).1]
    refine (Dv.exi (t := fv a) (A := ng (gn C c φ)) (Γ := insert (gC C (Fin.cons (fv a) c') φ) Γ) ?_ g tm_fv).mono (by stt)
    rw [(ins_gn h H φ _).2]
    exact p H (cd_cons h (cd_fv a)) (cd_cons h' (cd_fv a)) b fun i => Fin.cases (.refl tm_fv (.inl rfl)) e i
  | allS φ p =>
    intro C c c' Γ H h h' b e
    have g := (fo_gd h H φ.allS).g
    have f' := (fo_gd h' H φ.allS).f
    rw [gC_allS, ng_As] at g ⊢
    rw [gC_allS] at f' ⊢
    refine (Dv.alsn (F := gO C c' φ) (b.ins (Es (ng (gO C c φ)))) f' fun a => ?_).mono (by stt)
    rw [(ins_gO h' H φ _).1]
    refine (Dv.exs (T := fX a) (F := ng (gO C c φ)) (Γ := insert (gC (Fin.cons (fX a) C) c' φ) Γ) ?_ g ((cdX_fX a).st 0 0)).mono (by stt)
    rw [(ins_gO h H φ _).2]
    exact p (cdX_cons H (cdX_fX a)) h h' b e

/-! ### The rules -/

/-- The negations of the assumptions. -/
def Ng (C : Fin k → 𝔐.N) (c : Fin n → 𝔐.N) (l : List (Fml Syn.Tm n k)) : Set 𝔐.N := {X | ∃ ψ ∈ l, X = ng (gC C c ψ)}
theorem ng_cons (φ : Fml Syn.Tm n k) (l : List (Fml Syn.Tm n k)) : Ng C c (φ :: l) = insert (ng (gC C c φ)) (Ng C c l) := by
  ext X; simp [Ng]
theorem bd_Ng : ∀ l : List (Fml Syn.Tm n k), Bd (Ng C c l)
  | [] => ⟨0, fun X ⟨_, m, _⟩ => by simp at m⟩
  | φ :: l => by rw [ng_cons]; exact (bd_Ng l).ins _
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.andl (h : Dv (insert (An A B) Γ)) (a : Fo A) (b : Fo B) : Dv (insert A Γ) := by
  refine Dv.cut (C := An A B) (h.mono (by stt)) ?_ (by simp [a.f, b.f])
  rw [ng_An]; exact Dv.orl (Dv.idm a (by simp) (by simp)) (by simp [a.g, b.g])
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.andr (h : Dv (insert (An A B) Γ)) (a : Fo A) (b : Fo B) : Dv (insert B Γ) := by
  refine Dv.cut (C := An A B) (h.mono (by stt)) ?_ (by simp [a.f, b.f])
  rw [ng_An]; exact Dv.orr (Dv.idm b (by simp) (by simp)) (by simp [a.g, b.g])
/-- ∀E. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.inst (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (φ : Fml Syn.Tm (n+1) k) (hx : Cd x) (h : Dv (insert (gC C c φ.all) Γ)) : Dv (insert (gC C (Fin.cons x c) φ) Γ) := by
  have F := fo_gd hc H φ.all
  refine Dv.cut (C := gC C c φ.all) (h.mono (by stt)) ?_ F.f
  have g := F.g
  rw [gC_all, ng_Al] at g ⊢
  refine Dv.exi (t := x) ?_ g hx.tm0
  rw [(ins_gn hc H φ _).2]
  exact Dv.idm (fo_gd (cd_cons hc hx) H φ) (by simp) (by simp)
/-- ∀I. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.gen (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (b : Bd Γ) (φ : Fml Syn.Tm (n+1) k) (h : ∀ x, Cd x → Dv (insert (gC C (Fin.cons x c) φ) Γ)) : Dv (insert (gC C c φ.all) Γ) := by
  have f := (fo_gd hc H φ.all).f
  rw [gC_all] at f ⊢
  exact Dv.alln b f fun a => by rw [(ins_gn hc H φ _).1]; exact h _ (cd_fv a)

/-- ∀E for sets. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.instS {Y : 𝔐.N} (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (φ : Fml Syn.Tm n (k+1)) (hY : CdX Y) (h : Dv (insert (gC C c φ.allS) Γ)) : Dv (insert (gC (Fin.cons Y C) c φ) Γ) := by
  have F := fo_gd hc H φ.allS
  refine Dv.cut (C := gC C c φ.allS) (h.mono (by stt)) ?_ F.f
  have g := F.g
  rw [gC_allS, ng_As] at g ⊢
  refine Dv.exs (T := Y) ?_ g (hY.st 0 0)
  rw [(ins_gO hc H φ _).2]
  exact Dv.idm (fo_gd hc (cdX_cons H hY) φ) (by simp) (by simp)
/-- ∀I for sets. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.genS (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (b : Bd Γ) (φ : Fml Syn.Tm n (k+1)) (h : ∀ Y, CdX Y → Dv (insert (gC (Fin.cons Y C) c φ) Γ)) : Dv (insert (gC C c φ.allS) Γ) := by
  have f := (fo_gd hc H φ.allS).f
  rw [gC_allS] at f ⊢
  exact Dv.alsn b f fun a => by rw [(ins_gO hc H φ _).1]; exact h _ (cdX_fX a)

/-- **Each rule of the calculus, on codes.** -/
theorem dv_of_drv {l : List (Fml Syn.Tm n k)} {φ : Fml Syn.Tm n k} (d : Drv l φ) : ∀ {C : Fin k → 𝔐.N} {c : Fin n → 𝔐.N}, (∀ i, CdX (C i)) → (∀ i, Cd (c i)) → Dv (insert (gC C c φ) (Ng C c l)) := by
  induction d with
  | @ax _ _ _ φ m => intro C c H h; exact Dv.idm (fo_gd h H φ) (.inl rfl) (.inr ⟨φ, m, rfl⟩)
  | @andI _ _ _ φ ψ _ _ a b => intro C c H h; exact Dv.and (a H h) (b H h) (fo_gd h H (φ ⋏ ψ)).f
  | andL _ a => intro C c H h; exact (a H h).andl (fo_gd h H _) (fo_gd h H _)
  | andR _ a => intro C c H h; exact (a H h).andr (fo_gd h H _) (fo_gd h H _)
  | @notI _ _ Γ φ ψ _ _ a b =>
    intro C c H h
    have a := a H h; have b := b H h
    rw [ng_cons] at a b; rw [gC_not] at b ⊢
    exact Dv.cut a b (fo_gd h H ψ).f
  | @raa _ _ Γ φ ψ _ _ a b =>
    intro C c H h
    have a := a H h; have b := b H h
    rw [ng_cons, show gC C c (∼φ) = ng (gC C c φ) from rfl, nn_gC] at a b; rw [gC_not] at b
    exact Dv.cut a b (fo_gd h H ψ).f
  | @allI _ _ Γ φ _ a =>
    intro C c H h
    refine Dv.gen h H (bd_Ng _) φ fun x hx => (a H (cd_cons h hx)).mono (Set.insert_subset_insert ?_)
    rintro X ⟨ψ, m, rfl⟩
    obtain ⟨χ, m', rfl⟩ := List.mem_map.mp m
    exact ⟨χ, m', by rw [gC_upN]⟩
  | allE t _ a => intro C c H h; rw [gC_at]; exact (a H h).inst h H _ (cd_cT h t)
  | @allSI _ _ Γ φ _ a =>
    intro C c H h
    refine Dv.genS h H (bd_Ng _) φ fun Y hY => (a (cdX_cons H hY) h).mono (Set.insert_subset_insert ?_)
    rintro X ⟨ψ, m, rfl⟩
    obtain ⟨χ, m', rfl⟩ := List.mem_map.mp m
    exact ⟨χ, m', by rw [gC_upS]⟩
  | allSE X _ a => intro C c H h; rw [gC_atS]; exact (a H h).instS h H _ (H X)
  | eqI t => intro C c H h; exact Dv.refl (cd_cT h t).tm0 (.inl rfl)
  | @eqE _ _ Γ s t φ _ _ a b =>
    intro C c H h
    have a := a H h; have b := b H h
    rw [gC_eq] at a; rw [gC_at] at b ⊢
    have hs := cd_cons h (cd_cT h s)
    refine Dv.cut (C := gC C (Fin.cons (cT c s) c) φ) (b.mono (by stt)) ?_ (fo_gd hs H φ).f
    exact leib φ H hs (cd_cons h (cd_cT h t)) (bd_Ng _) fun i => Fin.cases a (fun i => .refl (h i).tm0 (.inl rfl)) i
end

theorem gC_imp {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N} (φ ψ : Fml Syn.Tm n k) : gC C c (φ ⟹ ψ) = Or' (ng (gC C c φ)) (gC C c ψ) := by
  rw [Fml.imp, gC_not, gC_and, gC_not, ng_An, nn_gC]
theorem gC_or {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N} (φ ψ : Fml Syn.Tm n k) : gC C c (φ ⋎ ψ) = Or' (gC C c φ) (gC C c ψ) := by
  rw [Fml.or, gC_not, gC_and, gC_not, gC_not, ng_An, nn_gC, nn_gC]
theorem gC_iff {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N} (φ ψ : Fml Syn.Tm n k) : gC C c (φ ⟺ ψ) = An (gC C c (φ ⟹ ψ)) (gC C c (ψ ⟹ φ)) := rfl

/-- One as in the codes. -/
local notation "I1" => (Sc (cst 0) : Model.N 𝔐)
/-- x + 1 = Sx. -/
theorem _root_.LogicUnity.CrossRepo.WeakBase.Gts.Dv.one (hx : Gtz.Tm 0 x) : Dv (insert (Eq' (Ad x I1) (Sc x)) Γ) := by
  have z : Gtz.Tm 0 (cst 0 : 𝔐.N) := tm_zero
  refine Dv.trans (t := Sc (Ad x (cst 0))) (by simp [hx]) (by simp [hx]) (by simp [hx]) ?_ (Dv.sc (by simp [hx]) hx ?_)
  · exact Dv.ax (s := cst 0) (t := x) (u := cst 0) (v := cst 0) 9 (by simp [Ix]) z hx z z fun X m => by simp [axl] at m ⊢; tauto
  · exact Dv.ax (s := cst 0) (t := x) (u := cst 0) (v := cst 0) 8 (by simp [Ix]) z hx z z fun X m => by simp [axl] at m ⊢; tauto
section
variable {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N}
/-- The closure of a formula. -/
theorem dv_clN : ∀ {n : ℕ} (φ : Fml Syn.Tm n k), (H : ∀ i, CdX (C i)) → (∀ c : Fin n → 𝔐.N, (∀ i, Cd (c i)) → Dv {gC C c φ}) → ∀ c : Fin 0 → 𝔐.N, Dv {gC C c φ.clN}
  | 0, φ, H, h, c => h c fun i => i.elim0
  | n+1, φ, H, h, c => dv_clN φ.all H (fun c hc => (Dv.gen (Γ := ∅) hc H bd_empty φ fun x hx => (h _ (cd_cons hc hx)).mono (by stt)).mono (by stt)) c
/-- The axiom of induction, on codes. -/
theorem cxi (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (φ : Fml Syn.Tm (n+1) k) : Dv {gC C c (φ.at .zero ⋏ (φ ⟹ φ.next).all ⟹ φ.all)} := by
  have c1 : Cd I1 := cd_zero.succ
  have F := (fo_gd hc H (φ.at .zero ⋏ (φ ⟹ φ.next).all ⟹ φ.all)).f
  have G := (fo_gd hc H (φ ⟹ φ.next).all).g
  have K := (fo_gd hc H φ.all).f
  rw [gC_imp, gC_and, ng_An, gC_at] at F ⊢
  change Fm 0 0 (Or' (Or' (ng (gC C (Fin.cons (cst 0) c) φ)) _) _) at F
  change Dv {Or' (Or' (ng (gC C (Fin.cons (cst 0) c) φ)) _) _}
  refine (Dv.or (Γ := ∅) (Dv.or ?_ (w_Or.mp F).1) F).mono (by stt)
  rw [gC_all, ng_Al] at G ⊢
  rw [gC_all] at K ⊢
  have b : Bd ({ng (gC C (Fin.cons (cst 0) c) φ), Ex' (ng (gn C c (φ ⟹ φ.next)))} : Set 𝔐.N) := by
    have := (bd_empty (𝔐 := 𝔐)).ins (Ex' (ng (gn C c (φ ⟹ φ.next)))) |>.ins (ng (gC C (Fin.cons (cst 0) c) φ))
    simpa using this
  obtain ⟨a, na⟩ := (b.ins (gn C c φ)).new
  have o1 := (na _ (.inl rfl)).1
  have o2 := fun X m => (na X (.inr m)).1
  refine (Dv.all (a := a) ?_ K o1 o2).mono (by stt)
  refine Dv.ind (a := a) (t := fv a) ?_ ?_ (fm_gn hc H φ) tm_fv o1 o2
  · rw [(ins_gn hc H φ _).1]; exact Dv.idm (fo_gd (cd_cons hc cd_zero) H φ) (by simp) (by simp)
  · rw [(ins_gn hc H φ _).1, (ins_gn hc H φ _).1]
    have ha := cd_cons hc (cd_fv a)
    have hS := cd_cons hc (cd_fv a).succ
    have c1a : Cd (Ad (fv a) I1) := ⟨fun j => tm_Ad.mpr ⟨tm_fv, c1.tm j⟩, fun s k => by rw [Std.ins_Ad, Std.ins_fv, c1.ins]⟩
    have hA := cd_cons hc c1a
    refine (Dv.exi (t := fv a) (A := ng (gn C c (φ ⟹ φ.next))) (Γ := {ng (gC C (Fin.cons (fv a) c) φ), gC C (Fin.cons (Sc (fv a)) c) φ}) ?_ G tm_fv).mono (by stt)
    rw [(ins_gn hc H _ _).2]
    have g := (fo_gd ha H (φ ⟹ φ.next)).g
    rw [gC_imp, ng_Or, nn_gC, gC_next] at g ⊢
    refine Dv.and (Dv.idm (fo_gd ha H φ) (by simp) (by simp)) ?_ g
    refine (leib (Γ := {ng (gC C (Fin.cons (fv a) c) φ)}) φ H hA hS ?_ fun i => Fin.cases (Dv.one tm_fv) (fun i => Dv.refl (hc i).tm0 (.inl rfl)) i).mono (by stt)
    have := (bd_empty (𝔐 := 𝔐)).ins (ng (gC C (Fin.cons (fv a) c) φ)); simpa using this
end

/-! ### Comprehension -/

theorem tm_weak {i k t : 𝔐.N} (h : Gtz.Tm k t) : Gtz.Tm (k + i) t := tm_mono h le_self_add
/-- More open variables may be allowed. -/
theorem fm_weak {i i' : 𝔐.N} : ∀ A k j : 𝔐.N, Fm k j A → Fm (k + i) (j + i') A := by
  have c (k i : 𝔐.N) : k + 1 + i = k + i + 1 := by rw [add_assoc, add_comm 1 i, add_assoc]
  refine w_ind (R := fun A k j => Fm (k + i) (j + i') A) (by gdd [(sig_w _).ap3]) ?_ ?_ ?_ ?_ ?_
  · intro k j s t h h'; simp only [w_Eq, w_Ne]; exact ⟨⟨tm_weak h, tm_weak h'⟩, tm_weak h, tm_weak h'⟩
  · intro k j t X h h' a
    have : St (k + i) (j + i') X := by
      rcases sw_cases h' with ⟨-, x, rfl⟩ | ⟨x, rfl, l⟩ | ⟨A, rfl, s, -⟩
      · exact sw_fX.mpr rfl
      · exact sw_bX.mpr (l.trans_le le_self_add)
      · exact sw_Cm.mpr ⟨s, by rw [← c]; exact a A rfl⟩
    simp only [w_El, w_Nl]; exact ⟨⟨tm_weak h, this⟩, tm_weak h, this⟩
  · intro k j A B _ _ a b; simp only [w_An, w_Or]; exact ⟨⟨a, b⟩, a, b⟩
  · intro k j F _ a; rw [c] at a; simp only [w_Al, w_Ex]; exact ⟨a, a⟩
  · intro k j F _ a; rw [c] at a; simp only [w_As, w_Es]; exact ⟨a, a⟩
/-- **The set term {x : A(x)}** has no open variables, if A has only x. -/
theorem cdX_Cm (h : Fm 1 0 A) (s : sh A = 0) : CdX (Cm A) := by
  have w (k j : 𝔐.N) : Fm (k + 1) j A := by have := fm_weak (i := k) (i' := j) A 1 0 h; rwa [zero_add, add_comm 1 k] at this
  refine ⟨fun k j => sw_Cm.mpr ⟨s, w k j⟩, fun b c k => ?_⟩
  cases b
  · rw [ins_Cm, ic_n3]; exact congrArg (nd 12 · 0) (Hil.ins_id (w k 0)).1
  · rw [ins_Cm, ic_s3, _root_.add_zero]; exact congrArg (nd 12 · 0) (Hil.ins_id (w 0 k)).2

section
variable {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N}
/-- **Comprehension for an arithmetical formula, on codes.** -/
theorem cxc (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) (φ : Fml Syn.Tm (n+1) k) (a : Arith φ) : Dv {gC C c (Fml.exS (.all (v0 ε X0 ⟺ φ.upS)))} := by
  have hX : CdX (Cm (gn C c φ)) := cdX_Cm (fm_gn hc H φ) (sh_cG φ a).1
  have F := fm_gC hc H (Fml.exS (.all (v0 ε X0 ⟺ φ.upS)))
  rw [gC_exS] at F ⊢
  refine (Dv.exs (Γ := ∅) (T := Cm (gn C c φ)) ?_ F (hX.st 0 0)).mono (by stt)
  have H' := cdX_cons H hX
  rw [(ins_gO hc H _ _).1]
  refine Dv.gen hc H' bd_empty _ fun x hx => ?_
  have h' := cd_cons hc hx
  have G := fm_gC h' H' (v0 ε X0 ⟺ φ.upS)
  rw [gC_iff, gC_imp, gC_imp, gC_upS] at G ⊢
  obtain ⟨g1, g2⟩ := w_An.mp G
  change Fm 0 0 (Or' _ (El x (Cm (gn C c φ)))) at g2
  have f1 : Fm 0 0 (El x (Cm (gn C c φ))) := (w_Or.mp g2).2
  have f := fo_gd h' H φ
  refine Dv.and (Dv.or ?_ g1) (Dv.or ?_ g2) G
  · change Dv (insert (ng (El x (Cm (gn C c φ)))) _)
    rw [ng_El]
    refine Dv.nm ?_ (by have := (w_ng _ _ _ f1).1; rwa [ng_El] at this)
    rw [(ins_gn hc H φ x).1]
    exact Dv.idn f.f (.inr (.inl rfl)) (.inl rfl)
  · rw [Set.insert_comm]
    change Dv (insert (El x (Cm (gn C c φ))) _)
    refine Dv.me (A := gn C c φ) ?_ f1
    rw [(ins_gn hc H φ x).1]
    exact Dv.idn f.f (.inl rfl) (.inr (.inl rfl))
end

/-- The closure of a formula, for both kinds of variables. -/
theorem dv_clS : ∀ {k : ℕ} (φ : Fml Syn.Tm 0 k), (∀ C : Fin k → 𝔐.N, (∀ i, CdX (C i)) → Dv {gC C (nil : Fin 0 → 𝔐.N) φ}) → Dv {gC (nil : Fin 0 → 𝔐.N) (nil : Fin 0 → 𝔐.N) φ.clS}
  | 0, φ, h => h nil fun i => i.elim0
  | k+1, φ, h => dv_clS φ.allS fun C H => (Dv.genS (Γ := ∅) (fun i => i.elim0) H bd_empty φ fun Y hY => (h _ (cdX_cons H hY)).mono (by stt)).mono (by stt)
theorem dv_cl {n k : ℕ} (φ : Fml Syn.Tm n k) (h : ∀ (C : Fin k → 𝔐.N) (c : Fin n → 𝔐.N), (∀ i, CdX (C i)) → (∀ i, Cd (c i)) → Dv {gC C c φ}) : Dv {gC (nil : Fin 0 → 𝔐.N) (nil : Fin 0 → 𝔐.N) φ.cl} :=
  dv_clS _ fun C H => dv_clN φ H (fun c hc => h C c H hc) nil

theorem basic_ar {χ : Sentence} (h : χ ∈ basic) : Ar χ = true := by
  simp only [basic, Set.mem_insert_iff, Set.mem_singleton_iff] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **The code of a sentence in S.** -/
noncomputable def sC (φ : Sentence) : 𝔐.N := gC nil nil φ
/-- **Each axiom of `SOx` has a derivation in S on codes.** -/
theorem dv_ax {χ : Sentence} (h : χ ∈ SOx) : Dv {(sC χ : 𝔐.N)} := by
  have ind {m k : ℕ} (φ : Fml Syn.Tm (m+1) k) : Dv {(sC (indAx φ) : 𝔐.N)} := dv_cl _ fun C c H hc => cxi hc H φ
  rcases h with (((h | ⟨m, k, θ, -, rfl⟩) | ⟨m, k, θ, ψ, hθ, -, rfl⟩) | ⟨m, k, φ, a, rfl⟩) | ⟨m, k, φ, rfl⟩
  · have := dv_emb (Unprov.dv_ax (.inl h) (nil : Fin 0 → 𝔐.N))
    rwa [← gC_ar (C := nil) (fun i => i.elim0) χ (basic_ar h)] at this
  · exact ind _
  · refine dv_cl _ fun C c H hc => ?_
    have F := fm_gC hc H (Fml.all (θ.ex ⟺ ψ.all) ⟹ Fml.exS (.all (v0 ε X0 ⟺ θ.ex.upS)))
    rw [gC_imp] at F ⊢
    exact (Dv.orr (Γ := ∅) ((cxc hc H θ.ex (.not (.all (.not hθ.arith)))).mono (by stt)) F).mono (by stt)
  · exact dv_cl _ fun C c H hc => cxc hc H φ a
  · exact ind φ

/-- **D1: what `SOx` derives, S derives on codes**, in every model of RCA₀. -/
theorem dv_of_prv {φ : Sentence} (p : Prv SOx φ) : Dv {(sC φ : 𝔐.N)} := by
  obtain ⟨l, m, d⟩ := p
  have key : ∀ (l : List Sentence) (Γ : Set 𝔐.N), (∀ ψ ∈ l, ψ ∈ SOx) → Dv (Γ ∪ Ng nil nil l) → Dv Γ := by
    intro l
    induction l with
    | nil => intro Γ _ h; exact h.mono (by rintro X (h | ⟨_, h, _⟩); exacts [h, by simp at h])
    | cons ψ l ih =>
      intro Γ m h
      refine Dv.cut (C := gC nil nil ψ) ((dv_ax (m ψ (by simp))).mono (by rintro X rfl; exact .inl rfl)) ?_ (fm_gC (fun i => i.elim0) (fun i => i.elim0) ψ)
      refine ih _ (fun ψ h => m ψ (by simp [h])) (h.mono ?_)
      rw [ng_cons]; rintro X (h | rfl | h); exacts [.inl (.inr h), .inl (.inl rfl), .inr h]
  exact key l _ m ((dv_of_drv d (fun i => i.elim0) fun i => i.elim0).mono (by rintro X (rfl | h); exacts [.inl rfl, .inr h]))
/-- **D2 on codes.** -/
theorem dv_mp {n k : ℕ} {c : Fin n → 𝔐.N} {C : Fin k → 𝔐.N} (hc : ∀ i, Cd (c i)) (H : ∀ i, CdX (C i)) {φ ψ : Fml Syn.Tm n k} (h : Dv {gC C c (φ ⟹ ψ)}) (k : Dv {gC C c φ}) : Dv {gC C c ψ} := by
  rw [gC_imp] at h
  refine Dv.cut (k.mono (by stt)) ((Dv.impE (Γ := ∅) (h.mono (by stt)) (fm_gC hc H φ) (fm_gC hc H ψ)).mono (by stt)) (fm_gC hc H φ)
end LogicUnity.CrossRepo.WeakBase.Gts.Unp
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Unp.dv_of_prv
#print axioms LogicUnity.CrossRepo.WeakBase.Gts.Unp.dv_mp
