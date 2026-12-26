-- Origin: logic-unity, module LogicUnity.CrossRepo.DotBuchholzReferenceCut; 108 of 141 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotBuchholzReferenceCodes

/-! # DotBuchholzReferenceCut

20 of the 20 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotBuchholzReference:
`omegaCut`, `Cut`, `CutLt`, `finite_subscripts_iff`, `CutLt.trans`, `CutLt.trichotomy`, `cut_wf`,
`cutWellOrder`, `O`, `index`, `level`, `level_sup`.
-/

namespace LogicUnity.CrossRepo.DotBuchholzReference

open DotBuchholzReferenceSource

open Ordinal Order Relation

def omegaCut : Term := [.D (.fin 0) [.D .omega []]]

def Cut := {a : Term // IsOT a ∧ TLT a omegaCut}

def CutLt (a b : Cut) : Prop := TLT a.val b.val

theorem finite_subscripts_iff {a : Term} (h : IsOT a) :
    TLT a omegaCut ↔ Term.ord a=.fin 0 ∧ IsOTBelow .omega a := by
  constructor
  · exact lemma_4_2_3 h
  · rintro ⟨og,ot⟩
    cases a with
    | nil => exact TLT_nil_cons _ _
    | cons b bs =>
      cases b with | D k b =>
      have ke : k=.fin 0 := og
      subst k
      apply (TLT_cons_cons _ _ _ _).2
      left
      apply (PLT_iff _ _ _ _).2
      right
      refine ⟨rfl,?_⟩
      apply TLT_of_ord_lt
      cases b with
      | nil => exact OrdIdx.fin_lt_omega 0
      | cons t ts =>
        have s := ot.2.1.2.1
        cases t with | D r ts' => exact s.1

noncomputable def tree (a : Cut) : M2T :=
  let h := (finite_subscripts_iff a.2.1).1 a.2.2
  M2T.rho (termTrees a.val h.2) (termTrees_ord_zero h.2 h.1)

theorem tree_ord (a : Cut) : (tree a).ord=0 := rfl

def Reflects : Prop :=
  ∀ {a b : Cut}, Covers (tree a).toM2F (tree b).toM2F → TLE a.val b.val

theorem CutLt.trans {a b c : Cut} (p : CutLt a b) (q : CutLt b c) : CutLt a c :=
  TLT_trans p q

theorem CutLt.trichotomy (a b : Cut) : CutLt a b ∨ a=b ∨ CutLt b a := by
  rcases TLT_trichotomy a.val b.val with r|r|r
  · exact .inl r
  · exact .inr (.inl (Subtype.ext r))
  · exact .inr (.inr r)

theorem cut_reflects : Reflects := by
  intro a b h
  have ha := (finite_subscripts_iff a.2.1).1 a.2.2
  have hb := (finite_subscripts_iff b.2.1).1 b.2.2
  apply corollary_3_12 ha.2 hb.2 ha.1 hb.1
  exact h

theorem cut_wf : WellFounded CutLt := by
  apply wellFounded_iff_isEmpty_descending_chain.mpr
  constructor
  intro ⟨f,d⟩
  obtain ⟨i,j,ij,h⟩ := zero_tree_wqo (tree ∘ f) fun i => tree_ord (f i)
  have descend : ∀ i j, i<j → CutLt (f j) (f i) := by
    intro i j e
    induction j generalizing i with
    | zero => omega
    | succ j ih =>
      rcases Nat.lt_succ_iff.mp e |>.lt_or_eq with lt|rfl
      · exact (d j).trans (ih i lt)
      · exact d i
  have ng := descend i j ij
  rcases cut_reflects h with lt|eq
  · exact TLT_asymm lt ng
  · change TLT (f j).val (f i).val at ng
    rw [eq] at ng
    exact TLT_irrefl _ ng

instance cutWellOrder : IsWellOrder Cut CutLt where
  wf := cut_wf
  trichotomous := by
    intro a b neA neB
    exact ((CutLt.trichotomy a b).resolve_left neA).resolve_right neB

noncomputable def O : Ordinal.{0} := Ordinal.type CutLt

noncomputable def index (a : Cut) : Ordinal.{0} := Ordinal.typein CutLt a

def levelTerm (n : ℕ) : Term := [.D (.fin 0) [.D (.fin (n+1)) []]]

theorem level_valid (n : ℕ) : IsOT (levelTerm n) := by
  simp [levelTerm,IsOT,IsOTP,PTerm.G,Term.G,TLT_nil_cons,OrdIdx.fin_lt_fin]

theorem level_lt_cut (n : ℕ) : TLT (levelTerm n) omegaCut := by
  apply (finite_subscripts_iff (level_valid n)).2
  refine ⟨rfl,level_valid n,?_⟩
  simp [levelTerm,Term.SubscriptsLt,PTerm.SubscriptsLt,OrdIdx.fin_lt_omega]

def level (n : ℕ) : Cut := ⟨levelTerm n,level_valid n,level_lt_cut n⟩

theorem level_cofinal (a : Cut) : ∃ n,CutLt a (level n) := by
  have h := (finite_subscripts_iff a.2.1).1 a.2.2
  obtain ⟨a,hv⟩ := a
  cases a with
  | nil => exact ⟨0,TLT_nil_cons _ _⟩
  | cons b bs =>
    cases b with | D w arg =>
    have e : w=.fin 0 := h.1
    subst w
    obtain ⟨n,narg⟩ : ∃ n,Term.ord arg < .fin (n+1) := by
      cases arg with
      | nil => exact ⟨0,(OrdIdx.fin_lt_fin _ _).2 (by decide)⟩
      | cons x xs =>
        cases x with | D v c =>
        cases v with
        | fin n => exact ⟨n,(OrdIdx.fin_lt_fin _ _).2 (by omega)⟩
        | omega =>
          have hx : OrdIdx.omega < OrdIdx.omega := h.2.2.1.2.1.1
          exact (OrdIdx.not_omega_lt _ hx).elim
    refine ⟨n,?_⟩
    change TLT (.D (.fin 0) arg::bs) (levelTerm n)
    apply (TLT_cons_cons _ _ _ _).2
    exact .inl ((PLT_iff _ _ _ _).2 (.inr ⟨rfl,TLT_of_ord_lt narg⟩))

theorem level_sup : O=⨆ n, index (level n) := by
  apply le_antisymm _ (Ordinal.iSup_le fun n => (Ordinal.typein_lt_type CutLt (level n)).le)
  by_contra! h
  obtain ⟨a,eq⟩ := Ordinal.typein_surj CutLt h
  obtain ⟨n,r⟩ := level_cofinal a
  have lt : index a < index (level n) := (Ordinal.typein_lt_typein CutLt).2 r
  exact ((lt.trans_le (Ordinal.le_iSup (fun n => index (level n)) n))).not_ge eq.ge

end LogicUnity.CrossRepo.DotBuchholzReference
