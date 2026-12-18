import LogicUnity.CrossRepo.DotBuchholzReferenceCut

namespace LogicUnity.CrossRepo.DotBuchholzReference
open DotBuchholzReferenceSource

mutual
def checkP : PTerm → Bool
  | .D u a => checkTerm a && (Term.G u a).all (fun c => decide (TLT c a))

def checkTerm : Term → Bool
  | [] => true
  | a :: as => checkP a && (checkTerm as && as.all (fun b => decide (PLE b a)))
end

mutual
theorem checkP_iff : ∀ p, checkP p = true ↔ IsOTP p
  | .D u a => by
      simp only [checkP, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        IsOTP, checkTerm_iff a]

theorem checkTerm_iff : ∀ a, checkTerm a = true ↔ IsOT a
  | [] => by simp [checkTerm, IsOT]
  | a :: as => by
      simp only [checkTerm, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
        IsOT, checkP_iff a, checkTerm_iff as]
end

def checkCut (a : Term) : Bool := checkTerm a && decide (TLT a omegaCut)

theorem checkCut_iff (a : Term) :
    checkCut a = true ↔ IsOT a ∧ TLT a omegaCut := by
  simp [checkCut, checkTerm_iff]

instance (a b : Cut) : Decidable (CutLt a b) :=
  inferInstanceAs (Decidable (TLT a.val b.val))

def readCut (a : Term) : Option Cut :=
  if h : checkCut a = true then some ⟨a,(checkCut_iff a).mp h⟩ else none

theorem readCut_some (a : Term) (h : IsOT a ∧ TLT a omegaCut) :
    readCut a = some ⟨a,h⟩ := by
  simp only [readCut, dif_pos ((checkCut_iff a).mpr h)]

def stageBound : Term → ℕ
  | .D _ arg :: _ =>
    match Term.ord arg with
    | .fin n => n
    | .omega => 0
  | [] => 0

theorem stageBound_spec (a : Cut) : CutLt a (level (stageBound a.val)) := by
  have h := (finite_subscripts_iff a.2.1).1 a.2.2
  obtain ⟨a,hv⟩ := a
  cases a with
  | nil => exact TLT_nil_cons _ _
  | cons b bs =>
    cases b with | D w arg =>
    have e : w=.fin 0 := h.1
    subst w
    have narg : Term.ord arg < .fin (stageBound (.D (.fin 0) arg :: bs)+1) := by
      cases arg with
      | nil => exact (OrdIdx.fin_lt_fin _ _).2 (by change 0 < 1; decide)
      | cons x xs =>
        cases x with | D v c =>
        cases v with
        | fin n =>
          change OrdIdx.fin n < OrdIdx.fin (n+1)
          exact (OrdIdx.fin_lt_fin _ _).2 (Nat.lt_succ_self _)
        | omega =>
          have hx : OrdIdx.omega < OrdIdx.omega := h.2.2.1.2.1.1
          exact (OrdIdx.not_omega_lt _ hx).elim
    change TLT (.D (.fin 0) arg::bs) (levelTerm _)
    apply (TLT_cons_cons _ _ _ _).2
    exact .inl ((PLT_iff _ _ _ _).2 (.inr ⟨rfl,TLT_of_ord_lt narg⟩))

theorem level_strict {m n : ℕ} (h : m<n) : CutLt (level m) (level n) := by
  change TLT (levelTerm m) (levelTerm n)
  apply (TLT_cons_cons _ _ _ _).2
  left
  apply (PLT_iff _ _ _ _).2
  exact .inr ⟨rfl, TLT_of_ord_lt ((OrdIdx.fin_lt_fin _ _).2 (Nat.succ_lt_succ h))⟩

#print axioms checkCut_iff
#print axioms stageBound_spec
#print axioms level_strict
end LogicUnity.CrossRepo.DotBuchholzReference
