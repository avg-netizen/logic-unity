import LogicUnity.CrossRepo.ConeDownJointStackWindow

/-!
# Evaluating Buchholz terms in the nested plain stack

The main lemma gives simultaneous membership in the hulls at all higher
indices. It only checks the designated subterms G in Buchholz's definition.
This covers both the induction for strictness and the final comparison
against the top of the reserved intervals.
-/

namespace LogicUnity.CrossRepo.ConeDownJointStack
open Ordinal
open O6Gain2 (E ep plus pow big)
open ConeBuchholzNCardinal
open ConeDownUniformLower (mem_fsN_exists psiN_mono)
open scoped Ordinal Cardinal
private abbrev O := Ordinal.{0}
variable {N i j k : ℕ} {a b u v x y : O}
open DotBuchholzReferenceSource
open DotBuchholzReference
variable {t : Term} {p : PTerm}

mutual
noncomputable def entry (N : ℕ) : PTerm → O
  | .D (.fin k) a => lower N k (reading N a)
  | .D .omega _ => 0

noncomputable def reading (N : ℕ) : Term → O
  | [] => 0
  | x :: xs => entry N x + reading N xs
end

theorem entry_spec (h : p.SubscriptsLt (.fin N)) :
    0 < entry N p ∧ E (entry N p) ∧ entry N p < baseN N := by
  cases p with | D j a =>
  cases j with
  | omega => exact False.elim (OrdIdx.not_omega_lt _ h.1)
  | fin j =>
    have u := (OrdIdx.fin_lt_fin j N).mp h.1
    have b := bound u (reading N a)
    exact ⟨ep b.2.2,b.2.2,b.2.1.trans_le (baseN_mono u)⟩

theorem reading_lt (e : E y) (h : ∀ p ∈ t, entry N p < y) : reading N t < y := by
  induction t with
  | nil => exact ep e
  | cons p t ih => exact plus e (h p List.mem_cons_self) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

theorem below (l : 0 < N) (h : Term.SubscriptsLt (.fin N) t) : reading N t < baseN N := by
  have e : E (baseN N) := by
    cases N with
    | zero => contradiction
    | succ n => exact omegaN_succ_E n
  exact reading_lt e (fun _ hp => (entry_spec (Term.subscriptsLt_mem h hp)).2.2)

def Small (N : ℕ) (v : O) (n : ℕ) (U : List Term) :=
  ∀ z ∈ U, Term.wt z ≤ n → IsOTBelow (.fin N) z → reading N z < v

theorem visible (hk : k < N) (v : O) (n : ℕ) :
    (∀ p : PTerm, p.wt ≤ n → IsOTPBelow (.fin N) p →
        Small N v p.wt (p.G (.fin k)) → Visible N k v (entry N p)) ∧
    (∀ t : Term, Term.wt t ≤ n → IsOTBelow (.fin N) t →
        Small N v (Term.wt t) (Term.G (.fin k) t) → Visible N k v (reading N t)) := by
  induction n with
  | zero =>
    refine ⟨fun p w => by cases p; simp [PTerm.wt] at w, fun t w _ _ => ?_⟩
    cases t with
    | nil => exact Visible.zero hk _
    | cons => simp [Term.wt] at w
  | succ n ih =>
    constructor
    · intro p w h s
      cases p with | D i a =>
      cases i with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ h.2.1)
      | fin i =>
        have hi := (OrdIdx.fin_lt_fin i N).mp h.2.1
        by_cases l : i < k
        · exact Visible.old hk (separate l hk _ _)
        have d : ¬ (OrdIdx.fin i < OrdIdx.fin k) := by simpa [OrdIdx.fin_lt_fin] using l
        have aot : IsOTBelow (.fin N) a := ⟨h.1.1,h.2.2⟩
        have g := ih.2 a (by simp [PTerm.wt] at w;omega) aot
          (fun z m u => s z (by simp [PTerm.G,d,m]) (by simp [PTerm.wt];omega))
        rcases eq_or_lt_of_le (not_lt.mp l) with rfl|j
        · have av := s a (by simp [PTerm.G,d]) (by simp [PTerm.wt]) aot
          exact Visible.old hk (g.strict av)
        exact g.higher j hi (below (Nat.zero_lt_of_lt hk) h.2.2)
    · intro t w h s
      cases t with
      | nil => exact Visible.zero hk _
      | cons p t =>
        simp only [Term.wt] at w
        have a := ih.1 p (by omega) ⟨h.1.1,h.2.1⟩
          (fun z m u => s z (by simp [Term.G,m]) (by simp [Term.wt];omega))
        have b := ih.2 t (by omega) ⟨h.1.2.1,h.2.2⟩
          (fun z m u => s z (by simp [Term.G,m]) (by simp [Term.wt];omega))
        exact a.add b


end LogicUnity.CrossRepo.ConeDownJointStack

#print axioms LogicUnity.CrossRepo.ConeDownJointStack.entry_spec
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.reading_lt
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.below
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.visible

