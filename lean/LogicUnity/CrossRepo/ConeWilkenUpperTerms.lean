import LogicUnity.CrossRepo.ConeWilkenUpperWindow
import LogicUnity.CrossRepo.DotBuchholzReferenceCut

/-!
# Admissible Wilken readings of finite-subscript Buchholz terms

Each entry is a positive additive principal in its proper interval.
The G condition is needed only for strictness, not term membership.
The visibility induction follows the two syntactic weights of the
original cut as in ConeDownJointStackTerms.
-/

namespace LogicUnity.CrossRepo.ConeWilkenUpper
open Ordinal Wilken2021
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {Ω : ℕ → O} {N m k j i : ℕ} {a b u v x y : O}
variable (L : Ladder Ω)
include L
open DotBuchholzReferenceSource
open DotBuchholzReference (Cut CutLt cut_wf index level)
variable {t : Term} {p : PTerm}

mutual
noncomputable def entry (Ω : ℕ → O) (N : ℕ) : PTerm → O
  | .D (.fin k) a => lower Ω N k (reading Ω N a)
  | .D .omega _ => 0

noncomputable def reading (Ω : ℕ → O) (N : ℕ) : Term → O
  | [] => 0
  | x :: xs => entry Ω N x + reading Ω N xs
end

theorem finite_reading (N : ℕ) (n : ℕ) :
    (∀ p : PTerm, p.wt ≤ n → p.SubscriptsLt (.fin N) →
      Good Ω N (entry Ω N p) ∧ entry Ω N p < Ω N) ∧
    (∀ t : Term, Term.wt t ≤ n → Term.SubscriptsLt (.fin N) t →
      Good Ω N (reading Ω N t) ∧ reading Ω N t < Ω N) := by
  induction n with
  | zero =>
    refine ⟨fun p w => by cases p; simp [PTerm.wt] at w, fun t w _ => ?_⟩
    cases t with
    | nil => exact ⟨zero_good L _, L.pos _⟩
    | cons => simp [Term.wt] at w
  | succ n ih =>
    constructor
    · intro p w h
      cases p with | D j a =>
      cases j with
      | omega => exact False.elim (OrdIdx.not_omega_lt _ h.1)
      | fin j =>
        have u := (OrdIdx.fin_lt_fin j N).mp h.1
        have d := ih.2 a (by simp [PTerm.wt] at w;omega) h.2
        have b := bound L u d.1
        have l := b.2.trans_le (L.strictMono.monotone u)
        exact ⟨⟨b.1,l.trans (L.lt_succ N)⟩,l⟩
    · intro t w h
      cases t with
      | nil => exact ⟨zero_good L _,L.pos _⟩
      | cons p t =>
        simp only [Term.wt] at w
        obtain ⟨a,b⟩ := ih.1 p (by omega) h.1
        obtain ⟨c,d⟩ := ih.2 t (by omega) h.2
        exact ⟨add_good L a c,L.principal _ b d⟩

theorem good (h : Term.SubscriptsLt (.fin N) t) : Good Ω N (reading Ω N t) :=
  ((finite_reading L N _).2 t le_rfl h).1

theorem below (h : Term.SubscriptsLt (.fin N) t) : reading Ω N t < Ω N :=
  ((finite_reading L N _).2 t le_rfl h).2

theorem entry_spec (h : p.SubscriptsLt (.fin N)) :
    0 < entry Ω N p ∧ IsPrincipal (· + ·) (entry Ω N p) := by
  cases p with | D j a =>
  cases j with
  | omega => exact False.elim (OrdIdx.not_omega_lt _ h.1)
  | fin j =>
    have u := (OrdIdx.fin_lt_fin j N).mp h.1
    exact ⟨(L.pos _).trans_le (nest_base L u _),nest_principal L u _⟩

omit L in
theorem reading_lt (e : IsPrincipal (· + ·) y) (hy : 0 < y)
    (h : ∀ p ∈ t, entry Ω N p < y) : reading Ω N t < y := by
  induction t with
  | nil => exact hy
  | cons p t ih => exact e (h p List.mem_cons_self) (ih fun z hz => h z (List.mem_cons_of_mem _ hz))

def Small (Ω : ℕ → O) (N : ℕ) (v : O) (n : ℕ) (U : List Term) :=
  ∀ z ∈ U, Term.wt z ≤ n → IsOTBelow (.fin N) z → reading Ω N z < v

theorem visible (hk : k < N) (q : Good Ω N v) (n : ℕ) :
    (∀ p : PTerm, p.wt ≤ n → IsOTPBelow (.fin N) p →
        Small Ω N v p.wt (p.G (.fin k)) → Visible Ω N k v (entry Ω N p)) ∧
    (∀ t : Term, Term.wt t ≤ n → IsOTBelow (.fin N) t →
        Small Ω N v (Term.wt t) (Term.G (.fin k) t) → Visible Ω N k v (reading Ω N t)) := by
  induction n with
  | zero =>
    refine ⟨fun p w => by cases p; simp [PTerm.wt] at w, fun t w _ _ => ?_⟩
    cases t with
    | nil => exact visible_zero L _ _ _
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
        · exact visible_old L hk q (separate L l hk (good L h.2.2) _)
        have d : ¬ (OrdIdx.fin i < OrdIdx.fin k) := by simpa [OrdIdx.fin_lt_fin] using l
        have aot : IsOTBelow (.fin N) a := ⟨h.1.1,h.2.2⟩
        have g := ih.2 a (by simp [PTerm.wt] at w;omega) aot
          (fun z m u => s z (by simp [PTerm.G,d,m]) (by simp [PTerm.wt];omega))
        rcases eq_or_lt_of_le (not_lt.mp l) with rfl|j
        · have av := s a (by simp [PTerm.G,d]) (by simp [PTerm.wt]) aot
          exact visible_old L hk q (strict L hk (good L h.2.2) q g av)
        exact higher L (good L h.2.2) q g j hi (below L h.2.2)
    · intro t w h s
      cases t with
      | nil => exact visible_zero L _ _ _
      | cons p t =>
        simp only [Term.wt] at w
        have a := ih.1 p (by omega) ⟨h.1.1,h.2.1⟩
          (fun z m u => s z (by simp [Term.G,m]) (by simp [Term.wt];omega))
        have b := ih.2 t (by omega) ⟨h.1.2.1,h.2.2⟩
          (fun z m u => s z (by simp [Term.G,m]) (by simp [Term.wt];omega))
        exact a.add b

end LogicUnity.CrossRepo.ConeWilkenUpper

#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.finite_reading
#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.good
#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.below
#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.entry_spec
#print axioms LogicUnity.CrossRepo.ConeWilkenUpper.visible

