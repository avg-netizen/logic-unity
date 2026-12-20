import LogicUnity.CrossRepo.JointPinsCardinalLayerSparse

/-!
# Refinement by basic probes

Boolean combinations add no strength to the filter of allowed
sets. A positive conjunction splits into two tests. For a negative
conjunction the measure selects a large side. The bounded
approximations to the individual signs use one common power.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Traces.Layer

def BasicSet (M : NormalMeasure Ω) : Set (Set Ω) :=
  {S | S ∈ M.U ∧ ∃ (P : Probe) (p : Prop), Width.Basic P ∧ Branch P p S}

def Refined (M : NormalMeasure Ω) (S : Set Ω) :=
  ∃ B : Finset (Set Ω), (∀ T ∈ B, T ∈ BasicSet M) ∧ ∀ a, (∀ T ∈ B, a ∈ T) → a ∈ S

theorem Refined.mono {S T : Set Ω} (h : Refined M S) (t : S ⊆ T) : Refined M T := by
  obtain ⟨B,l,g⟩ := h
  exact ⟨B,l,fun a p => t (g a p)⟩

theorem Refined.inter {S T : Set Ω} (h : Refined M S) (k : Refined M T) :
    Refined M (S ∩ T) := by
  classical
  obtain ⟨B,l,g⟩ := h
  obtain ⟨C,r,w⟩ := k
  refine ⟨B ∪ C,fun T m => ?_,fun a p => ⟨g a ?_,w a ?_⟩⟩
  · exact (Finset.mem_union.mp m).elim (l T) (r T)
  · exact fun _ u => p _ (Finset.mem_union_left _ u)
  exact fun _ u => p _ (Finset.mem_union_right _ u)

theorem basic_refined {S : Set Ω} {P : Probe} {p : Prop} (m : S ∈ M.U)
    (v : Width.Basic P) (h : Branch P p S) : Refined M S := by
  refine ⟨{S},?_,fun _ g => g _ (Finset.mem_singleton_self _)⟩
  intro T t
  rw [Finset.mem_singleton.mp t]
  exact ⟨m,P,p,v,h⟩

def powerSign (M : NormalMeasure Ω) {N : ℕ} (x : ℕ → (Fin N → Ω) → Ω)
    (L : List ℕ) (φ : Fm) (p : Prop) :=
  {b | p ↔ prodMem M N {t | Sat φ (plug L b (fun i => x i t))}}

theorem formula_refined {N : ℕ} (x : ℕ → (Fin N → Ω) → Ω)
    (L : List ℕ) (φ : Fm) (p : Prop) (h : powerSign M x L φ p ∈ M.U) :
    Refined M (powerSign M x L φ p) := by
  classical
  have base (p : Prop) (φ : Fm) (v : Width.Basic (.inl (φ,L))) (u : powerSign M x L φ p ∈ M.U) :
      Refined M (powerSign M x L φ p) :=
    basic_refined (p:=p) u v ((branch_power M _ _ _).mpr ⟨N,x,x,rfl⟩)
  induction φ generalizing p with
  | neg φ ih =>
    have e : powerSign M x L (.neg φ) p = powerSign M x L φ (¬ p) := by
      ext b
      change (p ↔ prodMem M N {t | Sat φ (plug L b (fun i => x i t))}ᶜ) ↔ _
      rw [prodMem_compl_iff]
      simp only [powerSign,Set.mem_setOf_eq]
      tauto
    rw [e] at h ⊢
    exact ih _ h
  | and φ ψ ih jh =>
    let U := powerSign M x L φ True
    let V := powerSign M x L ψ True
    have e : powerSign M x L (.and φ ψ) p = {b | p ↔ b ∈ U ∧ b ∈ V} := by
      ext b
      simp only [powerSign,Set.mem_setOf_eq,U,V,true_iff,Sat]
      refine iff_congr Iff.rfl ⟨fun t => ⟨prodMem_mono M (fun _ a => a.1) t,
        prodMem_mono M (fun _ a => a.2) t⟩,fun t => prodMem_inter M t.1 t.2⟩
    by_cases t : p
    · have w : powerSign M x L (.and φ ψ) p = U ∩ V := by rw [e]; simp [t]
      rw [w] at h ⊢
      exact (ih True (Filter.mem_of_superset h Set.inter_subset_left)).inter
        (jh True (Filter.mem_of_superset h Set.inter_subset_right))
    have d : powerSign M x L (.and φ ψ) p = Uᶜ ∪ Vᶜ := by
      rw [e]
      ext b
      simp only [Set.mem_setOf_eq,Set.mem_union,Set.mem_compl_iff]
      tauto
    have c (φ) : powerSign M x L φ False = (powerSign M x L φ True)ᶜ := by
      ext b
      simp [powerSign]
    rw [d] at h ⊢
    rcases M.U.mem_or_compl_mem U with m|m
    · have g : Vᶜ ∈ M.U := Filter.mem_of_superset (M.U.inter_mem h m)
        (fun _ e => e.1.resolve_left (fun u => u e.2))
      exact (jh False (by rw [c]; exact g)).mono ((c ψ).le.trans Set.subset_union_right)
    exact (ih False (by rw [c]; exact m)).mono ((c φ).le.trans Set.subset_union_left)
  | _ => exact base _ _ (by trivial) h

theorem refined {S : Set Ω} (h : S ∈ Allowed M) : Refined M S := by
  obtain ⟨m,P,p,w⟩ := h
  rcases P with ⟨φ,L⟩|⟨n,L,K⟩
  · obtain ⟨N,x,_,rfl⟩ := (branch_power M _ _ _).mp w
    exact formula_refined x L φ p m
  exact basic_refined m (by trivial) w

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.Refined.inter
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.formula_refined
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.refined
