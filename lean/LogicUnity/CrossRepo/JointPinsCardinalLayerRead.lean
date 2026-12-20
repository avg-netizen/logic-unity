import LogicUnity.CrossRepo.JointPinsCardinalLayers

/-!
# Reading a native sign one coordinate at a time

For a row or formula with one varying input the retained parameters
are read at the next level. This separates the coordinates used for
the input from those of the parameters.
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

noncomputable def vec (x : ℕ → I) (a : Ω) := fun i => slice (x i) a

theorem vector_eq (x : ℕ → I) (F : Ω → ℕ → I)
    (h : ∀ i, {a | slice (x i) a = F a i} ∈ M.U) :
    {a | vec x a = F a} ∈ M.U := by
  let S (i : ℕ) := {a | slice (x i) a = F a i}
  exact Filter.mem_of_superset (all_countable S h) fun _ t => funext t

theorem vector_up (x : ℕ → I) : {a | vec (up M ∘ x) a = x} ∈ M.U :=
  vector_eq _ (fun _ => x) (fun i => slice_up (x i))

theorem vector_k (x : ℕ → I) :
    {a | vec (kShift M ∘ x) a = up M ∘ vec x a} ∈ M.U :=
  vector_eq _ (fun a => up M ∘ vec x a) (fun i => slice_k (x i))

theorem vector_plug (L : List ℕ) (z : I) (x : ℕ → I) (a : Ω) :
    vec (plug L z x) a = plug L (slice z a) (vec x a) := by
  funext i
  by_cases m : i ∈ L <;> simp only [vec,plug,m,if_true,if_false]

theorem slice_truth (P : Probe) (z : I) (x y : ℕ → I) :
    {a | truth P z x y ↔ truth P (slice z a) (vec x a) (vec y a)} ∈ M.U := by
  rcases P with ⟨φ,L⟩|⟨n,L,K⟩
  · refine Filter.mem_of_superset (slice_fm φ (plug L z x)) ?_
    intro a v
    change Sat φ _ ↔ Sat φ (vec _ a) at v
    rw [vector_plug] at v
    exact v
  refine Filter.mem_of_superset (slice_row n (plug L z x) (plug K z y)) ?_
  intro a v
  change E n _ _ ↔ E n (vec _ a) (vec _ a) at v
  rw [vector_plug,vector_plug] at v
  exact v

theorem transfer {p : Prop} {Q : Ω → Prop} (h : {a | p ↔ Q a} ∈ M.U) :
    p ↔ {a | Q a} ∈ M.U := by
  refine ⟨fun t => Filter.mem_of_superset h fun _ w => w.mp t,?_⟩
  intro m
  obtain ⟨_,v,w⟩ := M.U.nonempty_of_mem (M.U.inter_mem h m)
  exact v.mpr w

theorem step (P : Probe) (p : Prop) (z : I) (x y : ℕ → I) :
    (p ↔ truth P z (up M ∘ x) (up M ∘ y)) ↔
      {a | p ↔ truth P (slice z a) x y} ∈ M.U := by
  apply transfer
  refine Filter.mem_of_superset (M.U.inter_mem (slice_truth P z (up M ∘ x) (up M ∘ y))
    (M.U.inter_mem (vector_up x) (vector_up y))) ?_
  rintro a ⟨t,l,r⟩
  change truth _ _ _ _ ↔ truth _ _ _ _ at t
  rw [show vec (up M ∘ x) a = x from l,show vec (up M ∘ y) a = y from r] at t
  exact iff_congr Iff.rfl t

theorem seed_step (P : Probe) (p : Prop) (x y : ℕ → I) :
    (p ↔ truth P (s 0) (up M ∘ x) (up M ∘ y)) ↔
      {b | p ↔ truth P (konst M b) x y} ∈ M.U := by
  rw [step]
  constructor <;> intro h <;>
    refine Filter.mem_of_superset (M.U.inter_mem h (first_constant M)) ?_
  · rintro b ⟨v,t⟩
    change p ↔ truth P (konst M b) x y
    exact (show slice (s 0) b = konst M b from t) ▸
      (show p ↔ truth P (slice (s 0) b) x y from v)
  rintro b ⟨v,t⟩
  change p ↔ truth P (slice (s 0) b) x y
  exact (show konst M b = slice (s 0) b from Eq.symm t) ▸
    (show p ↔ truth P (konst M b) x y from v)

noncomputable def profile (P : Probe) (p : Prop) (x y : ℕ → I) : Test Ω :=
  fun a => {b | p ↔ truth P (konst M b) (vec x a) (vec y a)}

theorem source (P : Probe) (p : Prop) (x y : ℕ → I) :
    (p ↔ truth P (s 1) (kShift M ∘ x) (kShift M ∘ y)) ↔
      {a | profile P p x y a ∈ M.U} ∈ M.U := by
  apply transfer
  have m : {a | slice (s 1) a = s 0} ∈ M.U := by
    rw [←show up M (s 0) = s 1 from shift_seed _ _ succ_strict _]
    exact slice_up _
  refine Filter.mem_of_superset (M.U.inter_mem
    (slice_truth P (s 1) (kShift M ∘ x) (kShift M ∘ y))
    (M.U.inter_mem m (M.U.inter_mem (vector_k x) (vector_k y)))) ?_
  rintro a ⟨t,u,l,r⟩
  change truth _ _ _ _ ↔ truth _ _ _ _ at t
  rw [show slice (s 1) a = s 0 from u,show vec (kShift M ∘ x) a = _ from l,
    show vec (kShift M ∘ y) a = _ from r] at t
  exact (iff_congr (Iff.rfl (a:=p)) t).trans (seed_step _ _ _ _)

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.slice_truth
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.seed_step
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.source
