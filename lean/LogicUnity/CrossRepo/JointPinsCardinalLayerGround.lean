import LogicUnity.CrossRepo.JointPinsCardinalLayerExact

/-!
# Computing the varying tests on the ground order

All tests and the recursion defining the characteristic can be
specified using just the base order and its normal measure. Native
parameters in the iterate amount exactly to finite powers of the
measure applied to ground truth.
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

def arity : Probe → ℕ
  | .inl (φ,_) => bd φ
  | .inr (n,_,_) => n+1

theorem congr {X : Type u} [LinearOrder X] [WellFoundedLT X] (P : Probe) (a : X)
    {x y x' y' : ℕ → X} (u : ∀ i < arity P, x i = x' i) (v : ∀ i < arity P, y i = y' i) :
    truth P a x y ↔ truth P a x' y' := by
  have g (L : List ℕ) {f h : ℕ → X} {i : ℕ} (t : f i = h i) :
      plug L a f i = plug L a h i := by simp only [plug,t]
  rcases P with ⟨φ,L⟩|⟨n,L,K⟩
  · exact sat_congr φ (fun i t => g L (u i t))
  have l (i) (t : i ≤ n) := g L (u i (Nat.lt_succ_of_le t))
  have r (i) (t : i ≤ n) := g K (v i (Nat.lt_succ_of_le t))
  exact ⟨fun h => E.congr h l r,fun h => E.congr h
    (fun i t => (l i t).symm) (fun i t => (r i t).symm)⟩

theorem power_transfer {p : Prop} {N : ℕ} {Q : (Fin N → Ω) → Prop}
    (h : AE M {w | p ↔ Q (fun i => w i)}) :
    p ↔ prodMem M N {t | Q t} := by
  have u (S : Set (Fin N → Ω)) (m : prodMem M N S) : AE M {w | (fun i : Fin N => w i) ∈ S} := by
    refine ⟨N,prodMem_mono M ?_ m⟩
    intro t v w d
    change (fun i : Fin N => w i) ∈ S
    rw [funext d]
    exact v
  constructor
  · intro v
    by_contra d
    obtain ⟨w,g,t⟩ := (h.inter (u _ ((prodMem_compl_iff M).mpr d))).nonempty
    exact t (g.mp v)
  intro v
  obtain ⟨w,g,t⟩ := (h.inter (u _ v)).nonempty
  exact g.mpr t

theorem truth_power (M : NormalMeasure Ω) (P : Probe) (a : Ω) {N : ℕ}
    (x y : ℕ → (Fin N → Ω) → Ω) :
    truth P (konst M a) (cls M N ∘ x) (cls M N ∘ y) ↔
      prodMem M N {t | truth P a (fun i => x i t) (fun i => y i t)} := by
  have g (z : ℕ → (Fin N → Ω) → Ω) := AE.list (M:=M) (List.range (arity P))
    (fun i => {w | val (cls M N (z i)) w = z i (fun j => w j)}) (fun _ _ => val_cls _)
  refine power_transfer (((truth_ae P a (cls M N ∘ x) (cls M N ∘ y)).inter
    ((g x).inter (g y))).mono ?_)
  rintro w ⟨e,l,r⟩
  exact Iff.trans e (congr P a (fun i t => l i (List.mem_range.mpr t))
    (fun i t => r i (List.mem_range.mpr t)))

def Ground (M : NormalMeasure Ω) (T : Test Ω) : Prop :=
  ∃ (P : Probe) (p : Prop),
    (∀ a, ∃ (N : ℕ) (x y : ℕ → (Fin N → Ω) → Ω),
      T a = {b | p ↔ prodMem M N {t | truth P b (fun i => x i t) (fun i => y i t)}}) ∧
    {a | T a ∈ M.U} ∈ M.U

theorem ground_iff {T : Test Ω} : Ground M T ↔ Native M T := by
  classical
  constructor
  · rintro ⟨P,p,h,m⟩
    choose N x y w using h
    refine ⟨P,p,fun a => cls M (N a) ∘ x a,fun a => cls M (N a) ∘ y a,?_,m⟩
    intro a
    rw [w]
    ext b
    exact iff_congr Iff.rfl (truth_power _ _ _ _ _).symm
  rintro ⟨P,p,x,y,r,m⟩
  refine ⟨P,p,fun a => ?_,m⟩
  let L := List.range (arity P)
  let B := (L.map (x a) ++ L.map (y a)).toFinset
  obtain ⟨N,_,f,h⟩ := JointPins.common B 0
  refine ⟨N,f ∘ x a,f ∘ y a,?_⟩
  rw [r]
  ext b
  refine iff_congr Iff.rfl ((congr P (konst M b) ?_ ?_).trans
    (truth_power _ _ _ (f ∘ x a) (f ∘ y a)))
  · intro i t
    exact h _ (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_map_of_mem
      (show i ∈ L from List.mem_range.mpr t))))
  intro i t
  exact h _ (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem
    (show i ∈ L from List.mem_range.mpr t))))

theorem ground_first (M : NormalMeasure Ω) (n : ℕ) :
    IsLeast {c | ∃ A : Set (Test Ω), #A = c ∧ (∀ T ∈ A, Ground M T) ∧
      ¬ Solves M n A} (number M n) := by
  simpa only [ground_iff,bad] using least M n

end Traces.Layer

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.power_transfer
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.truth_power
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.ground_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Traces.Layer.ground_first
