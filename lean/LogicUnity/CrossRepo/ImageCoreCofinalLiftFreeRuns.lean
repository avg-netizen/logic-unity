import LogicUnity.CrossRepo.ImageCoreCofinalLiftSevenWidths

/-!
# Partition by free entries, even when consecutive

At a finite upper gap, any selected entry strictly after the pivot
through the roof already occurs as a roof. If no pivot is itself a
roof, the greatest free entry below each selected point is therefore
unambiguous. Successive free entries need not be separated by an
infinite gap.
-/
namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks
open ImageCoreStoppedComponentsAndJumpRoot ImageCoreJumpThresholdAndReachCut

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d e z p q r x y : Ω} {xs ys zs us : List Ω} {l n m : ℕ}
variable {A F G L R H : Finset Ω} {f g h k : Ω → Ω}


variable {reg : Reg Ω} {B : Ω → Ω} {i : Ω → ℕ}

def Overlap (G : Finset Ω) : Prop :=
  ∃ x ∈ G, ∃ y ∈ G, ∃ z ∈ G, Fact [x,y,z] 1 ∧ Ends G y

theorem free_iff_not_ends : Free G x ↔ ¬Ends G x :=
  ⟨fun t ⟨_,j,_,k,h⟩ => t _ k ⟨_,j,h⟩,fun t _ j ⟨_,k,h⟩ => t ⟨_,k,_,j,h⟩⟩

theorem FiniteDiagram.gap (v : FiniteDiagram reg G)
    (j : x ∈ G) (k : y ∈ G) (l : z ∈ G) (t : Fact [x,y,z] 1) :
    ∃ m, run reg y (m+1) = z := by
  obtain ⟨_,e⟩ := before_crest (v _ j _ k _ l t)
  obtain ⟨m,_,h⟩ := run_index (triple_shape t).2 e
  exact ⟨m,h⟩

theorem FiniteDiagram.free (v : FiniteDiagram reg G) (j : x ∈ G) (p : Pin x y) :
    Free G x := by
  rintro b k ⟨a,l,t⟩
  obtain ⟨m,e⟩ := v.gap l k j t
  exact p.no_prev _ (e ▸ run_cov reg b m)

theorem FiniteDiagram.below (v : FiniteDiagram reg G)
    (j : x ∈ G) (k : y ∈ G) (l : z ∈ G) (t : Fact [x,y,z] 1)
    (_q : p ∈ G) (w : Free G p) (u : p ≤ z) : p ≤ y := by
  obtain ⟨m,e⟩ := v.gap j k l t
  have h : Width reg m x y := width_iff.mpr (e.symm ▸ t)
  exact le_of_not_gt (fun r => w _ k ⟨_,j,h.interval r (u.trans_eq e.symm)⟩)

structure FreeRuns (reg : Reg Ω) (G : Finset Ω) (B : Ω → Ω) (i : Ω → ℕ) : Prop where
  finite : FiniteDiagram reg G
  mem : ∀ x ∈ G, B x ∈ G
  free : ∀ x ∈ G, Free G (B x)
  run_eq : ∀ x ∈ G, run reg (B x) (i x) = x
  max : ∀ x ∈ G, ∀ p ∈ G, Free G p → p ≤ x → p ≤ B x
  pivot : ∀ x ∈ G, ∀ y ∈ G, ∀ z ∈ G, Fact [x,y,z] 1 → Free G y

theorem free_runs (v : FiniteDiagram reg G) (o : ¬Overlap G) :
    ∃ B i, FreeRuns reg G B i := by
  have pivot (x) (j : x ∈ G) (y) (k : y ∈ G) (z) (l : z ∈ G) (h : Fact [x,y,z] 1) :
      Free G y :=
    free_iff_not_ends.mpr (fun r => o ⟨_,j,_,k,_,l,h,r⟩)
  have one (x) : ∃ a n, x ∈ G → a ∈ G ∧ Free G a ∧ run reg a n = x ∧
      ∀ p ∈ G, Free G p → p ≤ x → p ≤ a := by
    by_cases j : x ∈ G
    case neg => exact ⟨x,0,fun h => (j h).elim⟩
    by_cases w : Free G x
    · exact ⟨x,0,fun _ => ⟨j,w,rfl,fun _ _ _ => id⟩⟩
    obtain ⟨a,k,b,l,e⟩ := of_not_not (mt free_iff_not_ends.mpr w)
    obtain ⟨m,t⟩ := v.gap k l j e
    exact ⟨b,m+1,fun _ => ⟨l,pivot _ k _ l _ j e,t,fun _ q => v.below k l j e q⟩⟩
  choose B i h using one
  exact ⟨B,i,v,fun _ j => (h _ j).1,fun _ j => (h _ j).2.1,
    fun _ j => (h _ j).2.2.1,fun _ j => (h _ j).2.2.2,pivot⟩

namespace FreeRuns
variable (s : FreeRuns reg G B i)
include s

theorem le (j : x ∈ G) : B x ≤ x := (run_ge reg _ _).trans_eq (s.run_eq _ j)

theorem mono (j : x ∈ G) (k : y ∈ G) (l : x ≤ y) : B x ≤ B y :=
  s.max _ k _ (s.mem _ j) (s.free _ j) ((s.le j).trans l)

theorem base (j : x ∈ G) : Free G x ↔ B x = x :=
  ⟨fun f => (s.le j).antisymm (s.max _ j _ j f le_rfl),fun t => t ▸ s.free _ j⟩

theorem zero (j : x ∈ G) : i x = 0 ↔ B x = x := by
  have h := s.run_eq _ j
  constructor
  · intro e;rw [e] at h;exact h
  intro e;rw [e] at h;exact (run_strict reg x).injective h

theorem starts : Starts G B := by
  intro x j y k z l h
  have ey := (s.base k).mp (s.pivot _ j _ k _ l h)
  exact ⟨ey,(s.finite.below j k l h (s.mem _ l) (s.free _ l) (s.le l)).antisymm
    (ey.ge.trans (s.mono k l (triple_shape h).2.le))⟩

theorem edge (j : z ∈ G) (ez : B z = y) (yz : y < z) : Edge G y z := by
  have h : Ends G z := by
    by_contra u
    exact yz.ne (ez.symm.trans ((s.base j).mp (free_iff_not_ends.mpr u)))
  obtain ⟨a,k,p,l,t⟩ := h
  rw [ez.symm.trans (s.starts _ k _ l _ j t).2]
  exact ⟨_,k,t⟩

end FreeRuns


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FiniteDiagram.free
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.free_runs
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FreeRuns.starts
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.FreeRuns.edge
