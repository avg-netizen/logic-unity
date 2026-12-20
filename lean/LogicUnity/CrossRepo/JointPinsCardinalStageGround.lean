import LogicUnity.CrossRepo.JointPinsCardinalStageSections

/-!
# Realization of small label sets in the original order

Each ordered placement of the labels into the homogeneous set
realizes the entire union of charts in the original order. Its
range is closed under the actual ground witness operations.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {n i j : ℕ}


namespace Expansion
open RealizePair (slots)
variable {A : Atlas M H} {g : Ω → Ω} {C : Atlas.Code A}
variable {F X Z K : Set (IterUlt M)} {w z y : ℕ → IterUlt M} {r h : IterUlt M → IterUlt M}
variable {f : IterUlt M → Ω} (v : Checks M d H D R)

theorem good (j : StrictMonoOn f X) (h : Set.MapsTo f X D) (l : Good X w) :
    Good D (f ∘ w) :=
  ⟨fun _ _ m => j (l.2 _) (l.2 _) (l.1 m),fun i => h (l.2 i)⟩

noncomputable def realize (A' : Atlas M H) (f : I → Ω) (j : StrictMonoOn f X)
    (h : Set.MapsTo f X D) : Read A' X Ω where
  eval w := sample (f ∘ w)
  mono _ m := (v.elementary (good j h m)).mono
  recode _ k _ a x e := (v.reindex (good j h k) a x).trans
    (sample_agree _ fun i l => congrArg f (e i l))

theorem read_all (A' : Atlas M H) (b : Basis X) (f : I → Ω) (j : StrictMonoOn f X)
    (h : Set.MapsTo f X D) (F : Finset Ω)
    (m : ∀ x ∈ F, x ∈ Set.range (realize v A' f j h).apply) :
    ∃ w, Good X w ∧ ∀ x ∈ F, ∃ z : H, sample (f ∘ w) z = x := by
  classical
  choose p e using fun x : F => m x.val x.property
  obtain ⟨w,u,g,t⟩ := family A' b (Finset.univ.image p)
  refine ⟨w,u,fun x a => ?_⟩
  let z : F := ⟨x,a⟩
  refine ⟨g (p z),((realize v A' f j h).along b u _).symm.trans ?_⟩
  rw [t _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))]
  exact e _

theorem native_range (A' : Atlas M H) (b : Basis X) (f : I → Ω) (j : StrictMonoOn f X)
    (h : Set.MapsTo f X D) : Native (Set.range (realize v A' f j h).apply) := by
  classical
  apply native_of_witness d
  intro a L K N l k n y e
  obtain ⟨w,u,m⟩ := read_all v A' b f j h (L ++ K ++ N).toFinset (by
    intro z h
    simp only [List.mem_toFinset,List.mem_append] at h
    exact h.elim (fun r => r.elim (l _) (k _)) (n z))
  obtain ⟨A,rfl⟩ := pull_list (H:=H) (t:=f ∘ w) L (fun x u => m x (by simp [u]))
  obtain ⟨B,rfl⟩ := pull_list (H:=H) (t:=f ∘ w) K (fun x u => m x (by simp [u]))
  obtain ⟨C,rfl⟩ := pull_list (H:=H) (t:=f ∘ w) N (fun x u => m x (by simp [u]))
  obtain ⟨i,b',q⟩ := List.mem_iff_getElem.mp e
  let X := A.map Subtype.val
  let Y := B.map Subtype.val
  let Z := C.map Subtype.val
  have g (P : List H) : ∀ x ∈ P.map Subtype.val, x ∈ H := by
    intro x h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact z.property
  refine ⟨point u ⟨_,v.closed a i X Y Z (g A) (g B) (g C)⟩ A',?_⟩
  apply ((realize v A' f j h).along b u _).trans
  let t := f ∘ w
  have z := good j h u
  have h : run t (name d a i X Y Z) = atList d a i X Y Z t := v.close t z (⟨(a,i)⟩,A,B,C)
  apply h.trans
  simp only [atList,X,Y,Z,List.map_map,show run (M:=M) t ∘ (Subtype.val : H → I) = sample t from rfl]
  simpa [List.getD_eq_getElem?_getD,t,b'] using q

end Expansion
end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.good
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.realize
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.read_all
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Expansion.native_range
