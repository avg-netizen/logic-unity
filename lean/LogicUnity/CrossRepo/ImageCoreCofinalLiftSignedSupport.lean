import LogicUnity.CrossRepo.ImageCoreCofinalLiftHolesSupport

/-!
# Exact signed coverage using only varying terminal rows

It suffices to solve diagrams on finite low parameter sets in
which every point occurs in a varying row on the same set.
This removal is simultaneous for both signs.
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


def Used (d : Ω) (F : Finset Ω) (x : Ω) :=
  ∃ xs l, (∀ y ∈ xs, y ∈ F) ∧ Varies d xs l ∧ x ∈ xs

def VaryingSupport (d : Ω) (F : Finset Ω) := ∀ x ∈ F, Used d F x

theorem support_exists (d : Ω) (F : Finset Ω) :
    ∃ H ⊆ F, VaryingSupport d H ∧ ∀ xs l, (∀ x ∈ xs, x ∈ F) → Varies d xs l → ∀ x ∈ xs, x ∈ H := by
  classical
  let H := F.filter (Used d F)
  have keep (xs l) (k : ∀ x ∈ xs, x ∈ F) (v : Varies d xs l) (x) (i : x ∈ xs) : x ∈ H :=
    Finset.mem_filter.mpr ⟨k _ i,_,_,k,v,i⟩
  refine ⟨H,Finset.filter_subset _ _,?_,keep⟩
  intro x i
  obtain ⟨_,_,k,v,j⟩ := (Finset.mem_filter.mp i).2
  exact ⟨_,_,keep _ _ k v,v,j⟩

open ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "J" => jumpThreshold reg
local notation "E" => reachMax reg
local notation "R" => reachRoot reg
local notation "C" => leastCoreI reg

theorem Used.interval (v : Used D F x) :
    ∃ a ∈ F, ∃ b ∈ F, J ≤ E a ∧ Fact [a,b,D] 1 ∧ a ≤ x ∧ x < E a := by
  obtain ⟨xs,l,all,h,i⟩ := v
  have ne := List.ne_nil_of_mem i
  have hd := List.head?_eq_some_head ne
  have n := h.long reg
  refine ⟨_,all _ (List.head_mem ne),_,all _ (List.getElem_mem n),
    (h.terminal reg hd).1,?_,h.interval reg hd i⟩
  rcases h with v|v
  · exact (v.beyond reg hd).2.1
  exact recurring_pivot v.1 hd (List.getElem?_eq_getElem _)

theorem Used.low (v : Used D F x) (n : ℕ) : (crest reg)^[n] (R J) < x := by
  obtain ⟨_,_,_,_,e,h,u,_⟩ := v.interval reg
  exact (TerminalHead.low reg ⟨e,_,h⟩ n).trans_le u

theorem signed_support_iff :
    D = C ↔ ∀ F G : Finset Ω, VaryingSupport D F → (∀ x ∈ F, x < D) →
      (∀ y ∈ G, D ≤ y) → ∀ p < D, ∃ f, Copy (botI reg) G f ∧
        ∀ y ∈ G, p < f y ∧ f y < D ∧ TerminalType F (f y) = TerminalType F D := by
  rw [least_eq_signed reg]
  refine ⟨fun h F G _ => h F G,?_⟩
  intro k F G low high p pd
  obtain ⟨H,sub,v,r⟩ := support_exists D F
  obtain ⟨b,j,w,h⟩ := varies_tail F pd
  obtain ⟨f,c,m⟩ := k H G v (fun _ i => low _ (sub i)) high b j
  refine ⟨_,c,?_⟩
  intro y i
  obtain ⟨u,t,e⟩ := m _ i
  refine ⟨w.trans_lt u,t,(h _ u t).mp ?_⟩
  intro xs l a o
  have g := r _ _ a o
  exact ⟨fun q => (show TerminalType H D xs l from e ▸
    (show TerminalType H (f y) xs l from ⟨g,q⟩)).2,
    fun q => (show TerminalType H (f y) xs l from e.symm ▸
      (show TerminalType H D xs l from ⟨g,q⟩)).2⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.support_exists
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Used.interval
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Used.low
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.signed_support_iff

