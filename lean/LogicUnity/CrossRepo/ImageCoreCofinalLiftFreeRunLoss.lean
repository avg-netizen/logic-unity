import LogicUnity.CrossRepo.ImageCoreCofinalLiftActiveOffsets

/-!
# The residual test after separating all free entries

Finite distances between distinct free entries matter only through
a true completion or competing width demands. A pivot which is also
a roof forces contact at the positive core, provided all upper gaps
are finite. The resulting tests therefore apply both with and without
contact.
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


def WidthObstacle (reg : Reg Ω) (G : Finset Ω) :=
  ¬ FiniteDiagram reg G ∨ Overlap G ∨ HasCompletion G ∨ Competing reg G

open ImageCoreEscapeBandAndSignedLimit
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg
local notation "O" => botI reg

namespace Generated

variable (t : Generated reg (leastPosCoreI reg) G)
include t

theorem free_lift (k : ¬WidthObstacle reg G) : ClearLift D G := by
  obtain ⟨B,i,s⟩ := free_runs (reg:=reg) (G:=G) (of_not_not (fun v => k (.inl v)))
    (fun v => k (.inr (.inl v)))
  obtain ⟨w,l⟩ := s.table t (separates_D reg) (fun v => k (.inr (.inr (.inr v))))
  intro F low b bd
  obtain ⟨p,v,j,r⟩ := ((least_blocks reg).stopped reg).screen bd low
  obtain ⟨a,f,u⟩ := (desc_forest (G.image B)).weighted reg w
    (fun _ i => (r _ i).1) v
  let g := placeSegments reg f B i
  have c : Copy D G g := s.signed u t (separates_D reg) t.high l rfl
    (fun h => k (.inr (.inr (.inl h))))
  have e (x) (m : x ∈ G) : Inside F p D (g x) :=
    u.inside _ (Finset.mem_image_of_mem _ m) _ (l.1 _ m)
  have clear : Clear D (G.image g) := by
    intro x m y _ h
    obtain ⟨z,q,rfl⟩ := Finset.mem_image.mp m
    have h' : Cap reg (w (B z)) (g z) := by
      unfold g placeSegments
      cases i z with
      | zero => exact u.cap _ (Finset.mem_image_of_mem _ q)
      | succ z => exact fun _ t => t.pin.no_prev _ (run_cov reg _ z)
    apply h'.no_limit _ _ h
    intro o t
    obtain ⟨_,p,q⟩ := leastPosCoreI_isLimit reg t.1
    exact t.2 p q
  obtain ⟨h,q,m,y,z⟩ := clear_of_tests reg r v t.high c
    (fun _ o => ⟨(e _ o).1,(e _ o).2.1⟩) (fun _ o => (e _ o).2.2) clear
  exact ⟨h,q,m,fun _ o => ⟨j.trans_lt (y _ o).1,(y _ o).2⟩,z⟩

theorem overlap_contact (v : FiniteDiagram reg G) (h : Overlap G) : Contact D := by
  obtain ⟨x,j,y,k,z,_,w,a,i,b,_,m⟩ := h
  have pin : Pin x y := ⟨_,w⟩
  have r : Pin D y := by
    rcases (t.high _ j).eq_or_lt with e|e
    · rwa [e]
    exact ((t.step _ j e).resolve_right
      (free_iff_not_ends.mp (v.free j pin))).1.trans pin
  exact contact_of_pin ((least_blocks reg).stopped reg) r (t.high _ i) m

theorem needed (p : ¬ClearLift D G) :
    ¬ FiniteDiagram reg G ∨ (Contact D ∧ Overlap G) ∨ HasCompletion G ∨ Competing reg G := by
  have v : WidthObstacle reg G := of_not_not fun k => p (t.free_lift reg k)
  rcases v with e|e|e
  · exact .inl e
  · by_cases u : FiniteDiagram reg G
    · exact .inr (.inl ⟨t.overlap_contact reg u e,e⟩)
    exact .inl u
  exact .inr (.inr e)

end Generated

def Residual (reg : Reg Ω) (G : Finset Ω) :=
  ¬ FiniteDiagram reg G ∨ (Contact (leastPosCoreI reg) ∧ Overlap G) ∨
    HasCompletion G ∨ Competing reg G

theorem width_test : CofinalSignedCopy reg D ↔
    ∀ G : Finset Ω, Generated reg D G → Residual reg G → ∀ b < D,
      ∃ f, Copy O G f ∧ ∀ x ∈ G, b < f x ∧ f x < D := by
  rw [generated_iff_cofinal]
  refine ⟨fun t G h _ => t G h,?_⟩
  intro t G h b bd
  by_cases v : ClearLift D G
  · obtain ⟨f,_,c,r⟩ := v.lift ∅ (by simp) b bd
    exact ⟨f,copy_param c (botI_le reg _),r⟩
  exact t G h (h.needed reg v) b bd

theorem generated_residual (k : HighLoss D F G) (t : Generated reg D H) (sub : G ⊆ H) :
    Residual reg H := by
  apply t.needed reg
  intro v
  apply v.lift.no_loss ((botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg))
    (F:=F)
  refine ⟨k.1,t.high,?_⟩
  intro f p l
  have u := Finset.union_subset_union (Finset.Subset.refl F) sub
  obtain ⟨zs,m,w,j⟩ := k.2.2 f (posCopy_mono_subset p u) (fun _ i => l _ (u i))
  exact ⟨zs,m,fun _ i => sub (w _ i),j⟩


end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.free_lift
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Generated.overlap_contact
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.width_test
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.generated_residual
