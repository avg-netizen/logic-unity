import LogicUnity.CrossRepo.ImageCoreUnarySplice

/-!
# Exact coverage as cofinal copying with one additional unary predicate

At the least positive core the high points all have the same
terminal type over any given finite low set. A signed copy may
therefore be sought entirely inside one prescribed class.
-/

namespace LogicUnity.CrossRepo.ImageCoreBlocks

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse ImageCorePosCollapseAndTruncation

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}
local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg


local notation "D" => leastPosCoreI reg

def Retype (d a : Ω) := ∀ F G : Finset Ω, (∀ x ∈ F, x < d) → (∀ y ∈ G, d ≤ y) →
  ∀ b < d, ∃ g, Copy (botI reg) G g ∧
    (∀ y ∈ G, b < g y ∧ g y < a) ∧ ∀ y ∈ G, TerminalType F y = TerminalType F (g y)

def InClass (d a : Ω) := ∀ F G : Finset Ω, (∀ x ∈ F, x < d) → (∀ y ∈ G, d ≤ y) →
  ∀ b < d, ∃ g, Copy (botI reg) G g ∧
    ∀ y ∈ G, b < g y ∧ g y < a ∧ TerminalType F (g y) = TerminalType F d

theorem retype_of_covers (h : Covers d a) : Retype reg d a := by
  classical
  intro F G low high b v
  let H := insert b (F ∪ G)
  have l : F ⊆ H := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have r : G ⊆ H := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have m : b ∈ H := Finset.mem_insert_self _ _
  obtain ⟨g,u,t⟩ := h H
  have w := copy_mono_subset u r
  refine ⟨g,⟨w.1,fun _ k s => w.2.1 _ k (s.trans_le (botI_le reg d)),w.2.2⟩,?_,
    fun _ i => copy_type low u l (r i)⟩
  intro y i
  exact ⟨(u.2.1 b m v).symm.trans_lt (u.1 _ m _ (r i) (v.trans_le (high _ i))),t _ (r i)⟩

theorem covers_of_retype (h : Retype reg d a) (u : botI reg < d) (e : d ≤ a) (s : Stopped d) : Covers d a := by
  classical
  intro H
  let L := H.filter (· < d)
  let R := H.filter (d ≤ ·)
  have lr : L ∪ R = H := by
    ext x
    simp only [L,R,Finset.mem_union,Finset.mem_filter]
    exact ⟨fun w => w.elim And.left And.left,fun w =>
      (lt_or_ge x d).imp (And.intro w) (And.intro w)⟩
  have l : ∀ x ∈ L, x < d := fun _ i => (Finset.mem_filter.mp i).2
  have r : ∀ x ∈ R, d ≤ x := fun _ i => (Finset.mem_filter.mp i).2
  obtain ⟨b,v,_,w⟩ := s.screen u l
  obtain ⟨g,m,t,y⟩ := h L R l r b v
  rw [←lr]
  refine ⟨_,w.splice v r m (fun _ i => (t _ i).1) y,?_⟩
  intro x i
  rcases Finset.mem_union.mp i with j|j
  · rw [if_pos (l _ j)]
    exact (l _ j).trans_le e
  rw [if_neg (r _ j).not_gt]
  exact (t _ j).2

theorem coverage_iff_retype (u : botI reg < d) (e : d ≤ a) (s : Stopped d) :
    Covers d a ↔ Retype reg d a := ⟨retype_of_covers reg,fun h => covers_of_retype reg h u e s⟩

theorem least_type (h : ∀ x ∈ F, x < D) (v : D ≤ a) :
    TerminalType F a = TerminalType F D := by
  funext xs l
  apply propext
  apply and_congr_right
  intro s
  exact least_terminal reg v (fun _ m => h _ (s _ m))

theorem least_coverage (e : D ≤ a) : Covers D a ↔ InClass reg D a := by
  have u := (botI_lt_posStageOneI reg).trans_le (posStageOneI_le_leastPosCoreI reg)
  rw [coverage_iff_retype reg u e ((least_blocks reg).stopped reg)]
  constructor
  · intro k F G l r b v
    obtain ⟨g,m,t,y⟩ := k F G l r b v
    exact ⟨g,m,fun _ i => ⟨(t _ i).1,(t _ i).2,(y _ i).symm.trans (least_type reg l (r _ i))⟩⟩
  intro k F G l r b v
  obtain ⟨g,m,t⟩ := k F G l r b v
  exact ⟨g,m,fun _ i => ⟨(t _ i).1,(t _ i).2.1⟩,fun _ i =>
    (least_type reg l (r _ i)).trans (t _ i).2.2.symm⟩

theorem least_eq_signed : D = C ↔ InClass reg D D := by
  rw [←least_coverage reg le_rfl,←coreI_iff_covers]
  exact ⟨fun e => e.symm ▸ (leastCoreI_spec reg).2.2.1,fun h =>
    le_antisymm (leastPosCoreI_le_leastCoreI reg) ((leastCoreI_spec reg).2.2.2.2 _ h)⟩

theorem signed_at_least (e : S = D) : S = C ↔ InClass reg S S := by
  rw [e]
  exact least_eq_signed reg


end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.retype_of_covers
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.covers_of_retype
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.coverage_iff_retype
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.least_type
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.least_coverage
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.least_eq_signed
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.signed_at_least
