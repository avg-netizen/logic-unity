import LogicUnity.CrossRepo.ImageCoreCofinalLiftCompare

/-!
# Positive diagrams in one reached interval

A finite pattern below a pinned pivot moves into a single component
in any prescribed tail below D. One fixed countable signed core
suffices for all patterns above it, with no restriction on the size
of their ambient initial segments.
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

open ImageCoreReachMaxAndMinimalScreen
variable (reg : Reg Ω)
local notation "D" => leastPosCoreI reg

/-- The chosen diagram lies between the two arguments of a pin. -/
def Supported (d : Ω) (H : Finset Ω) : Prop :=
  ∃ a b, d ≤ a ∧ Pin a b ∧ ∀ x ∈ H, a ≤ x ∧ x ≤ b

/-- All finite diagrams above an anchor are supported after an
initial signed copy fixing every point through the anchor. -/
theorem Anchor.support {j : ℕ → Ω} (t : Anchor j) (da : D ≤ j 0)
    (high : ∀ x ∈ H, j 0 ≤ x) :
    ∃ f, Copy (botI reg) H f ∧ Supported D (H.image f) := by
  obtain ⟨k,_,core,w⟩ := t.cofinal reg (t.small 0)
  have c : j 0 < k 0 := w.lt 0
  obtain ⟨f,m,b⟩ := core (insert (j 0) H)
  have i : j 0 ∈ insert (j 0) H := Finset.mem_insert_self _ _
  have sub := Finset.subset_insert (j 0) H
  have p : Pin (j 0) (k 0) := ⟨k 1,w.triple (show 0 < 1 by decide)⟩
  refine ⟨f,⟨fun _ s _ a => m.1 _ (sub s) _ (sub a),
      fun x _ l => ((botI_le reg x).not_gt l).elim,
      fun _ _ a => m.2.2 _ _ (fun _ y => sub (a _ y))⟩,j 0,k 0,da,p,?_⟩
  intro y l
  obtain ⟨x,u,rfl⟩ := Finset.mem_image.mp l
  refine ⟨?_,(b _ (sub u)).le⟩
  rcases (high _ u).lt_or_eq with l|l
  · exact ((m.2.1 _ i c).symm.trans_lt (m.1 _ i _ (sub u) l)).le
  rw [← l,m.2.1 _ i c]

theorem support_cut :
    ∃ a : Ω, D < a ∧ CoreI a ∧ (Set.Iio a).Countable ∧
      ∀ H : Finset Ω, (∀ x ∈ H, a ≤ x) →
        ∃ f, Copy (botI reg) H f ∧ Supported D (H.image f) := by
  obtain ⟨j,l,t⟩ := anchor_above reg ℕ (Iio_leastPosCoreI_countable reg)
  exact ⟨j 0,l,t.core reg,t.small 0,fun _ h => t.support reg l.le h⟩

/-- A single reached component, arbitrarily far above the prescribed
bound, accepts the positive image of the entire diagram. -/
theorem Supported.place (t : Supported D H) (bd : b < D) :
    ∃ r q, b < r ∧ Stopped r ∧ Reach r q ∧ q < D ∧
      ∃ f, PosCopy (botI reg) H f ∧ ∀ x ∈ H, r ≤ f x ∧ f x ≤ q := by
  obtain ⟨a,p,da,⟨z,v⟩,lim⟩ := t
  obtain ⟨ap,pz⟩ := triple_shape v
  obtain ⟨x,xd,bx,s⟩ := exists_stopped_between reg bd
  let G := insert a (insert p (insert z H))
  have ia : a ∈ G := by simp [G]
  have ip : p ∈ G := by simp [G]
  have iz : z ∈ G := by simp [G]
  have sub : H ⊆ G := fun _ i => by simp [G,i]
  have high (y) (i : y ∈ G) : D ≤ y := by
    simp only [G,Finset.mem_insert] at i
    rcases i with e|e|e|e
    exacts [da.trans_eq e.symm,(da.trans ap.le).trans_eq e.symm,
      (da.trans (ap.trans pz).le).trans_eq e.symm,da.trans (lim _ e).1]
  obtain ⟨f,m,u,_⟩ := screened_positive reg (F:=∅) (by simp) high xd
  have pin : Pin (f a) (f p) := ⟨f z,m.2.2 [a,p,z] 1 (by simp [ia,ip,iz]) v⟩
  have k := reach_reachRoot reg (f a)
  have xr : x ≤ reachRoot reg (f a) :=
    le_of_not_gt fun b => s _ b (k.trim b.le (u _ ia).1.le)
  refine ⟨_,_,bx.trans_le xr,stopped_reachRoot reg _,k.trans pin.reach,(u _ ip).2,
    f,⟨fun _ i _ j => m.1 _ (sub i) _ (sub j),
      fun y _ l => ((botI_le reg y).not_gt l).elim,fun _ _ i => m.2.2 _ _ (fun _ j => sub (i _ j))⟩,
    ?_⟩
  intro y i
  obtain ⟨a1,a2⟩ := lim y i
  constructor
  · rcases a1.lt_or_eq with l|l
    exacts [k.1.trans (m.1 _ ia _ (sub i) l).le,k.1.trans_eq (congrArg f l)]
  rcases a2.lt_or_eq with l|l
  exacts [(m.1 _ (sub i) _ ip l).le,(congrArg f l).le]

theorem common_intervals :
    ∃ a : Ω, D < a ∧ CoreI a ∧ (Set.Iio a).Countable ∧
      ∀ H : Finset Ω, (∀ x ∈ H, a ≤ x) → ∀ b < D,
        ∃ r q, b < r ∧ Stopped r ∧ Reach r q ∧ q < D ∧
          ∃ f, PosCopy (botI reg) H f ∧ ∀ x ∈ H, r ≤ f x ∧ f x ≤ q := by
  obtain ⟨a,l,c,t,u⟩ := support_cut reg
  refine ⟨a,l,c,t,?_⟩
  intro H hi b bd
  obtain ⟨f,k,p⟩ := u H hi
  obtain ⟨r,q,br,s,m,v,g,y,e⟩ := p.place reg bd
  have sub (x) (i : x ∈ H) := Finset.mem_image_of_mem f i
  exact ⟨r,q,br,s,m,v,_,posCopy_comp le_rfl (posCopy_of_copy k) sub y,
    fun _ i => e _ (sub _ i)⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.support_cut
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Supported.place
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.common_intervals

