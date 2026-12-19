import LogicUnity.CrossRepo.JointPinsSignedReach

/-!
# First cut of a family of positive tests

If every finite positive E map preserves a family of tests, no
E row can move even one coordinate across the first cut for that
family. This holds for all widths of the original E, independently
of which widths the tests themselves use.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}
local notation "o" => botElem hreg
variable (u : Supply Ω)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsStageOneParamThreshold (E_lower_param)
variable {F G : Finset Ω} {f g : Ω → Ω} {z : Ω} {t : Ω}


/-- Finite tests preserved by positive E maps. The map is always
required to be increasing separately from the tests. -/
structure Tests (Ω : Type u) [LinearOrder Ω] [WellFoundedLT Ω] where
  keep : Finset Ω → (Ω → Ω) → Prop
  restrict : ∀ {F G f}, F ⊆ G → keep G f → keep F f
  comp : ∀ {F f g}, keep F f → keep (F.image f) g → keep F (g ∘ f)
  of_E : ∀ {F f}, (∀ p ∈ F, ∀ q ∈ F, p < q → f p < f q) →
    (∀ n x y, E n x y → On F n x y → E n (f ∘ x) (f ∘ y)) → keep F f

variable (R : Tests Ω)

structure Placement (R : Tests Ω) (a : Ω) (F : Finset Ω) (f : Ω → Ω) : Prop where
  mono : ∀ p ∈ F, ∀ q ∈ F, p < q → f p < f q
  bound : ∀ p ∈ F, f p < a
  keep : R.keep F f

def Enough (a : Ω) := ∀ F : Finset Ω, ∃ f, Placement R a F f

def First (a : Ω) := IsLeast {b | Enough R b} a

def Closes (a : Ω) :=
  ∀ F : Finset Ω, ∃ f, Placement R a F f ∧ ∀ p ∈ F, p < a → f p = p

variable {R}

theorem Placement.restrict (e : Placement R a F f) (s : G ⊆ F) : Placement R a G f :=
  ⟨fun p h q j t => e.mono p (s h) q (s j) t,fun _ i => e.bound _ (s i),R.restrict s e.keep⟩

theorem Placement.comp (e : Placement R a F f) (v : Placement R b (F.image f) g) :
    Placement R b F (g ∘ f) := by
  have m {x} (i : x ∈ F) := Finset.mem_image_of_mem f i
  exact ⟨fun _ i _ j r => v.mono _ (m i) _ (m j) (e.mono _ i _ j r),
    fun _ i => v.bound _ (m i),R.comp e.keep v.keep⟩

theorem Closes.enough (v : Closes R a) : Enough R a := fun F => by
  obtain ⟨f,e,_⟩ := v F
  exact ⟨f,e⟩

theorem enough_stage (hreg : OmegaRegular Ω) (R : Tests Ω) : Enough R (iterCore hreg 1).val := by
  intro F
  obtain ⟨f,m,b,k⟩ := reflect_below_stageOne hreg F
  exact ⟨f,m,b,R.of_E m k⟩

theorem first_exists (hreg : OmegaRegular Ω) (R : Tests Ω) : ∃ a, First R a := by
  obtain ⟨a,u,v⟩ := (wellFounded_lt : WellFounded ((· < ·) : Ω → Ω → Prop)).has_min
    {b | Enough R b} ⟨_,enough_stage hreg R⟩
  exact ⟨a,u,fun _ e => le_of_not_gt (v _ e)⟩

theorem First.le_stage (v : First R a) : a ≤ S := v.2 (enough_stage hreg R)

theorem First.positive (v : First R a) : o < a := by
  obtain ⟨_,e⟩ := v.1 {(o)}
  exact (botElem_le hreg _).trans_lt (e.bound _ (Finset.mem_singleton_self _))

theorem First.no_cross (v : First R a) : NoCross a := by
  intro n x y e i j l
  by_contra! u
  have r := e.restrict (m:=i) (φ:=id) (fun _ _ ij _ => ij) rfl j
  have d : Enough R (x i) := by
    intro F
    obtain ⟨f,t⟩ := v.1 F
    obtain ⟨g,h⟩ := r.respond (F.image f) (by
      intro b m
      obtain ⟨p,w,rfl⟩ := Finset.mem_image.mp m
      exact (t.bound p w).trans_le u)
    exact ⟨_,t.comp (b:=x i) (g:=g) ⟨h.mono,h.bound,R.of_E h.mono h.keep⟩⟩
  exact l.not_ge (v.2 d)

theorem First.above (v : First R a) (l : p < a) (r : ∀ q ∈ F, a ≤ q) :
    ∃ f, Placement R a F f ∧ ∀ q ∈ F, p < f q := by
  classical
  have h : ¬ Enough R p := fun b => l.not_ge (v.2 b)
  unfold Enough at h
  push Not at h
  obtain ⟨B,y⟩ := h
  obtain ⟨g,t⟩ := v.1 B
  let G := B.image g ∪ F
  obtain ⟨f,k⟩ := v.1 G
  have m := t.comp (k.restrict Finset.subset_union_left)
  have d : ∃ x ∈ B, p ≤ f (g x) := by
    by_contra! w
    exact y _ ⟨m.mono,w,m.keep⟩
  obtain ⟨x,i,j⟩ := d
  have sub : F ⊆ G := Finset.subset_union_right
  exact ⟨f,k.restrict sub,fun q s => j.trans_lt
    (k.mono _ (Finset.mem_union_left _ (Finset.mem_image_of_mem g i))
     _ (sub s) ((t.bound x i).trans_le (r q s)))⟩

theorem First.limit (v : First R a) (l : p < a) : ∃ q < a, p < q := by
  obtain ⟨f,k,r⟩ := v.above (F:={a}) l (by simp)
  exact ⟨f a,k.bound _ (by simp),r _ (by simp)⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Placement.restrict
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Placement.comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Closes.enough
#print axioms LogicUnity.CrossRepo.JointPinsRoom.enough_stage
#print axioms LogicUnity.CrossRepo.JointPinsRoom.first_exists
#print axioms LogicUnity.CrossRepo.JointPinsRoom.First.le_stage
#print axioms LogicUnity.CrossRepo.JointPinsRoom.First.positive
#print axioms LogicUnity.CrossRepo.JointPinsRoom.First.no_cross
#print axioms LogicUnity.CrossRepo.JointPinsRoom.First.above
#print axioms LogicUnity.CrossRepo.JointPinsRoom.First.limit
