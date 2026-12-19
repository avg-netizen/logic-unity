import LogicUnity.CrossRepo.JointPinsOrbitSquare

/-!
# Testing the first application equation on arbitrary points

For j with critical point p, a square must fix the gap up to j p
and take j a to j (j a). Test those two prescriptions together
on finite increasing lists, allowing any tested points between
successive pins. No choice of a single global square is assumed.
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

open JointPinsSlidingDichotomy JointPinsParamClosureEquiv JointPinsStageOneParamThreshold
open JointPinsLaneTwoSidedPin


variable {j : Ω → Ω}

def PreservesOn (F : Finset Ω) (f : Ω → Ω) :=
  ∀ n x y, E n x y → On F n x y → E n (f ∘ x) (f ∘ y)

structure AppOn (j : Ω → Ω) (p : Ω) (F : Finset Ω) (f : Ω → Ω) : Prop where
  mono : OrderOn F f
  keep : PreservesOn F f
  fix : ∀ z ∈ F, z < j p → f z = z
  eq : ∀ z, j z ∈ F → f (j z) = j (j z)

def LocalApplication (j : Ω → Ω) (p : Ω) := ∀ F : Finset Ω, ∃ f, AppOn j p F f

def InPins (j : Ω → Ω) (p a : Ω) := a < j p ∨ a ∈ Set.range j

def desired (j : Ω → Ω) (p a : Ω) : Ω := if a < j p then a else j a

def Pins (j : Ω → Ω) (p : Ω) (n : ℕ) (x : ℕ → Ω) :=
  x 0 = p ∧ (∀ i k, i < k → k ≤ n → x i < x k) ∧ ∀ i ≤ n, InPins j p (x i)

def ApplicationRows (j : Ω → Ω) (p : Ω) :=
  ∀ n x, Pins j p n x → E n (desired j p ∘ x) (j ∘ x)

theorem desired_image (h : Mover j p) (a : Ω) : desired j p (j a) = j (j a) := by
  unfold desired
  split
  next t => simp only [h.fix _ (h.mono.lt_iff_lt.mp t)]
  rfl

theorem desired_mono (h : Mover j p) : StrictMono (desired j p) := by
  intro u v k
  unfold desired
  split_ifs with a b
  · exact k
  · exact k.trans_le h.mono.le_apply
  · exact (a (k.trans (by assumption))).elim
  exact h.mono k

theorem AppOn.pin (h : Mover j p) (v : AppOn j p F f) (i : a ∈ F) (d : InPins j p a) :
    f a = desired j p a := by
  rcases d with e|⟨b,rfl⟩
  · rw [v.fix _ i e,desired,if_pos e]
  exact (v.eq _ i).trans (desired_image h _).symm

theorem row_iff (h : Mover j p) (v : Pins j p n x) :
    E n (desired j p ∘ x) (j ∘ x) ↔ Transport p n x (desired j p ∘ x) := by
  obtain ⟨e,l,_⟩ := v
  have shape : Shape n (desired j p ∘ x) (j ∘ x) := by
    refine ⟨fun i k a b => desired_mono h (l i k a b),fun i k a b => h.mono (l i k a b),?_⟩
    intro i _
    simp only [Function.comp_apply,desired]
    split
    exacts [h.mono.le_apply,le_rfl]
  have row := h.row l e.le
  have f := transport_of_map (x:=x) (y:=j ∘ x) (n:=n) h.mono h.fix h.keep (fun _ _ => rfl)
  have t : (desired j p ∘ x) 0 = x 0 := by
    rw [Function.comp_apply,e,desired,if_pos h.moves]
  exact (transport_test row (e.symm ▸ f) t shape).trans (by rw [e])

theorem LocalApplication.rows (h : Mover j p) (v : LocalApplication j p) :
    ApplicationRows j p := by
  classical
  intro n x e
  apply (row_iff h e).mpr
  intro F low
  let G := F ∪ (Finset.range (n+1)).image x
  have sub : F ⊆ G := Finset.subset_union_left
  have m (i) (t : i ≤ n) : x i ∈ G :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem _
      (Finset.mem_range.mpr (Nat.lt_succ_of_le t)))
  obtain ⟨f,a⟩ := v G
  refine ⟨f,⟨fun _ i _ j => a.mono _ (sub i) _ (sub j),
    fun _ i l => a.fix _ (sub i) (l.trans h.moves),?_,?_⟩,?_⟩
  · intro z s
    exact (a.mono _ (sub s) _ (m _ le_rfl) (low _ s)).trans_eq
      (a.pin h (m _ le_rfl) (e.2.2 _ le_rfl))
  · exact fun _ _ _ u t => a.keep _ _ _ u (fun _ i => ⟨sub (t _ i).1,sub (t _ i).2⟩)
  exact fun _ l i => a.pin h (sub i) (e.2.2 _ l.le)


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.desired_image
#print axioms LogicUnity.CrossRepo.JointPinsRoom.desired_mono
#print axioms LogicUnity.CrossRepo.JointPinsRoom.AppOn.pin
#print axioms LogicUnity.CrossRepo.JointPinsRoom.row_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.LocalApplication.rows
