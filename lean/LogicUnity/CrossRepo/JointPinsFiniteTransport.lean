import LogicUnity.CrossRepo.JointPinsAdjacentGap
import LogicUnity.CrossRepo.JointPinsLastReturn
import LogicUnity.CrossRepo.JointPinsOrbit

/-!
# Two directions of finite transport on joint pins

The same finite positive copying relation can specify forward
transport or the responses defining E. It composes even when a
coordinate moves up and another one moves down.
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


def Transport (p : Ω) (n : ℕ) (x y : ℕ → Ω) :=
  ∀ F : Finset Ω, (∀ b ∈ F, b < x n) →
    ∃ f, PosCopy (y n) p F f ∧ ∀ i < n, x i ∈ F → f (x i) = y i

theorem Transport.comp {w : ℕ → Ω} (h : Transport p n x y) (v : Transport p n y w) :
    Transport p n x w := by
  classical
  intro F u
  obtain ⟨f,d,l⟩ := h _ u
  obtain ⟨g,e,t⟩ := v (F.image f) (by
    intro a i
    obtain ⟨b,r,rfl⟩ := Finset.mem_image.mp i
    exact d.bound b r)
  have m (b) (i : b ∈ F) := Finset.mem_image_of_mem f i
  refine ⟨g ∘ f,⟨fun _ i _ j s => e.mono _ (m _ i) _ (m _ j) (d.mono _ i _ j s),
    ?_,fun _ i => e.bound _ (m _ i),?_⟩,?_⟩
  · intro b i s
    have b1 := d.fix _ i s
    exact (e.fix _ (m _ i) (b1.trans_lt s)).trans b1
  · intro k A B a s
    exact e.keep _ _ _ (d.keep _ _ _ a s) (fun _ j =>
      ⟨m _ (s _ j).1,m _ (s _ j).2⟩)
  intro i j s
  rw [Function.comp_apply,l i j s]
  exact t i j ((l i j s) ▸ m _ s)

theorem from_E (h : E n x y) (l : p ≤ x 0) : Transport p n y x := by
  intro F v
  obtain ⟨f,g⟩ := h.respond F v
  exact ⟨f,⟨g.mono,fun _ m r => g.fix _ m (r.trans_le l),g.bound,g.keep⟩,
    fun _ i => g.pin _ i.le⟩

theorem Transport.row (h : Transport p n y x) (l : x 0 ≤ p) (s : Shape n x y) :
    E n x y := by
  refine unfold_E.mpr ⟨s,?_⟩
  intro F v
  obtain ⟨f,g,t⟩ := h F v
  refine ⟨f,g.mono,fun _ m r => g.fix _ m (r.trans_le l),?_,g.bound,g.keep⟩
  intro i j m
  rcases j.eq_or_lt with rfl|j
  · exact (lt_irrefl _ (v _ m)).elim
  exact t i j m

theorem transport_iff (s : Shape n x y) : E n x y ↔ Transport (x 0) n y x :=
  ⟨fun h => from_E h le_rfl,fun h => h.row le_rfl s⟩

theorem transport_test {w : ℕ → Ω} (h : E n x y) (f : Transport (x 0) n x y)
    (t : w 0 = x 0) (s : Shape n w y) :
    E n w y ↔ Transport (x 0) n x w :=
  ⟨fun e => f.comp (from_E e t.ge),fun v => ((from_E h le_rfl).comp v).row t.le s⟩

theorem transport_of_map (v : StrictMono f) (fix : ∀ a < p, f a = a)
    (keep : ∀ m u w, E m u w → E m (f ∘ u) (f ∘ w))
    (pin : ∀ i ≤ n, f (x i) = y i) : Transport p n x y := by
  intro F l
  exact ⟨f,⟨fun _ _ _ _ r => v r,fun _ _ => fix _,fun _ i =>
    (v (l _ i)).trans_eq (pin n le_rfl),fun m u w e _ => keep m u w e⟩,
    fun _ j _ => pin _ j.le⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Transport.comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.from_E
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Transport.row
#print axioms LogicUnity.CrossRepo.JointPinsRoom.transport_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.transport_test
#print axioms LogicUnity.CrossRepo.JointPinsRoom.transport_of_map
