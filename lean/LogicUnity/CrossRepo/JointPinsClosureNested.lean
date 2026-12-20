import LogicUnity.CrossRepo.JointPinsClosureRegionNet

/-!
# The next relative interval

At a limit of lower relative levels, an age relation to the next
level becomes the greatest reach. A proper coordinate in that
reach cannot cross its lower endpoint from below. Testing the
reach forces the lower endpoint to stay at or above itself.
-/
namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω} {r u : Ω}

structure Nested (q d a t c : Ω) : Prop where
  outer : Region q t c
  low : q < d
  high : d < a
  sub : a ≤ t
  net : LevelNet q d c
  level : PrefixLevel q a
  age : Age q d a

theorem Nested.top (H : Nested q d a t c) : IsGreatest {z | Reach d z} a := by
  refine ⟨H.outer.net_transfer H.net (H.high.le.trans H.sub)
    (H.sub.trans H.outer.bound.le) H.age,?_⟩
  intro z r
  exact H.level.blocks ((show Reach d z from r).param H.low) H.high.le

theorem Nested.pass (H : Nested q d a t c) (e : E n x y) (b : y n < c)
    (j : i < n) (l : d ≤ y i) (u : y i ≤ a) : d ≤ x i := by
  have k := H.outer.over e b j (H.low.trans_le l) (u.trans H.sub)
  by_contra! z
  obtain ⟨w,h,_,v,L,_⟩ := H.net _ z
  exact (v.trans_le l).not_ge
    (H.outer.pin L (v.le.trans (H.high.le.trans H.sub)) e b j k h)

theorem Nested.proper (H : Nested q d a t c) (e : E n x y) (b : y n < c)
    (j : i < n) (l : d ≤ x i) (u : x i ≤ a) : y i ≤ a :=
  H.outer.pin H.level H.sub e b j (H.low.trans_le l) u

include hreg in
theorem Nested.pass_bound (H : Nested q d a t c)
    (G : PosCopy u r F f) (Q : q ∈ F) (D : d ∈ F) (B : b ∈ F)
    (l : d ≤ b) (v : b ≤ a) (h : f q = q) (k : d ≤ f b) : d ≤ f d := by
  have R : Reach (f d) (f b) :=
    G.keep _ _ _ (Reach.lower H.top.1 l v) (fun _ _ => ⟨D,B⟩)
  have g := h.ge.trans_lt (G.mono _ Q _ D H.low)
  exact le_of_not_gt fun s => H.net.clear hreg g s (R.lower s.le k)

include hreg in
theorem Nested.fixed_iff (H : Nested q d a t c) (e : E n x y)
    (b : y n < c) (j : i < n) : x i = d ↔ y i = d := by
  classical
  constructor
  · intro eq
    have v := H.proper e b j eq.ge (eq.le.trans H.high.le)
    rcases (eq.ge.trans (e.shape.le _ j.le)).eq_or_lt with z|z
    · exact z.symm
    let G := ({q,d,y i} : Finset Ω)
    have Q : q ∈ G := by simp [G]
    have D : d ∈ G := by simp [G]
    have Y : y i ∈ G := by simp [G]
    have l := e.shape.right _ _ j le_rfl
    obtain ⟨f,K,M⟩ := H.outer.fixed _ _ _ e b i j (H.low.trans z).le (v.trans H.sub) G (by
      intro r m
      simp only [G,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with rfl|rfl|m
      exacts [H.low.trans (z.trans l),z.trans l,m.trans_lt l])
    have Z := (K.pin _ j.le Y).trans eq
    have J : PosCopy (x n) (x 0) G f := ⟨K.mono,K.fix,K.bound,K.keep⟩
    exact ((H.pass_bound hreg J Q D Y z.le v (M _ Q le_rfl) Z.ge).not_gt
      ((K.mono _ D _ Y z).trans_eq Z)).elim
  intro eq
  exact le_antisymm ((e.shape.le _ j.le).trans_eq eq)
    (H.pass e b j eq.ge (eq.le.trans H.high.le))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Nested.top
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Nested.fixed_iff
