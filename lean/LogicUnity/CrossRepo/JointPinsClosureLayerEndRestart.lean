import LogicUnity.CrossRepo.JointPinsClosureTestedRestart

/-!
# The first unbounded limiting start still admits a restart

The first limiting point above the finite successors has
a lower test at its successor. This single new test, with
the exact bound on moving inputs, suffices to continue the
construction to a later genuine region.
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


variable {i : ℕ} {r : Ω}

theorem LayerEnd.test (L : LayerEnd d a) (w : a ⋖ b) (R : Recurrent a) :
    RaisedTest d a b := by
  classical
  refine ⟨{d,a,b},?_,?_⟩
  · intro z m
    simp only [Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl
    exacts [(L.lt.trans w.lt).le,w.le,le_rfl]
  intro F Z u v f H V
  have A : a ∈ F := Z (by simp)
  have B : b ∈ F := Z (by simp)
  have y := V.trans_lt (H.mono _ (Z (by simp)) _ A L.lt)
  have X : Reach (f a) (f b) := H.keep _ _ _ ((next_iff w).mpr R) (fun _ _ => ⟨A,B⟩)
  exact le_of_not_gt fun s =>
    ((L.all _ s).resolve_left y.not_gt).no_reach y (H.mono _ A _ B w.lt) X

theorem LayerEnd.all_tests (L : LayerEnd d a) (w : a ⋖ b) (R : Recurrent a)
    (g : d ≤ r) (k : r ≤ b) : RaisedTest d r b := by
  have K := L.test w R
  rcases k.eq_or_lt with rfl|k
  · exact K.next w
  rcases (w.le_of_lt k).eq_or_lt with rfl|k
  · exact K
  exact ((L.all _ k).resolve_left g.not_gt).test.raise (k.trans w.lt).le

theorem LayerEnd.tested (L : LayerEnd d a) (U : UnboundedStart hreg q d t)
    (w : a ⋖ b) (v : b < t) : TestedCap hreg q d b t := by
  have k := (w.lt.trans v).le
  exact ⟨U.base,U.limit,L.lt.trans w.lt,v,
    fun _ g h => L.all_tests w (L.recurrent hreg U.limit k U.base.bound) g h,
    fun _ _ N u => (L.bound hreg U k N u).trans_lt w.lt⟩

theorem RegionLimit.beyond (U : RegionLimit q d t S)
    (K : MinimalMixed t S) (T : Region q t S)
    (e : E n x y) (h : t < x n) (v : y n < S)
    (j : i < n) (g : d < x i) (l : x i < y i) (u : y i ≤ t)
    (L : LayerEnd d a) (w : a ⋖ b) : b < t := by
  obtain ⟨s,_⟩ := K.lower hreg T e h v j (U.1.trans g) l u
  have X := U.no_finite hreg (g.trans (l.trans s)) T.bound e j g.le l s
    (h.trans_le (e.shape.le _ le_rfl))
  have y := (le_of_not_gt fun k => X (L.all _ k)).trans_lt l
  exact (le_of_not_gt (w.2 y)).trans_lt s

theorem first_unbounded_restart (gap : S < C) :
    ∃ q d a b r t, MinimalMixed t S ∧ UnboundedStart hreg q d t ∧
      LayerEnd d a ∧ a ⋖ b ∧ TestedCap hreg q d b t ∧ b < r ∧
      LevelNet d r S ∧ Region r t S ∧ ¬FixedBetween r t S := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨q,d,t,K,U,J⟩ := unbounded_in_gap hreg gap
  obtain ⟨a,_,L⟩ := layer_end U.far
  obtain ⟨b,w⟩ := exists_covBy_of_noMaxOrder a
  unfold FixedBetween at J
  push Not at J
  obtain ⟨n,x,y,e,h,v,i,j,g,z,m⟩ := J
  have l := (e.shape.le _ j.le).lt_of_ne m
  have u := U.base.proper _ _ _ e v _ j (U.limit.1.trans g).le z
  have V := U.limit.beyond hreg K U.base e h v j g l u L w
  have D := L.tested hreg U w V
  obtain ⟨r,Y,T,k⟩ := K.restart hreg (D.restart hreg) e h v j g l u
  exact ⟨q,d,a,b,r,t,K,U,L,w,D,Y.past,Y.net,T,fun W => m (W _ _ _ e h v i j k z)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.first_unbounded_restart
