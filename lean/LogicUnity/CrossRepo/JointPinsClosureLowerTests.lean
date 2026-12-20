import LogicUnity.CrossRepo.JointPinsClosureStarts

/-!
# Lower bounds on images relative to a fixed point

A test for a successor uses only points through that successor.
At a limit, the test may also use its immediate successor. Such
bounds propagate across all finite sets of strict reach sources.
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


variable {r b' : Ω} {i : ℕ}

def LowerTest (q z u : Ω) :=
  ∃ A : Finset Ω, (∀ x ∈ A, x ≤ u) ∧
    ∀ F, A ⊆ F → ∀ a b f, PosCopy a b F f → f q = q → z ≤ f z

def Step (z : Ω) := ∃ u, u ⋖ z

def GuardedAt (q z : Ω) :=
  (Step z ∧ LowerTest q z z) ∨
  (¬Step z ∧ Recurrent z ∧ ∀ u, z ⋖ u → LowerTest q z u)

def Guarded (q a : Ω) := ∀ z, q < z → z ≤ a → GuardedAt q z

theorem LowerTest.base (q : Ω) : LowerTest q q q :=
  ⟨∅,by simp,fun _ _ _ _ _ _ k => k.ge⟩

theorem LowerTest.raise (D : LowerTest q d a) (l : a ≤ b) : LowerTest q d b := by
  obtain ⟨F,M,H⟩ := D
  exact ⟨F,fun _ m => (M _ m).trans l,H⟩

theorem GuardedAt.test (D : GuardedAt q d) (w : d ⋖ r) : LowerTest q d r :=
  D.elim (fun h => h.2.raise w.le) (fun h => h.2.2 _ w)

theorem LowerTest.next (D : LowerTest q d r) (w : d ⋖ r) : LowerTest q r r := by
  classical
  obtain ⟨A,m,K⟩ := D
  refine ⟨insert d (insert r A),?_,?_⟩
  · intro x u
    simp only [Finset.mem_insert] at u
    rcases u with rfl|rfl|u
    exacts [w.le,le_rfl,m _ u]
  intro F u a b f H k
  have J := K F (fun _ m => u (by simp [m])) _ _ _ H k
  exact le_of_not_gt (w.2 (J.trans_lt (H.mono _ (u (by simp)) _ (u (by simp)) w.lt)))

theorem StartReach.held (T : StartReach (o) q p t)
    (A : Aligned q t c) (e : E n x y) (k : y n < c)
    (j : i < n) (g : q < x i) (v : x i ≤ t) (D : GuardedAt q (x i)) :
    x i = y i := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  refine (e.shape.le _ j.le).eq_or_lt.resolve_right ?_
  intro m
  have B := e.shape.right _ _ j le_rfl
  have V : y i ≤ t := le_of_not_gt fun h => v.not_gt (Level.above T.lvl e j.le h)
  obtain ⟨r,w⟩ := exists_covBy_of_noMaxOrder (x i)
  obtain ⟨X,u,K⟩ := D.test w
  have l : r ≤ y i := le_of_not_gt (w.2 m)
  let G := insert q (insert (x i) (insert (y i) X))
  have Q : q ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  obtain ⟨f,H,J⟩ := A _ _ _ e k i j (g.trans m) V G (by
    intro z b
    simp only [G,Finset.mem_insert] at b
    rcases b with rfl|rfl|rfl|b
    exacts [g.trans (m.trans B),m.trans B,B,((u _ b).trans l).trans_lt B])
  have U : PosCopy (x n) (x 0) G f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have low := K G (fun _ b => by simp [G,b]) _ _ _ U (J _ Q le_rfl)
  exact (lt_irrefl _) ((low.trans_lt (H.mono _ (by simp [G]) _ Y m)).trans_eq
    (H.pin _ j.le Y))

theorem StartReach.guarded_finite (T : StartReach (o) q p t)
    (A : Aligned q t c) (Z : Quiet q c) (h : a ≤ t) (u : a < c)
    (B : (Starts q a).Finite) : Guarded q a := by
  intro z
  induction z using WellFoundedLT.induction with
  | ind z ih =>
    intro g v
    by_cases K : Step z
    · left
      refine ⟨K,?_⟩
      obtain ⟨b,w⟩ := K
      have k : q ≤ b := w.le_of_lt g
      rcases k.eq_or_lt with rfl|s
      · exact ((LowerTest.base _).raise w.le).next w
      exact ((ih _ w.lt s (w.le.trans v)).test w).next w
    have M : ∀ d < z, ∃ b < z, d < b := by
      intro d m
      by_contra! k
      exact K ⟨d,m,fun _ h u => h.not_ge (k _ u)⟩
    have Y : Quiet z c := by
      intro n x y e j k i s l
      rcases lt_trichotomy (x i) q with d|d|d
      · exact Z _ _ _ e (g.le.trans j) k _ s d
      · exact d.trans ((T.q_iff hreg e s).mp d).symm
      exact T.held hreg A e k s d (l.le.trans (v.trans h)) (ih _ l d (l.le.trans v))
    have R := quiet_recurrent Y (v.trans_lt u) g M
    exact .inr ⟨K,R,fun r w => Starts.test hreg (B.subset (Starts.lower v)) g w R⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.held
#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.guarded_finite
