import LogicUnity.CrossRepo.JointPinsClosureFirstGuard

/-!
# The first missed lower test is harmless for parameters

Whenever the first missing test through an immediate successor
occurs, the following point completes the missing tests. The
whole block and every later finite successor inside the reach
are consequently fixed parameters.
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


open JointPinsFiniteGapRigidity
variable {r : Ω}

def AllTests (q a : Ω) := ∀ z, q < z → z ≤ a → LowerTest q z a

theorem LowerTest.push (D : LowerTest q d b) (w : d ⋖ r) (l : r ≤ b) : LowerTest q r b := by
  classical
  obtain ⟨A,m,K⟩ := D
  refine ⟨insert d (insert r A),?_,?_⟩
  · intro x u
    simp only [Finset.mem_insert] at u
    rcases u with rfl|rfl|u
    exacts [w.le.trans l,l,m _ u]
  intro F u a c f H k
  have J := K F (fun _ m => u (by simp [m])) _ _ _ H k
  exact le_of_not_gt (w.2 (J.trans_lt (H.mono _ (u (by simp)) _ (u (by simp)) w.lt)))

theorem AllTests.next (A : AllTests q a) (g : q ≤ a) (w : a ⋖ b) : AllTests q b := by
  intro z h u
  rcases u.eq_or_lt with rfl|l
  · rcases g.eq_or_lt with rfl|g
    · exact ((LowerTest.base _).raise w.le).next w
    exact ((A _ g le_rfl).raise w.le).next w
  exact (A _ h (w.le_of_lt l)).raise w.le

theorem AllTests.finite (A : AllTests q a) (g : q ≤ a)
    (I : IterSucc n a b) : AllTests q b := by
  induction n generalizing b with
  | zero =>
    obtain rfl := iterSucc_zero.mp I
    exact A
  | succ n ih =>
    obtain ⟨r,k,w⟩ := I
    exact (ih k).next (g.trans (iterSucc_le k)) w

theorem StartReach.first_block (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q S) (nz : o < q)
    (g : q < d) (v : d ≤ t) (G : ∀ z < d, Guarded q z)
    (B : ¬ GuardedAt q d) (w : d ⋖ r) (j : r ⋖ b) :
    b ≤ t ∧ AllTests q b := by
  obtain ⟨W,_,H⟩ := T.first_guard hreg L Q nz g v G B w j
  refine ⟨le_of_not_gt fun l => v.not_gt (Level.above T.lvl W le_rfl l),?_⟩
  intro z h u
  have r' := H.push w j.le
  rcases u.eq_or_lt with e|e
  · subst z; exact r'.push j le_rfl
  rcases (j.le_of_lt e).eq_or_lt with k|k
  · subst z; exact r'
  rcases (w.le_of_lt k).eq_or_lt with m|m
  · subst z; exact H
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨y,K⟩ := exists_covBy_of_noMaxOrder z
  have p := (le_of_not_gt (K.2 m)).trans (w.le.trans j.le)
  exact (((G _ m) _ h le_rfl).test K).raise p

theorem StartReach.fixed_first_block (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q S) (nz : o < q) (V : FixedParam S q)
    (g : q < d) (v : d ≤ t) (G : ∀ z < d, Guarded q z)
    (B : ¬ GuardedAt q d) (w : d ⋖ r) (j : r ⋖ b) :
    FixedParam S b ∧ ∀ a m, IterSucc m b a → a ≤ t → FixedParam S a := by
  obtain ⟨l,A⟩ := T.first_block hreg L Q nz g v G B w j
  have h := g.trans (w.lt.trans j.lt)
  refine ⟨T.fixed_tested hreg L Q nz V A h l,?_⟩
  intro a m I t'
  exact T.fixed_tested hreg L Q nz V (A.finite h.le I) (h.trans_le (iterSucc_le I)) t'

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.first_block
#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.fixed_first_block
