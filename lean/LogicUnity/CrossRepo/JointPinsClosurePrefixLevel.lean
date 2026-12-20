import LogicUnity.CrossRepo.JointPinsClosureRestoreAbove

/-!
# The first blocked extension relative to a fixed prefix

A failure of the one-step age relation is equivalent to a finite
test forcing the cut upward whenever the initial segment is fixed.
This one test rules out every terminal pair straddling the cut
in a row with a proper pin at or above the base.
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


variable {r : Ω}

def PrefixLevel (q a : Ω) :=
  ∃ A : Finset Ω, (∀ z ∈ A, z ≤ a) ∧
    ∀ F, A ⊆ F → ∀ v u f, PosCopy v u F f → (∀ z ∈ F, z ≤ q → f z = z) → a ≤ f a

theorem LowerTest.to_level (D : LowerTest q a a) (g : q ≤ a) : PrefixLevel q a := by
  classical
  obtain ⟨A,K,J⟩ := D
  refine ⟨insert q A,?_,?_⟩
  · intro z m
    exact (Finset.mem_insert.mp m).elim (fun e => e.le.trans g) (K _)
  intro F M v u f H Z
  exact J _ (fun _ j => M (Finset.mem_insert_of_mem j)) _ _ _ H
    (Z _ (M (Finset.mem_insert_self _ _)) le_rfl)

theorem prefix_level_iff (g : q < a) (w : a ⋖ b) :
    PrefixLevel q a ↔ ¬Age q a b := by
  classical
  constructor
  · rintro ⟨A,m,J⟩ H
    let F := insert a A
    have p : a ∈ F := Finset.mem_insert_self _ _
    obtain ⟨f,K⟩ := E.respond H F (by
      intro z r
      rcases Finset.mem_insert.mp r with rfl|r
      exacts [w.lt,(m _ r).trans_lt w.lt])
    have M : PosCopy a q F f := ⟨K.mono,K.fix,K.bound,K.keep⟩
    refine (J F (Finset.subset_insert _ _) _ _ _ M ?_).not_gt (M.bound _ p)
    intro z m l
    rcases l.eq_or_lt with rfl|l
    exacts [K.pin 0 (by decide) m,M.fix _ m l]
  intro N
  by_contra B
  unfold PrefixLevel at B
  push Not at B
  refine N (unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩)
  · intro i j k h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact g
  · intro i j k h
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 1 := by omega
    exact g.trans w.lt
  · intro i j
    interval_cases i
    exacts [le_rfl,w.le]
  intro F low
  obtain ⟨G,U,v,u,f,H,K,L⟩ := B (insert a F) (by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [le_rfl,w.le_of_lt (low _ m)])
  have V : F ⊆ G := fun _ m => U (Finset.mem_insert_of_mem m)
  have R := H.restrict V
  refine ⟨f,R.mono,fun _ m r => K _ (V m) (show _ < q from r).le,?_,?_,R.keep⟩
  · intro i j r
    interval_cases i
    exacts [K _ (V r) le_rfl,(lt_irrefl b (low _ r)).elim]
  intro z m
  rcases (w.le_of_lt (low _ m)).eq_or_lt with h|h
  · exact (congrArg f h).trans_lt L
  exact (H.mono _ (V m) _ (U (Finset.mem_insert_self _ _)) h).trans L

theorem StartReach.short_level (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Z' : Quiet q c) (nz : o < q) (K : PrefixLevel q a) (v : a ≤ t)
    (e : E n x y) (b : y n < c) (j : q < x n)
    (l : x n ≤ a) (u : a < y n) :
    0 < n ∧ ∀ i < n, y i < q := by
  classical
  have Z : y n ≤ t :=
    le_of_not_gt fun d => (l.trans v).not_gt (Level.above T.lvl e le_rfl d)
  have N : ¬(n = 0 ∨ ∃ i < n, q ≤ y i) := by
    intro R
    obtain ⟨F,m,Y⟩ := K
    let B := insert q (insert a F)
    have M : F ⊆ B := fun _ m => by simp [B,m]
    have Q : q ∈ B := by simp [B]
    have P : a ∈ B := by simp [B]
    have d : ∀ z ∈ B, z < y n := by
      intro z r
      simp only [B,Finset.mem_insert] at r
      rcases r with rfl|rfl|r
      exacts [j.trans_le (l.trans u.le),u,(m _ r).trans_lt u]
    obtain ⟨f,H,U⟩ := T.response_base hreg (T.aligned hreg L Z' nz) e b j Z R B d
    have G : PosCopy (x n) (x 0) B f := ⟨H.mono,H.fix,H.bound,H.keep⟩
    have W := quiet_copy hreg L Z' nz G (fun _ r => (d _ r).trans b) j.le
      (l.trans (u.le.trans b.le)) (by
        intro z m k
        rcases k.eq_or_lt with rfl|k
        · exact U.ge
        exact U.ge.trans (H.mono _ Q _ m k).le)
    refine (Y _ M _ _ _ W ?_).not_gt ((W.bound _ P).trans_le l)
    intro z m r
    rcases r.eq_or_lt with eq|r
    · subst z
      exact (show resetAt q f q = f q from if_neg (lt_irrefl _)).trans U
    exact W.fix _ m r
  exact ⟨Nat.pos_of_ne_zero (fun h => N (.inl h)),
    fun i j => lt_of_not_ge (fun h => N (.inr ⟨i,j,h⟩))⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.prefix_level_iff
#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.short_level
