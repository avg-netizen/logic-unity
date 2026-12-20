import LogicUnity.CrossRepo.JointPinsClosureLowerTests

/-!
# Terminal rows across a tested successor

When a terminal pair crosses a successor with lower tests, the
row has no preceding pin at or above the base. Such a pin would
force a response fixing the base, contrary to the lower test for
the terminal source.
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


variable {r : Ω} {i : ℕ}

theorem Guarded.test (G : Guarded q a) (K : Step a) (g : q < d) (l : d ≤ a) :
    LowerTest q d a := by
  rcases G _ g l with H|⟨J,_,H⟩
  · exact H.2.raise l
  obtain ⟨s,w⟩ := K
  have b : d < a := l.lt_of_ne fun e => J (e.symm ▸ (show Step a from ⟨s,w⟩))
  obtain ⟨u,m,j⟩ := (@wellFounded_lt Ω _ _).has_min {z | d < z} ⟨a,b⟩
  have W : d ⋖ u := ⟨m,fun x h l => j _ h l⟩
  exact (H _ W).raise (le_of_not_gt (W.2 b))

theorem StartReach.response_base (T : StartReach (o) q p t)
    (A : Aligned q t c) (e : E n x y) (b : y n < c)
    (k : q < x n) (v : y n ≤ t) (L : n = 0 ∨ ∃ i < n, q ≤ y i)
    (F : Finset Ω) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ f q = q := by
  classical
  let B := insert q F
  have Q : q ∈ B := Finset.mem_insert_self _ _
  have M : F ⊆ B := Finset.subset_insert _ _
  have d : ∀ z ∈ B, z < y n := by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [k.trans_le (e.shape.le _ le_rfl),low _ m]
  suffices H : ∃ f, Response n x y E E B f ∧ f q = q by
    obtain ⟨f,H,U⟩ := H
    have J : PosCopy (x n) (x 0) B f := ⟨H.mono,H.fix,H.bound,H.keep⟩
    have R := J.restrict M
    exact ⟨f,⟨R.mono,R.fix,fun _ h m => H.pin _ h (M m),R.bound,R.keep⟩,U⟩
  rcases L with rfl|⟨i,j,h⟩
  · obtain ⟨f,H⟩ := e.respond _ d
    exact ⟨f,H,H.fix _ Q k⟩
  rcases h.eq_or_lt with r|r
  · obtain ⟨f,H⟩ := e.respond _ d
    have z := (H.pin _ j.le (r ▸ Q)).trans ((T.q_iff hreg e j).mpr r.symm)
    exact ⟨f,H,(congrArg f r).trans z⟩
  obtain ⟨f,H,K⟩ := A _ _ _ e b i j r ((e.shape.right _ _ j le_rfl).le.trans v) B d
  exact ⟨f,H,K _ Q le_rfl⟩

theorem StartReach.low_terminal (T : StartReach (o) q p t)
    (A : Aligned q t c) (G : Guarded q a) (K : Step a) (v : a ≤ t)
    (e : E n x y) (b : y n < c)
    (g : q < x n) (l : x n ≤ a) (u : a < y n) :
    0 < n ∧ ∀ i < n, y i < q := by
  classical
  have J : y n ≤ t :=
    le_of_not_gt fun d => (l.trans v).not_gt (Level.above T.lvl e le_rfl d)
  have N : ¬(n = 0 ∨ ∃ i < n, q ≤ y i) := by
    intro L
    obtain ⟨F,m,Y⟩ := G.test K g l
    obtain ⟨f,H,Q⟩ := T.response_base hreg A e b g J L (insert (x n) F) (by
      intro z j
      rcases Finset.mem_insert.mp j with rfl|j
      exacts [l.trans_lt u,(m _ j).trans_lt u])
    have U : PosCopy (x n) (x 0) (insert (x n) F) f := ⟨H.mono,H.fix,H.bound,H.keep⟩
    exact (Y _ (Finset.subset_insert _ _) _ _ _ U Q).not_gt
      (H.bound _ (Finset.mem_insert_self _ _))
  exact ⟨Nat.pos_of_ne_zero (fun h => N (.inl h)),
    fun i j => lt_of_not_ge (fun h => N (.inr ⟨i,j,h⟩))⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.low_terminal
