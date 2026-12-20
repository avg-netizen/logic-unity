import LogicUnity.CrossRepo.JointPinsClosureDeepBoundary

/-!
# Relative intervals with a greatest reach

For a lower endpoint q, responses at proper pins from q through
the last reach can fix the whole initial segment through q.
Terminal pairs escaping a relative interval must be treated
separately, since the upper endpoint need not be a global level.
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


variable {i : ℕ}

def FixThrough (q : Ω) (n : ℕ) (x y : ℕ → Ω) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z < y n) →
    ∃ f, Response n x y E E F f ∧ ∀ z ∈ F, z ≤ q → f z = z

def Outside (q : Ω) (A : Finset Ω) (n : ℕ) (x y : ℕ → Ω) :=
  0 < n ∧ (∀ i < n, y i < q) ∧
  ∀ (F : Finset Ω) (u : Ω) (f : Ω → Ω), A ⊆ F → On F n x y →
    PosCopy u q F f → q ∈ F → f q = q → x n ≤ f (y n) → At n x y (x n) (f (y n))

def Exterior (q t c : Ω) (A : Finset Ω) :=
  (∀ z ∈ A, z ≤ q) ∧ ∀ n (x y : ℕ → Ω), E n x y → y n < c →
    q < x n → x n ≤ t → t < y n → Outside q A n x y

structure Region (q t c : Ω) : Prop where
  lt : q < t
  bound : t < c
  top : IsGreatest {z | Reach q z} t
  proper : ∀ n (x y : ℕ → Ω), E n x y → y n < c →
    ∀ i < n, q ≤ x i → x i ≤ t → y i ≤ t
  fixed : ∀ n (x y : ℕ → Ω), E n x y → y n < c →
    ∀ i < n, q ≤ y i → y i ≤ t → FixThrough q n x y
  out : ∃ A, Exterior q t c A

theorem Region.aligned (H : Region q t c) : Aligned q t c :=
  fun _ _ _ e b _ j h u => H.fixed _ _ _ e b _ j h.le u

theorem StartReach.region (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q c) (nz : o < q) (l : t < c) :
    Region q t c := by
  classical
  have g := T.next.lt.trans_le T.end_le
  refine ⟨g,l,⟨T.high,?_⟩,?_,?_,?_⟩
  · intro r h
    exact le_of_not_gt fun k => g.le.not_gt (Level.above T.lvl h le_rfl k)
  · intro n x y e _ i j _ h
    exact le_of_not_gt fun k => h.not_gt (Level.above T.lvl e j.le k)
  · intro n x y e b i j h u
    rcases h.eq_or_lt with m|m
    · intro F low
      let B := insert q F
      have Z : q ∈ B := Finset.mem_insert_self _ _
      have r : F ⊆ B := Finset.subset_insert _ _
      have v := m.trans_lt (e.shape.right _ _ j le_rfl)
      have W : ∀ z ∈ B, z < y n := by
        intro z k
        rcases Finset.mem_insert.mp k with rfl|k
        exacts [v,low _ k]
      obtain ⟨f,H⟩ := e.respond B W
      have fq := (congrArg f m).trans ((H.pin _ j.le (m ▸ Z)).trans
        ((T.q_iff hreg e j).mpr m.symm))
      have M : PosCopy (x n) (x 0) B f := ⟨H.mono,H.fix,H.bound,H.keep⟩
      have A := quiet_copy hreg L Q nz M (fun _ k => (W _ k).trans b)
        (fq.ge.trans (H.bound _ Z).le) ((e.shape.le _ le_rfl).trans b.le) (by
          intro z k h
          rcases h.eq_or_lt with p|p
          · subst z; exact fq.ge
          exact fq.ge.trans (H.mono _ Z _ k p).le)
      have D := A.restrict r
      refine ⟨_,⟨D.mono,?_,?_,D.bound,D.keep⟩,?_⟩
      · intro z k d
        by_cases l : z < q
        · exact if_pos l
        exact (show resetAt q f z = f z from if_neg l).trans (H.fix _ (r k) d)
      · intro s k a
        by_cases d : y s < q
        · have s' := k.lt_of_ne fun h =>
            v.not_ge ((congrArg y h.symm).le.trans d.le)
          exact (show resetAt q f (y s) = y s from if_pos d).trans
            (Q _ _ _ e v.le b _ s' ((e.shape.le _ k).trans_lt d)).symm
        exact (show resetAt q f (y s) = f (y s) from if_neg d).trans
          (H.pin _ k (r a))
      intro z m h
      rcases h.eq_or_lt with d|d
      · subst z
        exact (show resetAt q f q = f q from if_neg (lt_irrefl _)).trans fq
      exact if_pos d
    exact T.aligned hreg L Q nz _ _ _ e b i j m u
  refine ⟨∅,by simp,?_⟩
  intro n x y e _ _ h j
  exact (h.not_gt (Level.above T.lvl e le_rfl j)).elim

theorem Region.over (H : Region q t c) (e : E n x y) (b : y n < c)
    (j : i < n) (g : q < y i) (u : y i ≤ t) : q < x i := by
  classical
  obtain ⟨f,K,M⟩ := H.fixed _ _ _ e b _ j g.le u {q,y i} (by
    intro z k
    have s := e.shape.right _ _ j le_rfl
    simp only [Finset.mem_insert,Finset.mem_singleton] at k
    rcases k with rfl|k
    exacts [g.trans s,k.trans_lt s])
  exact (M q (by simp) le_rfl).ge.trans_lt
    ((K.mono _ (by simp) _ (by simp) g).trans_eq (K.pin _ j.le (by simp)))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.region
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Region.over
