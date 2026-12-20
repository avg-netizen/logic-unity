import LogicUnity.CrossRepo.JointPinsClosureAligned

/-!
# Finite initial segments of a reach

If all proper pins in a finite segment stay put, a terminal pair
starting immediately beyond that segment can only move above pins
strictly below the segment. A test containing the entire final
finite interval otherwise gives an impossible injection.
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

def Immobile (q a c : Ω) :=
  ∀ n (x y : ℕ → Ω), E n x y → y n < c →
    ∀ i < n, q ≤ x i → x i ≤ a → x i = y i

include hreg in
theorem StartReach.immobile (T : StartReach (o) q p t) (c : Ω) : Immobile q q c := by
  intro n x y e _ i j b u
  have h := le_antisymm u b
  exact h.trans ((T.q_iff hreg e j).mp h).symm

theorem Immobile.next (D : Immobile q a c) (A : Aligned a t c) (L : Level t)
    (w : a ⋖ r) (v : r ≤ t) : Immobile q r c := by
  intro n x y e h i j z u
  rcases u.eq_or_lt with g|g
  · exact g.trans ((A.rigid L w v e h j).mp g).symm
  exact D _ _ _ e h _ j z (w.le_of_lt g)

include hreg in
theorem StartReach.short (T : StartReach (o) q p t) (D : Immobile q a c)
    (w : a ⋖ r) (v : r ≤ t) (B : (Set.Icc q a).Finite)
    (e : E n x y) (b : y n < c) (X : x n = r) (Y : r < y n) :
    ∀ i < n, y i < q := by
  classical
  intro i j
  by_contra! s
  have u : y n ≤ t :=
    le_of_not_gt fun d => (X.le.trans v).not_gt (Level.above T.lvl e le_rfl d)
  have z : q ≤ x i := by
    rcases s.eq_or_lt with f|f
    · exact ((T.q_iff hreg e j).mpr f.symm).ge
    exact (T.above hreg e j f ((e.shape.right _ _ j le_rfl).le.trans u)).le
  have g := w.le_of_lt ((e.shape.left _ _ j le_rfl).trans_eq X)
  have eq := D _ _ _ e b _ j z g
  have I : (Set.Icc (y i) a).Finite :=
    B.subset (fun _ m => ⟨s.trans m.1,m.2⟩)
  let H := I.toFinset
  have mem (b) : b ∈ H ↔ y i ≤ b ∧ b ≤ a := I.mem_toFinset
  have yi : y i ∈ insert r H :=
    Finset.mem_insert_of_mem ((mem _).mpr ⟨le_rfl,eq.ge.trans g⟩)
  obtain ⟨f,G⟩ := e.respond (insert r H) (by
    intro x m
    rcases Finset.mem_insert.mp m with rfl|m
    · exact Y
    exact ((mem _).mp m).2.trans_lt (w.lt.trans Y))
  refine no_injection_insert (fun h => w.lt.not_ge ((mem _).mp h).2)
    G.mono (Finset.Subset.refl _) ?_
  intro x m
  refine (mem _).mpr ⟨?_,w.le_of_lt ((G.bound x m).trans_eq X)⟩
  have h : y i ≤ x := (Finset.mem_insert.mp m).elim
    (fun k => (eq.ge.trans (g.trans w.le)).trans_eq k.symm)
    (fun d => ((mem _).mp d).1)
  have k := (G.pin _ j.le yi).trans eq
  rcases h.eq_or_lt with h|h
  · exact k.ge.trans_eq (congrArg f h)
  exact k.ge.trans (G.mono _ yi _ m h).le

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.short
