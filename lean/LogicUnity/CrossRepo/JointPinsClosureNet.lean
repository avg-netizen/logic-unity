import LogicUnity.CrossRepo.JointPinsClosureRelativeLaw

/-!
# Passing to a limit of blocked relative levels

At cofinally many lower levels, the whole interval can be
restored in any positive copy. Consequently every age relation
over the base, starting at the limit, is already a full reach.
No point strictly between the base and the limit can reach it.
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


variable {r : Ω} {F : Finset Ω}

def LevelNet (q d c : Ω) :=
  ∀ z < d, ∃ a, z ≤ a ∧ q < a ∧ a < d ∧ PrefixLevel q a ∧ FixedBetween q a c

include hreg in
theorem LevelNet.clear (N : LevelNet q d c) (g : q < b) (u : b < d) :
    ¬Reach b d := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro R
  obtain ⟨a,j,k,l,K,_⟩ := N _ u
  obtain ⟨v,w⟩ := exists_covBy_of_noMaxOrder a
  have m : v ≤ d := le_of_not_gt (w.2 l)
  exact (prefix_level_iff k w).mp K
    (JointPinsLaneThresholds.E1_of_reach g j w.le
      (R.lower (j.trans w.le) m))

theorem StartReach.net_transfer (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q c) (nz : o < q)
    (N : LevelNet q d c) (v : d ≤ t) (B : b ≤ c) (R : Age q d b) :
    Reach d b := by
  classical
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => R.le⟩,?_⟩
  intro F low
  let A := insert q (F.filter (· < d))
  have m : A.Nonempty := Finset.insert_nonempty _ _
  have j : A.max' m < d := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt R.lo) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨a,z,g,k,K,D⟩ := N _ j
  have h : a ≤ t := k.le.trans v
  obtain ⟨W,r,Y⟩ := K
  have K : PrefixLevel q a := ⟨W,r,Y⟩
  let G := insert q (insert a (W ∪ F))
  have U : F ⊆ G := fun _ i => by simp [G,i]
  have Z : q ∈ G := by simp [G]
  have P : a ∈ G := by simp [G]
  have l := k.trans_le R.le
  obtain ⟨f,H⟩ := E.respond R G (by
    intro x u
    simp only [G,Finset.mem_insert,Finset.mem_union] at u
    rcases u with rfl|rfl|u|u
    exacts [g.trans l,l,(r _ u).trans_lt l,low _ u])
  have M : PosCopy d q G f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have fq : f q = q := H.pin 0 (by decide) Z
  have fa := Y _ (fun _ j => by simp [G,j]) _ _ _ M (by
    intro x i u
    rcases u.eq_or_lt with e|e
    · subst x; exact fq
    exact M.fix _ i e)
  have I := restore_order M.mono P fa
  have J := T.align_above hreg L Q nz K g h D
  have J' : AlignAbove q a t d := fun _ _ _ e m b =>
    J _ _ _ e m (b.trans_le (R.le.trans B))
  refine ⟨restoreThrough a f,fun _ i _ j => I _ (U i) _ (U j),?_,
    fun _ _ i => (lt_irrefl b (low _ i)).elim,?_,?_⟩
  · intro x i h
    exact if_pos ((A.le_max' _ (Finset.mem_insert_of_mem
      (Finset.mem_filter.mpr ⟨i,h⟩))).trans z)
  · intro x i
    by_cases s : x ≤ a
    · exact (show restoreThrough a f x = x from if_pos s).trans_lt (s.trans_lt k)
    exact (show restoreThrough a f x = f x from if_neg s).trans_lt (M.bound _ (U i))
  intro n x y e mem
  have m : On G n x y := fun _ h => ⟨U (mem _ h).1,U (mem _ h).2⟩
  exact T.keep_level hreg L Q nz K g h D e
    ((low _ (mem _ le_rfl).2).trans_le B) m M Z P fq fa J'

theorem StartReach.guard_net (T : StartReach (o) q p t)
    (L : LimitOfTops q) (Q : Quiet q c) (nz : o < q)
    (g : q < d) (v : d ≤ t) (S' : ¬Step d)
    (G : ∀ a < d, Guarded q a) : LevelNet q d c := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  intro z u
  obtain ⟨a,w⟩ := exists_covBy_of_noMaxOrder (max z q)
  have k := max_lt u g
  have j : a < d := (le_of_not_gt (w.2 k)).lt_of_ne fun e => S' ⟨_,e ▸ w⟩
  have l := (max_lt_iff.mp w.lt).2
  have Z := G _ j
  have H : Step a := ⟨_,w⟩
  refine ⟨a,(max_lt_iff.mp w.lt).1.le,l,j,(Z.test H l le_rfl).to_level l.le,
    T.tested_between hreg (T.aligned hreg L Q nz) (j.le.trans v) ?_⟩
  exact fun _ h u => Z.test H h u

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LevelNet.clear
#print axioms LogicUnity.CrossRepo.JointPinsClosure.StartReach.net_transfer
