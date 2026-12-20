import LogicUnity.CrossRepo.JointPinsClosurePostGuard

/-!
# A moving input cannot be moved again as a marked output

The old start is forced to stay fixed. The same holds for the new
start, by transporting the motion. If the output changed, these
two controls would violate separation from the later moving input.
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


open JointPinsClosureStuckLimit (QuietObstruction)
variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}


variable {P : Ω → Ω → Prop}

theorem ProperBand.separated_promote (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : SeparatedInputs hreg d a c)
    (M : Motion (o) p d a) (N : Motion (o) r d b) (h : a < b)
    (e : E n x y) (v : y n < δ) (u : r < y n) (j : i < n)
    (g : a ≤ x i) (l : b ≤ y i ∨ y n ≤ c) (k : y i ≤ c)
    (T : FixThrough d n x y) : FixThrough a n x y := by
  classical
  have z := M.1.trans_le (g.trans (e.shape.le _ j.le))
  have G := z.trans (e.shape.right _ _ j le_rfl)
  intro F low
  let R := insert d (F.filter (· < a))
  have m : R.Nonempty := Finset.insert_nonempty _ _
  have t' : R.max' m < a := (Finset.mem_insert.mp (R.max'_mem m)).elim
    (fun e => e.trans_lt M.1) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨b',g',w,C'⟩ := B.first.below _ t'
  have T' := JointPinsClosureStuckLimit.ProperCut.promote_quiet hreg C' U.toQuietBoundary
    (JointPinsClosureStuckLimit.ProperCut.restore_quiet hreg C' U
      ((e.shape.le _ le_rfl).trans v.le)) e v (w.trans (g.trans_lt (e.shape.left _ _ j le_rfl))) T
  let W := insert (o) (insert d (insert a (insert b (insert r (insert (y i) F)))))
  have O : o ∈ W := by simp [W]
  have D : d ∈ W := by simp [W]
  have X : a ∈ W := by simp [W]
  have B' : b ∈ W := by simp [W]
  have Z : r ∈ W := by simp [W]
  have Y : y i ∈ W := by simp [W]
  have I : F ⊆ W := fun _ m => by simp [W,m]
  obtain ⟨f,H,J⟩ := T' W (by
    intro z m
    simp only [W,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|m
    exacts [M.lo.trans G,G,h.trans (N.hi.trans u),
      N.hi.trans u,u,e.shape.right _ _ j le_rfl,low _ m])
  have V : PosCopy (x n) d W f :=
    ⟨H.mono,fun _ i t => J _ i (t.le.trans C'.low.le),H.bound,H.keep⟩
  have fd := J _ D C'.low.le
  have bc := l.elim (fun l => l.trans k) (fun l => (N.hi.trans u).le.trans l)
  have fb : f b ≤ c := by
    rcases l with l|l
    · have t : f b ≤ f (y i) := l.eq_or_lt.elim (fun w => (congrArg f w).le)
        (fun w => (H.mono _ B' _ Y w).le)
      exact (t.trans_eq (H.pin _ j.le Y)).trans ((e.shape.le _ j.le).trans k)
    exact (H.bound _ B').le.trans ((e.shape.le _ le_rfl).trans l)
  have fa := (B.separated_guard hreg U K M N bc h V O D X B' Z fb).1 fd
  have fa' : a ≤ f a := by
    have L : Reach (f a) (f (y i)) := H.keep _ _ _ (Reach.lower B.top.1
      (g.trans (e.shape.le _ j.le)) k) (fun _ _ => ⟨X,Y⟩)
    rw [H.pin _ j.le Y] at L
    exact le_of_not_gt fun y' =>
      (JointPinsClosureStuckLimit.ProperEnd.liftable_quiet hreg B.first U).zero
        _ (fd.symm.trans_lt (H.mono _ D _ X M.1)) y' (L.lower y'.le g)
  have V' := V.restrict I
  refine ⟨f,⟨V'.mono,fun _ i => H.fix _ (I i),fun _ k i => H.pin _ k (I i),
    V'.bound,V'.keep⟩,?_⟩
  intro z i h
  rcases h.eq_or_lt with rfl|h
  · exact le_antisymm fa fa'
  exact J _ (I i) ((R.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨i,h⟩))).trans g'.le)

theorem ProperBand.post_promote_aux (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (N : Motion (o) r d b) (h : a < b)
    (e : E n x y) (v : y n < δ) (u : r < y n) (j : i < n)
    (g : a ≤ x i) (l : b ≤ y i ∨ y n ≤ c) (k : y i ≤ c)
    (T : FixThrough d n x y) : FixThrough a n x y :=
  B.separated_promote hreg U (B.separated hreg U K M) M N h e v u j g l k T

theorem ProperBand.post_promote (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (N : Motion (o) r d b) (h : a < b)
    (e : E n x y) (v : y n < δ) (u : r < y n) (j : i < n)
    (g : a ≤ x i) (l : b ≤ y i) (k : y i ≤ c)
    (T : FixThrough d n x y) : FixThrough a n x y := by
  exact B.post_promote_aux hreg U K M N h e v u j g (.inl l) k T

theorem ProperBand.moving_hold (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (e : E n x y) (v : y n < δ) (j : i < n)
    (g : a < x i) (k : x i ≤ c) (N : AnyMotion (o) d (x i))
    (W : Marked (Response n x y E E) (y n) d d) : x i = y i := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨r,w⟩ := exists_covBy_of_noMaxOrder (x i)
  refine (e.shape.le _ j.le).eq_or_lt.resolve_right ?_
  intro h
  have z := e.shape.right _ _ j le_rfl
  have u := (le_of_not_gt (w.2 h)).trans_lt z
  obtain ⟨_,H⟩ := N
  have T := B.post_fixed hreg U K M (H.trim w) g e v u j le_rfl k W
    (fun _ x y => (x.asymm y).elim)
  have Y := T.pin_level e j B.level k
  have A := B.post_promote hreg U K M (H.trim w) g e v u j g.le h.le Y T
  have D := descend hreg e (JointPinsCoreHardWalls.reach_refl _) j z h
  exact B.separate hreg U K M (moves_chain hreg ⟨_,H⟩ ⟨_,D⟩) Y
    ⟨_,H⟩ h (A.proper_age e j g)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.post_promote
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.moving_hold

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.separated_promote
