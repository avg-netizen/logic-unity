import LogicUnity.CrossRepo.JointPinsClosureSeparation

/-!
# A choice of cut which also fixes the lower endpoint

Cofinally below the supremum of strong cuts we can choose
one which does not move down to the boundary and has no
intermediate reach predecessor. A row having a proper pin
in this interval and ending above it can then respond with
the boundary itself fixed.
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

structure SplitCut (z d b t : Ω) : Prop where
  low : d < b
  high : b < t
  strong : StrongCut d b
  still : ¬AnyMotion z d b
  clear : ∀ r, d < r → r < b → ¬Reach r b

theorem SplitCut.after (U : RestartObstruction q d t S)
    (A : StrongCut d r) (l : r ≤ t) (M : AnyMotion (o) d r) (w : r ⋖ b) :
    SplitCut (o) d b t := by
  have h := le_of_not_gt (w.2 (U.high hreg A l))
  exact ⟨A.1.trans_lt w.lt,U.high hreg (A.next w) h,A.next w,
    fun h => (U.alternate hreg A l w).mp h M,
    fun _ g v R => w.lt.not_ge (A.level.blocks (R.param g) (w.le_of_lt v))⟩

theorem CutEnd.split (L : CutEnd d a t) (U : RestartObstruction q d t S)
    (k : r < a) : ∃ b, r < b ∧ b < a ∧ SplitCut (o) d b t := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨z,g,l,A⟩ := L.below _ k
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder z
  have j := (l.trans L.bound).le
  by_cases N : AnyMotion (o) d z
  · have K := SplitCut.after hreg U A j N w
    exact ⟨_,g.trans w.lt,L.upper _ K.strong K.high.le,K⟩
  obtain ⟨b,s⟩ := exists_covBy_of_noMaxOrder p
  have K := SplitCut.after hreg U (A.next w) (le_of_not_gt (w.2 (l.trans L.bound)))
    ((U.alternate hreg A j w).mpr N) s
  exact ⟨_,g.trans (w.lt.trans s.lt),L.upper _ K.strong K.high.le,K⟩

theorem SplitCut.mark (B : SplitCut (o) d b t) (U : TowerBoundary q d t S)
    (e : E n x y) (k : b < y n) (u : y n ≤ t)
    (j : i < n) (g : d ≤ y i) (h : y i ≤ b) :
    Marked (Response n x y E E) (y n) d d := by
  have c := h.trans B.high.le
  have v := U.limit.floor e (u.trans_lt U.base.bound) j g c
  have D := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
    ((U.limit.reach hreg U.lt.le).2.lower v ((e.shape.le _ j.le).trans c))
  refine (D.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_right ?_
  rintro ⟨w,V⟩
  exact B.still ⟨_,(h.eq_or_lt.resolve_right (fun l => w.2 l k)) ▸ V⟩

theorem SplitCut.through (B : SplitCut (o) d b t) (U : TowerBoundary q d t S)
    (e : E n x y) (k : b < y n) (u : y n ≤ t)
    (j : i < n) (g : d ≤ y i) (h : y i ≤ b) : FixThrough d n x y := by
  classical
  intro F low
  have R := (U.limit.reach hreg U.lt.le).2
  obtain ⟨A,L,N⟩ := B.mark hreg U e k u j g h
  obtain ⟨J,K,M⟩ := B.strong.2 _ B.low.le le_rfl
  let V := insert q (F.filter (· < d))
  have m : V.Nonempty := Finset.insert_nonempty _ _
  have l : V.max' m < d := (Finset.mem_insert.mp (V.max'_mem m)).elim
    (fun e => e.trans_lt U.limit.1) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨r,w,z,_,T⟩ := U.limit.2 _ l
  let G := insert d (insert b (insert (y i) (F ∪ (A ∪ J))))
  have D : d ∈ G := by simp [G]
  have P : b ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ j => by simp [G,j]
  obtain ⟨f,H,I⟩ := T.fixed _ _ _ e (u.trans_lt T.bound) _ j (z.le.trans g)
    (h.trans B.high.le) G (by
      intro x s
      simp only [G,Finset.mem_insert,Finset.mem_union] at s
      rcases s with rfl|rfl|rfl|s|s|s
      exacts [B.low.trans k,k,h.trans_lt k,low _ s,L _ s,(K _ s).trans_lt k])
  have H' : PosCopy (x n) (x 0) G f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have fd := N _ _ H (fun _ j => by simp [G,j])
  have fb := M _ (fun _ j => by simp [G,j]) _ _ _ H' fd
  have X := H.pin _ j.le Y
  have d' : f d < b := by
    rcases g.eq_or_lt with g|g
    · exact ((congrArg f g).trans X).le.trans_lt
        (((e.shape.le _ j.le).trans_eq g.symm).trans_lt B.low)
    exact ((H.mono _ D _ Y g).trans_eq X).trans_le ((e.shape.le _ j.le).trans h)
  have W : Reach (f d) (f b) := H.keep _ _ _ (R.lower B.low.le B.high.le)
    (fun _ _ => ⟨D,P⟩)
  have s := fd.eq_or_lt.resolve_right (fun l => B.clear _ l d' (W.lower d'.le fb))
  have Q := H'.restrict Z
  refine ⟨f,⟨Q.mono,Q.fix,fun _ m h => H.pin _ m (Z h),Q.bound,Q.keep⟩,?_⟩
  intro v i a
  rcases a.eq_or_lt with rfl|a
  · exact s.symm
  exact I _ (Z i) ((V.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨i,a⟩))).trans w.le)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.CutEnd.split
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SplitCut.through
