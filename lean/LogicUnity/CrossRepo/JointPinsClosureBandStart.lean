import LogicUnity.CrossRepo.JointPinsClosureProperBand

/-!
# Forcing fixed responses at the new start

No motion to the new start occurs inside its reach interval.
Consequently the first marked point at that height is the
start itself. If the old parameter is fixed, preserving its
motion from the start prevents the start from rising as well.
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



variable {i : ℕ} {F : Finset Ω} {f : Ω → Ω} {r : Ω}

variable {δ : Ω}

theorem ProperBand.mark_start (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (j : i < n) (g : a ≤ x i) (l : y i ≤ c) :
    Marked (Response n x y E E) (y n) a a := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have D := row_system hreg e j ((botElem_le hreg _).trans_lt B.first.lt)
    (Reach.lower B.top.1 g ((e.shape.le _ j.le).trans l))
  obtain ⟨w,⟨u,M⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | a ≤ w ∧ Marked (Response n x y E E) (y n) a w} ⟨_,D.band,D.mark⟩
  have h := le_of_not_gt (K _ ⟨D.band,D.mark⟩)
  rcases u.eq_or_lt with rfl|u
  · exact M
  obtain ⟨r,s⟩ := exists_covBy_of_noMaxOrder w
  exact (B.still hreg U (h.trans l) ⟨_,D.rise u h M (fun _ g j z => K _ ⟨g,z⟩ j) s⟩).elim

theorem ProperBand.fixed_start (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (H : PosCopy r d F f)
    (O : o ∈ F) (D : d ∈ F) (A : a ∈ F) (P : p ∈ F)
    (fd : f d = d) (g : a ≤ f a) (l : f a ≤ c) : f a = a := by
  have M := (B.first.motion hreg U B.step).map H O D A P
  rw [H.fix _ O ((botElem_le hreg _).trans_lt U.limit.1),fd] at M
  exact (g.eq_or_lt.resolve_right fun z => B.no_move hreg U z l ⟨_,M⟩).symm

theorem ProperBand.promote (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (v : y n < δ) (k : p < y n) (j : i < n) (g : a ≤ x i) (l : y i ≤ c)
    (T : FixThrough d n x y) : FixThrough a n x y := by
  classical
  intro F low
  let G := insert d (F.filter (· < a))
  have m : G.Nonempty := Finset.insert_nonempty _ _
  have h : G.max' m < a := (Finset.mem_insert.mp (G.max'_mem m)).elim
    (fun e => e.trans_lt B.first.lt) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨b,r,w,C'⟩ := B.first.below _ h
  have x' := w.trans (g.trans_lt (e.shape.left _ _ j le_rfl))
  have M := C'.promote hreg U.toTowerBoundary
    (C'.restore hreg U ((e.shape.le _ le_rfl).trans v.le)) e v x' T
  obtain ⟨A,L,J⟩ := B.mark_start hreg U e j g l
  let W := insert (o) (insert d (insert a (insert p (insert (y i) (F ∪ A)))))
  have O : o ∈ W := by simp [W]
  have D : d ∈ W := by simp [W]
  have Y : a ∈ W := by simp [W]
  have P : p ∈ W := by simp [W]
  have X : y i ∈ W := by simp [W]
  have Z : F ⊆ W := fun _ j => by simp [W,j]
  have a' := B.step.lt.trans k
  have d' := B.first.lt.trans a'
  obtain ⟨f,H,N⟩ := M W (by
    intro z m
    simp only [W,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|m|m
    exacts [(botElem_le hreg _).trans_lt d',d',a',k,e.shape.right _ _ j le_rfl,
      low _ m,L _ m])
  have R : PosCopy (x n) d W f :=
    ⟨H.mono,fun _ i g => N _ i (g.le.trans C'.low.le),H.bound,H.keep⟩
  have s := J _ _ H (fun _ i => by simp [W,i])
  have h' : f a ≤ c := by
    have z := g.trans (e.shape.le _ j.le)
    have u : f a ≤ f (y i) := z.eq_or_lt.elim (fun e => (congrArg f e).le)
      (fun g => (H.mono _ Y _ X g).le)
    exact (u.trans_eq (H.pin _ j.le X)).trans ((e.shape.le _ j.le).trans l)
  have V := B.fixed_start hreg U R O D Y P (N _ D C'.low.le) s h'
  have Q := R.restrict Z
  refine ⟨f,⟨Q.mono,fun _ i => H.fix _ (Z i),fun _ k i => H.pin _ k (Z i),Q.bound,Q.keep⟩,?_⟩
  intro z i u
  rcases u.eq_or_lt with rfl|u
  · exact V
  exact N _ (Z i) ((G.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨i,u⟩))).trans r.le)

theorem ProperBand.through_step (B : ProperBand (o) d a p c t δ)
    (U : RestartObstruction q d t δ) (e : E n x y)
    (v : y n < δ) (k : p < y n)
    (j : i < n) (g : a ≤ x i) (l : x i ≤ p) (h : y i ≤ c) :
    x i = y i ∧ FixThrough d n x y := by
  classical
  have M := B.mark_start hreg U e j g h
  have X := marked_finite e M j.le (((FiniteLayer.base a).next B.step).lower g l)
  refine ⟨X,?_⟩
  have L := B.first.lt.le.trans (g.trans X.le)
  have N := B.mark hreg U e k v j L h
  intro F low
  let G := insert d (insert a (insert (y i) F))
  have D : d ∈ G := by simp [G]
  have A : a ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ j => by simp [G,j]
  have a' := B.step.lt.trans k
  obtain ⟨f,H,R,fd⟩ := U.local_respond e v j L (h.trans B.high) N G (by
    intro z m
    simp only [G,Finset.mem_insert] at m
    rcases m with rfl|rfl|rfl|m
    exacts [B.first.lt.trans a',a',e.shape.right _ _ j le_rfl,low _ m])
  have K : Reach (f d) (f (y i)) := H.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower L (h.trans B.high)) (fun _ _ => ⟨D,Y⟩)
  rw [H.pin _ j.le Y] at K
  have u : f d < a := by
    rcases (g.trans X.le).eq_or_lt with r|r
    · exact ((H.mono _ D _ Y (B.first.lt.trans_eq r)).trans_eq (H.pin _ j.le Y)).trans_eq
        (X.trans r.symm)
    have m := (H.mono _ A _ Y r).trans_eq (H.pin _ j.le Y)
    exact (H.mono _ D _ A B.first.lt).trans_le (B.step.le_of_lt (m.trans_le l))
  have s := fd.eq_or_lt.resolve_right fun r =>
    (B.first.liftable hreg U).zero _ r u (K.lower u.le g)
  have Q := R.restrict Z
  refine ⟨f,⟨Q.mono,fun _ i => H.fix _ (Z i),fun _ k i => H.pin _ k (Z i),Q.bound,Q.keep⟩,?_⟩
  intro z i u
  rcases u.eq_or_lt with rfl|u
  exacts [s.symm,Q.fix _ i u]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.promote
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.through_step
