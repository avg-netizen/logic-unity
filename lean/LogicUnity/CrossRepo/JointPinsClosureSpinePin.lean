import LogicUnity.CrossRepo.JointPinsClosureSpineRise

/-!
# Cofinal guards classify the first moving coordinate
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

variable {u w v : Ω}
open JointPinsFiniteGapRigidity
variable {j k l : Ω}
variable {s' z' y' : Ω}
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsClosureClusterSite (EarlierEnds)

variable (U : QuietObstruction q d t δ) (D : GuardTail d j t δ)
include U D hreg

theorem GuardTail.interior (e : E n x y) (V : y n < δ) (s : i < n)
    (h : j < w) (b : w ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d)
    (Y : Marked (Response n x y E E) (y n) j w)
    (T : Motion d k j w) (K : k < y n) :
    Marked (Response n x y E E) (y n) j j := by
  classical
  obtain ⟨A,L,X⟩ := M
  obtain ⟨B,Q,Z⟩ := Y
  let F := {d,j,w,k,y i} ∪ (A ∪ B)
  have c := e.shape.right _ _ s le_rfl
  refine ⟨F,?_,?_⟩
  · intro z m
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [D.low.trans (h.trans (b.trans_lt c)),h.trans (b.trans_lt c),
      b.trans_lt c,K,c,L _ m,Q _ m]
  intro G f P I
  have A' : d ∈ G := I (by simp [F])
  have B' : j ∈ G := I (by simp [F])
  have W : w ∈ G := I (by simp [F])
  have K' : k ∈ G := I (by simp [F])
  have Y' : y i ∈ G := I (by simp [F])
  have fD := X _ _ P (fun _ m => I (by simp [F,m]))
  have fW := Z _ _ P (fun _ m => I (by simp [F,m]))
  have J : PosCopy (x n) (x 0) G f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  have N := T.map J A' B' W K'
  have fK := (P.bound _ K').trans ((e.shape.le _ le_rfl).trans_lt V)
  have fY := (P.pin _ s.le Y').le.trans (e.shape.le _ s.le)
  have t := b.eq_or_lt.elim (fun z => (congrArg f z).le.trans fY)
    (fun z => (P.mono _ W _ Y' z).le.trans fY)
  have H := QuietObstruction.anchored hreg U fD N fK (t.trans v)
  exact D.floor N.2 fK (i:=1) (by decide) fW (t.trans v) (R.lower fW t) H

theorem GuardTail.dichotomy (T' : SpineStop d j) (e : E n x y) (V : y n < δ) (s : i < n)
    (g : j ≤ y i) (v : y i ≤ t) (R : Reach j (y i))
    (M : Marked (Response n x y E E) (y n) d d) :
    Marked (Response n x y E E) (y n) j j ∨ y i ⋖ y n ∧ Motion d (y n) j (y i) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have X := D.floor e V s g v R M
  have nz := (botElem_le hreg _).trans_lt D.low
  have A := row_system hreg e s nz (R.lower X (e.shape.le _ s.le))
  obtain ⟨w,⟨l,Y⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {w | j ≤ w ∧ Marked (Response n x y E E) (y n) j w} ⟨y i,g,A.mark⟩
  have b : w ≤ y i := le_of_not_gt (K _ ⟨g,A.mark⟩)
  rcases l.eq_or_lt with rfl|h
  · exact Or.inl Y
  obtain ⟨k,p⟩ := exists_covBy_of_noMaxOrder w
  have N := D.rise hreg U T' e V s h b v R M Y (fun _ a q m => K _ ⟨a,m⟩ q) p
  have c := e.shape.right _ _ s le_rfl
  rcases (le_of_not_gt (p.2 (b.trans_lt c))).eq_or_lt with r|r
  · subst k
    have E := b.eq_or_lt.resolve_right fun z => p.2 z c
    exact Or.inr (E ▸ (show w ⋖ y n ∧ Motion d (y n) j w from ⟨p,N⟩))
  exact Or.inl (D.interior hreg U e V s h b v R M Y N r)

theorem GuardTail.pin_copy (M : AnyMotion (o) d j)
    (H : Motion d k j w) (K : w ⋖ k) (V : w ≤ t) (R : Reach j w)
    (L : ∀ z ∈ F, z < k) :
    ∃ f, PosCopy k j F f ∧ f w = j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  let A := insert d (F.filter (· < j))
  have m := Finset.insert_nonempty d (F.filter (· < j))
  have l : A.max' m < j := (Finset.mem_insert.mp (A.max'_mem m)).elim
    (fun e => e.trans_lt D.low) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨p,g,b,T,Y'⟩ := D.tail _ l
  have h := (A.le_max' _ (Finset.mem_insert_self _ _)).trans_lt g
  have Y := Y'.lower V
  have X := reach_trans T R
  obtain ⟨u,Z⟩ := exists_covBy_of_noMaxOrder p
  have s := le_of_not_gt (Z.2 b)
  have P := pull_reach hreg M.choose_spec T h Z
  have D' := Y.restrict h.le X (V.trans_lt U.base.bound) le_rfl (.inr Z)
    (QuietObstruction.safe_succ hreg U ⟨_,P⟩ Z (s.trans D.bound))
  have W := U.room V K
  have B := QuietObstruction.anchored hreg U le_rfl H W V
  obtain ⟨E,a,I⟩ := (Y H.2 W (i:=1) (by decide) (reach_le X) le_rfl X B).1
  let G := {o,d,p,u,w} ∪ F
  have c (z) (q : z ∈ G) : z ≤ w := by
    simp only [G,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at q
    rcases q with (rfl|rfl|rfl|rfl|rfl)|q
    exacts [botElem_le hreg _,(D.low.trans H.1).le,reach_le X,s.trans H.1.le,le_rfl,
      K.le_of_lt (L _ q)]
  obtain ⟨f,Q⟩ := H.2.respond (G ∪ E) (fun z q =>
    (Finset.mem_union.mp q).elim (fun r => (c _ r).trans_lt K.lt) (a _))
  have W' : w ∈ G := by simp [G]
  have C' : G ⊆ G ∪ E := Finset.subset_union_left
  have fW : f w = j := Q.pin 1 (by decide) (C' W')
  have fD : f d = d := Q.pin 0 (by decide) (C' (show d ∈ G by simp [G]))
  have U' : PosCopy k d (G ∪ E) f := ⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
  have fP := I _ _ Q Finset.subset_union_right
  have fV (z) (a : z ∈ G) : f z ≤ w :=
    K.le_of_lt (Q.bound _ (C' a))
  have N := D'.reset hreg U V (U'.restrict C') (by simp [G]) (by simp [G])
    (by simp [G]) (by simp [G]) fP (by rw [fD]; exact (RowGuard.base U).lower V) c fV
  have N' := N.restrict (show F ⊆ G from fun _ m => by simp [G,m])
  refine ⟨_,⟨N'.mono,?_,N'.bound,N'.keep⟩,
    (show restoreThrough u f w = f w from if_neg (s.trans_lt H.1).not_ge).trans fW⟩
  intro z a r
  exact if_pos ((A.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨a,r⟩))).trans (g.le.trans Z.le))

theorem GuardTail.pin (M : AnyMotion (o) d j)
    (H : Motion d k j w) (K : w ⋖ k) (V : w ≤ t) (R : Reach j w) : DirectPin j w k := by
  refine unfold_E.mpr ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact H.1.trans K.lt
  · intro i r p q
    obtain rfl : i = 0 := by omega
    obtain rfl : r = 1 := by omega
    exact K.lt
  · intro i q
    interval_cases i
    exacts [H.1.le,le_rfl]
  intro F L
  obtain ⟨f,P,Z⟩ := D.pin_copy hreg U M H K V R L
  refine ⟨f,P.mono,P.fix,?_,P.bound,P.keep⟩
  intro i p a
  interval_cases i
  exacts [Z,(lt_irrefl k (L _ a)).elim]

#print axioms GuardTail.interior
#print axioms GuardTail.dichotomy
#print axioms GuardTail.pin

end LogicUnity.CrossRepo.JointPinsClosure
