import LogicUnity.CrossRepo.JointPinsClosureClusterPassage

/-!
# Sharpening the first repeated-cluster obstruction to critical cluster sites

`JointPinsClosureClusterPassage` (`repeated_cluster_in_gap`) proved that a strict
`E`-gap `S < C` forces a moving point `j < w` satisfying `RepeatedCluster (o) d j`
with `IsolatedBefore (o) d j`. Here we show that ordinary unpinned children do not
require `IsolatedCluster`: replacing `IsolatedBefore` by `IsolatedSiteBefore`
(requiring `IsolatedCluster` only at moving accumulations `ReachCofinal v v` and
directly pinned children `DirectPin p v u` with `AnyMotion (o) d p`) still propagates
`EndPin`, `EarlierRows`, `TestedChild`, and `PathStep`.

Consequently, a strict gap `S < C` forces a least `RepeatedCluster` point `j < w`
that is itself a `ClusterSite`, yielding an exact 3-way structural dichotomy at `j`:
1. an on-path second-order cluster (`ReachCofinal j j` with cofinally many moving
   accumulations reaching `j`),
2. an off-path accumulated moving accumulation that still satisfies `GuardLimit d j t δ`, or
3. a directly pinned child `DirectPin p j u` (`AnyMotion (o) d p`, `ReachParent p j`,
   `ReachCofinal p p`, `j ⋖ u`) that still enjoys `ChainBefore`, `ConditionalRow`,
   `LiftableRoof`, `EndPin`, and `IsGreatest {v | Reach j v} u`, failing only
   `IsolatedCluster (o) d j` (and hence the `pin_test` anchor).
-/

namespace LogicUnity.CrossRepo.JointPinsClosureClusterSite

open LogicUnity.CrossRepo.JointPinsClosure
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega
open JointPinsClosureStuckLimit (QuietObstruction)
open JointPinsFiniteGapRigidity
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg

variable {r δ : Ω} {i : ℕ} {F : Finset Ω} {f : Ω → Ω}
variable {u w v : Ω} {P : Ω → Ω → Prop}
variable {j k l : Ω}
variable {s' z' y' : Ω}

/-- A moving start is a critical cluster site if it either has cofinally many
reach predecessors itself, or is a directly pinned immediate reach child of an
earlier moving start. -/
def ClusterSite (z d j : Ω) : Prop :=
  AnyMotion z d j ∧
    (ReachCofinal j j ∨
      ∃ p u, AnyMotion z d p ∧ ReachParent p j ∧ j ⋖ u ∧ DirectPin p j u)

/-- Every critical cluster site strictly below `j` is isolated from earlier
moving accumulations. -/
def IsolatedSiteBefore (z d j : Ω) : Prop :=
  ∀ v < j, ClusterSite z d v → IsolatedCluster z d v

/-- Every moving start strictly below `j` satisfies `EndPin`. -/
def EarlierEnds (z d j : Ω) : Prop :=
  ∀ v < j, AnyMotion z d v → EndPin v

theorem EndPin.of_step (H : Step v) : EndPin v := by
  intro w k l T h _
  exact (no_step_of_reach T.reach h H).elim

theorem EndPin.of_direct_pin (E : EndPin p) (T : DirectPin p v u)
    (h : p < v) (K : v ⋖ u) : EndPin v := by
  intro w k l T' h' R
  have lu : l ≤ u := E.short T h K R
  have uw : u ≤ w := le_of_not_gt (K.2 h')
  have wk : w < k := T'.shape.right 0 1 (by decide) le_rfl
  exact lu.trans (uw.trans wk.le)

theorem EarlierEnds.stop_at (N : EarlierEnds (o) d j)
    (U : QuietObstruction q d t δ) (B : j ≤ t)
    (M : AnyMotion (o) d v) (X : v < j) (W : j ≤ c)
    (Z : j < c ∨ ¬Step j) (Q : AnyMotion (o) d u)
    (H : u ⋖ k) (V : k < j) : ChainStop d d v c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨a,A⟩ := exists_covBy_of_noMaxOrder k
  have L := le_of_not_gt (A.2 V)
  have R := L.eq_or_lt.elim (fun e => e.trans_lt
    (Z.resolve_right fun h => h ⟨_,e ▸ A⟩)) (fun h => h.trans_le W)
  have g := Q.choose_spec.1
  have T := QuietObstruction.direct hreg U (Q.choose_spec.trim H) (V.le.trans B)
  have h := g.trans (H.lt.trans A.lt)
  refine ⟨{d,u,k,a},?_,?_⟩
  · intro z r
    simp only [Finset.mem_insert,Finset.mem_singleton] at r
    rcases r with rfl|rfl|rfl|rfl
    exacts [h.trans R,H.lt.trans (A.lt.trans R),A.lt.trans R,R]
  intro F s f I P Y
  apply le_of_not_gt
  intro w
  have G : d ∈ F := I (by simp)
  have U' : u ∈ F := I (by simp)
  have K : k ∈ F := I (by simp)
  have E' : a ∈ F := I (by simp)
  have D := T.map P G U' K
  have Q' : Reach (f d) (f a) := P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower h.le (L.trans B)) (fun _ _ => ⟨G,E'⟩)
  have m := (ChainActive.before hreg (Or.inr M) Y w.le).resolve_left w.ne'
  have E := N _ ((reach_le Y).trans_lt X) m
  exact (P.mono _ K _ E' A.lt).not_ge (E D (P.mono _ G _ U' g) Q')

theorem EarlierEnds.stop_lower (N : EarlierEnds (o) d j)
    (U : QuietObstruction q d t δ) (B : j ≤ t)
    (M : AnyMotion (o) d v) (X : v < j) (H : ¬Step j) : ChainStop d d v j := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,W⟩ := exists_covBy_of_noMaxOrder v
  have V := (le_of_not_gt (W.2 X)).lt_of_ne fun e => H ⟨_,e ▸ W⟩
  exact N.stop_at hreg U B M X le_rfl (.inr H) M W V

theorem EarlierEnds.stop_active (N : EarlierEnds (o) d j)
    (U : QuietObstruction q d t δ) (B : j ≤ t) (G : d ≤ p) (A : ReachParent p j)
    (M : AnyMotion (o) d v) (g : p < v) (X : v < j) (W : j ≤ c)
    (Z : j < c ∨ ¬Step j) : ChainStop d p v c := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨k,H⟩ := exists_covBy_of_noMaxOrder v
  rcases (le_of_not_gt (H.2 X)).eq_or_lt with rfl|V
  case inr => exact (N.stop_at hreg U B M X W Z M H V).raise_target G
  by_cases E : ∃ u, p < u ∧ u < v ∧ AnyMotion (o) d u
  · obtain ⟨u,_,u',Y⟩ := E
    obtain ⟨s,S'⟩ := exists_covBy_of_noMaxOrder u
    exact (N.stop_at hreg U B M X W Z Y S'
      ((le_of_not_gt (S'.2 u')).trans_lt X)).raise_target G
  have L := Z.resolve_right fun n => n ⟨_,H⟩
  refine ⟨{d,k},?_,?_⟩
  · intro z m
    rcases Finset.mem_insert.mp m with rfl|r
    exacts [(G.trans A.lt.le).trans_lt L,(Finset.mem_singleton.mp r).trans_lt L]
  intro F s f I P R
  apply le_of_not_gt
  intro h
  rcases (reach_le R).eq_or_lt with e|b
  · have Y : Reach (f d) (f k) := P.keep _ _ _
      ((U.limit.reach hreg U.lt.le).2.lower (G.trans A.lt.le) B)
      (fun _ _ => ⟨I (by simp),I (by simp)⟩)
    have y := P.mono _ (I (by simp)) _ (I (by simp)) (G.trans_lt A.lt)
    rw [e] at Y y
    exact A.gap _ g X (Y.lower X.le (le_of_not_gt (H.2 y)))
  exact E ⟨_,h,b,(ChainActive.before hreg (Or.inr M) R (G.trans h.le)).resolve_left
    (G.trans_lt h).ne'⟩

theorem pin_test_of_ends (U : QuietObstruction q d t δ)
    (D : ChainBefore d p j δ) (A : ReachParent p j) (B : j ≤ t)
    (M : AnyMotion (o) d p) (N : EarlierEnds (o) d j)
    (I : IsolatedCluster (o) d j) (X : ¬Step j)
    (T : DirectPin p j k) (K : j ⋖ k) (R : Reach j k) : AnchorTest d p j k := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨b,g,l,⟨v,r,G,L,Y⟩,Q⟩ := D.high_anchor A I
  obtain ⟨H,Z,W⟩ := N.stop_lower hreg U B M A.lt X
  obtain ⟨u,P'⟩ := exists_covBy_of_noMaxOrder p
  have h := M.choose_spec.1
  have V := le_of_not_gt (P'.2 A.lt)
  let F := {o,d,p,u,b,j,k} ∪ (G ∪ H)
  refine ⟨F,?_,?_⟩
  · intro z m
    simp only [F,Finset.mem_insert,Finset.mem_singleton,Finset.mem_union] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m|m
    exacts [botElem_le hreg _,h.le.trans (A.lt.le.trans K.le),A.lt.le.trans K.le,V.trans K.le,
      l.le.trans K.le,K.le,le_rfl,(L _ m).trans (r.le.trans K.le),(Z _ m).le.trans K.le]
  intro F' s f I' P fd fp
  apply le_of_not_gt
  intro fj
  have d' : d ∈ F' := I' (by simp [F])
  have p' : p ∈ F' := I' (by simp [F])
  have u' : u ∈ F' := I' (by simp [F])
  have b' : b ∈ F' := I' (by simp [F])
  have j' : j ∈ F' := I' (by simp [F])
  have Y' := T.map P p' j' (I' (by simp [F]))
  have E := N _ A.lt M
  rcases fp.eq_or_lt with e|m
  · exact fj.not_ge (E.map_lower hreg T A.lt K (reach_trans A.reach R)
      P p' j' (I' (by simp [F])) e.symm)
  have fR : Reach (f d) (f p) := P.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower h.le (A.lt.le.trans B)) (fun _ _ => ⟨d',p'⟩)
  have S' := W (fun _ a => I' (by simp [F,a])) P (fR.lower fd fp)
  have fu := V.eq_or_lt.elim (fun e => (congrArg f e).trans_lt fj)
    (fun l => (P.mono _ u' _ j' l).trans fj)
  have H' := ChainActive.image_above hreg U M P' P (I' (by simp [F]))
    d' p' u' S' fp (fu.le.trans B)
  have x := P.mono _ p' _ j' A.lt
  have y := Q _ m (x.trans fj) H' (Y'.cofinal x) _ Y'.reach
  have z := Y (fun _ i => I' (by simp [F,i])) P fd fp
  exact y.not_gt (z.trans_lt (P.mono _ b' _ j' l))

theorem tested_of_site (U : QuietObstruction q d t δ)
    (D : ChainBefore d p j δ) (A : ReachParent p j) (B : j ≤ t)
    (P : ConditionalRow (o) d p t δ) (M : ChainActive (o) d p)
    (N : EarlierEnds (o) d j)
    (I : AnyMotion (o) d p → (∃ u, j ⋖ u ∧ DirectPin p j u) → IsolatedCluster (o) d j)
    (X : ¬Step j) :
    (∃ l, TestedChild (o) d p j t δ l) ∧ EndPin j := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases M with rfl|M
  · obtain ⟨l,W⟩ := D.node hreg U A (RowGuard.base U) le_rfl B X
    exact ⟨⟨l,W.tested _⟩, W.row.endPin hreg U A.lt B⟩
  have g := M.choose_spec.1.le
  have Y := D.conditional hreg U A P g B
  have L := D.conditional_lift hreg U A P g B X
  have W := L.flat.recurrent_of_limit A.lt A.reach X
  have V := U.limit.1.trans_le (g.trans A.lt.le)
  have Z (z) (R : Reach j z) := U.base.top.2
    (reach_trans (Reach.lower U.base.top.1 V.le B) R)
  obtain ⟨l,R⟩ := bounded_reach_top Z
  obtain ⟨k,K⟩ := exists_covBy_of_noMaxOrder j
  have R' := (next_iff K).mpr W
  have b := R.2 R'
  have B' := Z _ R.1
  by_cases H : ∃ u, j ⋖ u ∧ DirectPin p j u
  · obtain ⟨u,Ku,T⟩ := H
    have T' := T.pull (reach_refl _) A.lt K
    have E := N _ A.lt M
    have e := b.antisymm (E.short T A.lt K (show Reach j l from R.1))
    refine ⟨⟨l,A,X,Y,L,K.lt.trans_le b,R,B',?_⟩, EndPin.of_direct_pin E T A.lt Ku⟩
    exact e ▸ pin_test_of_ends hreg U D A B M N (I M ⟨u,Ku,T⟩) X T' K R'
  push Not at H
  have Y' := D.no_pin hreg U A P g B H
  have G := P.through A.lt A.reach X B H
  exact ⟨⟨l,A,X,Y,L,K.lt.trans_le b,R,B',Y'.anchor_test hreg U A G g D L R B'⟩,
    Y'.endPin hreg U (M.choose_spec.1.trans A.lt) B⟩

structure EarlierData (z d j t δ : Ω) : Prop where
  tests : EarlierTests z d j t δ
  ends : EarlierEnds z d j

theorem EarlierData.rows (D : EarlierData (o) d j t δ)
    (U : QuietObstruction q d t δ) (N : IsolatedSiteBefore (o) d j) (B : j ≤ t) :
    EarlierRows (o) d j t δ := by
  intro v
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    intro K X M
    rcases M with rfl|H
    · exact (RowGuard.base U).conditional _
    have g := H.choose_spec.1
    have V := K.le.trans B
    have R := (U.limit.reach hreg U.lt.le).2.lower g.le V
    by_cases Q : ReachCofinal v v
    · have T : EarlierRows (o) d v t δ := fun _ h => ih _ h (h.trans K)
      have I := N _ K ⟨H, Or.inl Q⟩
      exact (T.limit hreg U V H Q I).conditional hreg U H I
    obtain ⟨u,G,A⟩ := reach_parent_of_gap hreg R g Q
    obtain ⟨_,T⟩ := D.tests _ K X _ (ChainActive.before hreg (Or.inr H) A.reach G) A
    exact T.row

structure SiteWindow (z d p j t δ : Ω) : Prop where
  active : ChainActive z d p
  parent : ReachParent p j
  bound : j ≤ t
  site : IsolatedSiteBefore z d j
  earlier : EarlierData z d j t δ

section SiteWindowSec

variable (U : QuietObstruction q d t δ) (D : SiteWindow (botElem hreg) d p j t δ)
include D

theorem SiteWindow.node (N : ¬Step v) (K : v < j)
    (L : ChainActive (o) d u) (A : ReachParent u v) (G : p ≤ u) :
    ∃ l, TestedChild (o) d u v t δ l ∧ l < j := by
  obtain ⟨l,T⟩ := D.earlier.tests _ K N _ L A
  exact ⟨l,T,lt_of_not_ge fun h => D.parent.gap _ (G.trans_lt A.lt) K
    (Reach.lower T.top.1 K.le h)⟩

include U

theorem SiteWindow.parent_row : ConditionalRow (o) d p t δ :=
  D.earlier.rows hreg U D.site D.bound _ D.parent.lt
    (no_step_of_reach D.parent.reach D.parent.lt) D.active

theorem SiteWindow.stop_active (G : p ≤ v) (K : v < j)
    (M : ChainActive (o) d v) (W : j ≤ c) (Z : j < c ∨ ¬Step j) :
    ChainStop d p v c := by
  rcases G.eq_or_lt with rfl|g
  · exact .base _ _ _
  have X := M.resolve_left (D.active.low.trans_lt g).ne'
  exact D.earlier.ends.stop_active hreg U D.bound D.active.low D.parent X g K W Z

theorem SiteWindow.split (G : p ≤ v) (K : v < j) :
    ChainActive (o) d v ∨ ∃ u b, p ≤ u ∧ ChainActive (o) d u ∧ ReachParent u b ∧
      Reach b v ∧ ¬AnyMotion (o) d b := by
  have R := D.parent.reach.lower G K.le
  rcases G.eq_or_lt with rfl|g
  · exact Or.inl D.active
  by_cases N : AnyMotion (o) d v
  · exact Or.inl (Or.inr N)
  have h := D.active.low
  have L := (U.limit.reach hreg U.lt.le).2.lower (h.trans G) (K.le.trans D.bound)
  have nz : o < d := (botElem_le hreg _).trans_lt U.limit.1
  obtain ⟨u,M⟩ := moving_maximum hreg nz L
  have Y : p ≤ u := D.active.elim (fun e => e.le.trans M.lower) (M.greatest _ R)
  have X := (reach_le M.reaches).lt_of_ne fun e => N
    (e ▸ M.moves ((h.trans_lt g).trans_eq e.symm))
  obtain ⟨b,B,F,T⟩ := first_reaching X
  have V : ChainActive (o) d u :=
    M.lower.eq_or_lt.elim (fun r => Or.inl r.symm) (fun r => Or.inr (M.moves r))
  exact Or.inr ⟨u,b,Y,V,⟨B,M.reaches.lower B.le (reach_le T),F⟩,T,
    fun Q => B.not_ge (M.greatest _ T Q)⟩

theorem SiteWindow.anchor (G : p ≤ v) (K : v < j)
    (M : ChainActive (o) d v) (N : ¬Step v) : AnchoredBefore d p v j := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases G.eq_or_lt with rfl|g
    · exact ⟨_,K,AnchorTest.base _ _⟩
    have X := M.resolve_left (D.active.low.trans_lt g).ne'
    have R := D.parent.reach.lower g.le K.le
    by_cases Q : ReachCofinal v v
    · have H := D.earlier.rows hreg U D.site D.bound
      have E' : EarlierRows (o) d v t δ := fun _ h => H _ (h.trans K)
      have I := D.site _ K ⟨X, Or.inl Q⟩
      have L := E'.limit hreg U (K.le.trans D.bound) X Q I
      have T : ClusterTests d p v j := by
        refine ⟨D.active.low,g,R,?_,?_⟩
        · intro w W
          exact lt_of_not_ge fun h => D.parent.gap _ g K (W.lower K.le h)
        intro b f h W
        exact ih _ h f.le (h.trans K) (M.before hreg W (D.active.low.trans f.le))
          (no_step_of_reach W h)
      exact T.isolated_anchor hreg U L X I
    obtain ⟨u,h,A⟩ := reach_parent_of_gap hreg R g Q
    have Y := M.before hreg A.reach (D.active.low.trans h)
    obtain ⟨l,B,V⟩ := D.node hreg N K Y A h
    exact (ih _ A.lt h (A.lt.trans K) Y (no_step_of_reach A.reach A.lt)).trans B.test h V

theorem SiteWindow.stop (G : p ≤ v) (K : v < j) (W : j ≤ c) (Z : j < c ∨ ¬Step j) :
    ChainStop d p v c := by
  rcases D.split hreg U G K with M|⟨u,b,g,L,A,R,N⟩
  · exact D.stop_active hreg U G K M W Z
  have H := (reach_le R).trans_lt K
  have T := D.stop_active hreg U g (A.lt.trans H) L W Z
  by_cases X : Step b
  · have E := (reach_le R).eq_or_lt.resolve_right fun h => no_step_of_reach R h X
    subst v
    exact T.step hreg U L.low A X K D.bound W Z
  obtain ⟨l,B,V⟩ := D.node hreg X H L A g
  have B := B.ordinary hreg L.low N
  have Y := B.relative hreg U L.low N
  exact T.branch hreg U L.low A R B.top V D.bound W Z
    (.of_relative (L.low.trans_lt A.lt) B.longer.le Y)

theorem SiteWindow.cover (J : LeastObstructionBound δ) (G : p ≤ v) (K : v < j) :
    ChainCover d p v j δ := by
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    rcases G.eq_or_lt with rfl|g
    · exact .self ⟨_,K,AnchorTest.base _ _⟩ K
    by_cases X : Step v
    · obtain ⟨b,W⟩ := X
      have L := W.le_of_lt g
      exact (ih _ W.lt L (W.lt.trans K)).next W K L
    rcases D.split hreg U G K with M|⟨u,b,h,L,A,R,N⟩
    · exact .self (D.anchor hreg U G K M X) K
    have H := (reach_le R).trans_lt K
    have F := (reach_le R).eq_or_lt.elim (fun e => e.symm ▸ X) (no_step_of_reach R)
    obtain ⟨l,B,V⟩ := D.node hreg F H L A h
    have B := B.ordinary hreg L.low N
    have M := D.anchor hreg U h (A.lt.trans H) L (no_step_of_reach A.reach A.lt)
    have T := M.trans B.test h V
    have W := (B.relative hreg U L.low N).anchor d
    refine ⟨l,B.top.2 R,V,T.trans W (h.trans A.lt.le) V,?_⟩
    intro n x y i e r s b' w k
    exact B.row.quiet hreg U J (L.low.trans_lt A.lt) N B.top (V.trans_le D.bound)
      e r s ((reach_le R).trans b') w k

theorem SiteWindow.before (J : LeastObstructionBound δ) : ChainBefore d p j δ :=
  ⟨fun _ => D.cover hreg U J, fun _ g k _ => D.stop hreg U g k⟩

theorem SiteWindow.finish (J : LeastObstructionBound δ) (N : ¬Step j)
    (I : AnyMotion (o) d p → (∃ u, j ⋖ u ∧ DirectPin p j u) → IsolatedCluster (o) d j) :
    (∃ l, TestedChild (o) d p j t δ l) ∧ EndPin j :=
  tested_of_site hreg U (D.before hreg U J) D.parent D.bound
    (D.parent_row hreg U) D.active D.earlier.ends I N

theorem SiteWindow.high (J : LeastObstructionBound δ) (R : Reach p t)
    (e : E n x y) (h : t < x n) (v : y n < δ) (s : i < n)
    (g : q < x i) (m : x i < y i) (b : y i ≤ t) : j ≤ x i := by
  have X := D.active.quiet hreg U (reach_le R)
  have H := U.minimal.above_quiet hreg U.base e h v s g m b X R
  have Y := (U.minimal.local_lower hreg U.base e h v s g m b).1
  have W := h.trans_le (e.shape.le _ le_rfl)
  have A := D.active.low.trans H.le
  have L := ((U.limit.reach hreg U.lt.le).2.lower A (m.le.trans b))
  have M := (row_system hreg e s ((botElem_le hreg _).trans_lt U.limit.1) L).interior
    hreg (U.limit.rigid hreg U.lt U.base.bound) Y W
  obtain ⟨P,_⟩ := (D.parent_row hreg U e v s (H.trans m).le b
    (R.lower (H.trans m).le b) M).resolve_right (by
      intro X
      have E := b.eq_or_lt.resolve_right fun r => X.step.2 r W
      have Y := X.active
      rw [E] at Y
      exact U.no_top hreg Y.choose_spec)
  have Z := D.bound.trans_lt W
  exact le_of_not_gt fun k => m.ne ((D.before hreg U J).fixed hreg U e v Z.le
    (.inl Z) s D.active.low H.le k D.bound M P)

theorem SiteWindow.strict (J : LeastObstructionBound δ) (R : Reach p t) : j < t := by
  obtain ⟨_,_,_,_,e,h,v,s,g,m,b⟩ := QuietObstruction.high_witness U
  exact (D.high hreg U J R e h v s (U.limit.1.trans g) m b).trans_lt (m.trans_le b)

end SiteWindowSec

theorem IsolatedSiteBefore.data (N : IsolatedSiteBefore (o) d j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (B : j ≤ t) : EarlierData (o) d j t δ := by
  suffices H : ∀ v < j,
      (¬Step v → ∀ u, ChainActive (o) d u → ReachParent u v →
        ∃ l, TestedChild (o) d u v t δ l) ∧
      (AnyMotion (o) d v → EndPin v) by
    exact ⟨fun v K W u L A => (H v K).1 W u L A, fun v K M => (H v K).2 M⟩
  intro v K
  induction v using WellFoundedLT.induction with
  | ind v ih =>
    have N' : IsolatedSiteBefore (o) d v := fun _ h => N _ (h.trans K)
    have E' : EarlierData (o) d v t δ :=
      ⟨fun _ h W u L A => (ih _ h (h.trans K)).1 W u L A,
       fun _ h M => (ih _ h (h.trans K)).2 M⟩
    refine ⟨?_, ?_⟩
    · intro W u L A
      have T : SiteWindow (o) d u v t δ := ⟨L, A, K.le.trans B, N', E'⟩
      exact (T.finish hreg U J W fun Mu ⟨k,Hk,Dp⟩ =>
        N _ K ⟨Dp.active hreg Mu A.lt, Or.inr ⟨u,k,Mu,A,Hk,Dp⟩⟩).1
    · intro M
      by_cases W : Step v
      · exact EndPin.of_step W
      by_cases Q : ReachCofinal v v
      · exact (N _ K ⟨M, Or.inl Q⟩).endPin hreg U (K.le.trans B) M
      have g := M.choose_spec.1
      have R := (U.limit.reach hreg U.lt.le).2.lower g.le (K.le.trans B)
      obtain ⟨u,G,A⟩ := reach_parent_of_gap hreg R g Q
      have L := ChainActive.before hreg (Or.inr M) A.reach G
      have T : SiteWindow (o) d u v t δ := ⟨L, A, K.le.trans B, N', E'⟩
      exact (T.finish hreg U J W fun Mu ⟨k,Hk,Dp⟩ =>
        N _ K ⟨M, Or.inr ⟨u,k,Mu,A,Hk,Dp⟩⟩).2

theorem IsolatedSiteBefore.window (N : IsolatedSiteBefore (o) d j)
    (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (B : j ≤ t) (A : ReachParent p j) (L : ChainActive (o) d p) :
    SiteWindow (o) d p j t δ :=
  ⟨L, A, B, N, N.data hreg U J B⟩

theorem PathBlock.site_pass (U : QuietObstruction q d t δ) (J : LeastObstructionBound δ)
    (D : PathBlock (o) d a t) (A : ReachParent a w) (R : Reach w t)
    (N : IsolatedSiteBefore (o) d w) : PathStep (o) q d a w t δ := by
  have M : ChainActive (o) d a := D.last.lower.eq_or_lt.elim
    (fun E => Or.inl E.symm) (fun g => Or.inr (D.last.moves g))
  have B := N.window hreg U J (reach_le R) A M
  have L := B.strict hreg U J D.last.reaches
  have F : ¬AnyMotion (o) d w := fun X => A.lt.not_ge (D.last.greatest _ R X)
  obtain ⟨⟨_,T⟩,_⟩ := B.finish hreg U J (no_step_of_reach R L) (fun Ma ⟨_, _, Dp⟩ =>
    (F (Dp.active hreg Ma A.lt)).elim)
  have H := T.lift.quiet hreg A.reach (M.quiet hreg U (reach_le D.last.reaches))
  have T := T.ordinary hreg M.low F
  exact ⟨D, A.lt, A.gap, T.row.full hreg U J (M.low.trans_lt A.lt) F L R, H⟩

theorem QuietObstruction.site_passage (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (N : IsolatedSiteBefore (o) d t) :
    PathSuccess (o) q d t δ := by
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  exact ⟨a, w, PathBlock.site_pass hreg U J D A R (fun _ h => N _ (h.trans_le (reach_le R)))⟩

/-- A strict E-gap forces a least repeated-cluster point `j < w` that is itself
a critical cluster site (either `ReachCofinal j j` or a directly pinned child
`DirectPin p j u` of an earlier moving start `p`). -/
theorem repeated_cluster_site_in_gap (gap : S < C) :
    ∃ q d a j w t δ, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      PathBlock (o) d a t ∧ ReachParent a w ∧ Reach w t ∧ j < w ∧
      IsolatedSiteBefore (o) d j ∧ RepeatedCluster (o) d j ∧ ClusterSite (o) d j := by
  obtain ⟨q,d,t,δ,h,J,U,_,P,X⟩ := first_path_in_gap hreg gap
  obtain ⟨a,w,D,A,R⟩ := PathBlock.of_quiet hreg U
  have N : ¬IsolatedSiteBefore (o) d w := fun N => X ⟨_,_,PathBlock.site_pass hreg U J D A R N⟩
  unfold IsolatedSiteBefore IsolatedCluster at N
  push Not at N
  obtain ⟨v,b,S',Q⟩ := N
  obtain ⟨j,⟨Sj,Qj⟩,T⟩ := (@wellFounded_lt Ω _ _).has_min
    {j | ClusterSite (o) d j ∧ ∀ r < j, ∃ v, r < v ∧ v < j ∧ AnyMotion (o) d v ∧ ReachCofinal v v}
    ⟨v,S',Q⟩
  refine ⟨_,_,_,_,_,_,_,h,J,U,P,X,D,A,R,(le_of_not_gt (T _ ⟨S',Q⟩)).trans_lt b,?_,⟨Sj.1,Qj⟩,Sj⟩
  intro z k Sz
  by_contra Z
  unfold IsolatedCluster at Z
  push Not at Z
  exact T _ ⟨Sz,Z⟩ k

/-- An on-path second-order cluster: cofinally many moving accumulations below `j`
actually reach `j`. -/
def OnPathSecondCluster (z d j : Ω) : Prop :=
  ReachCofinal j j ∧ ∀ r < j, ∃ b, r < b ∧ b < j ∧ Reach b j ∧ AnyMotion z d b ∧ ReachCofinal b b

/-- At a directly pinned child with `IsolatedSiteBefore`, every local invariant
(`ChainBefore`, `ConditionalRow`, `LiftableRoof`, `EndPin`, and `IsGreatest` at
the immediate successor) still holds; only `IsolatedCluster` / `pin_test` fails. -/
structure PinnedSiteLocal (z d p j u t δ : Ω) : Prop where
  parent_active : AnyMotion z d p
  parent : ReachParent p j
  parent_cofinal : ReachCofinal p p
  step : j ⋖ u
  pin : DirectPin p j u
  before : ChainBefore d p j δ
  row : ConditionalRow z d j t δ
  lift : LiftableRoof p j
  endPin : EndPin j
  top : IsGreatest {v | Reach j v} u

/-- Exact 3-way structural dichotomy at any repeated-cluster site `j ≤ t`
with `IsolatedSiteBefore (o) d j`. -/
theorem cluster_site_dichotomy (U : QuietObstruction q d t δ)
    (J : LeastObstructionBound δ) (B : j ≤ t)
    (N : IsolatedSiteBefore (o) d j) (R : RepeatedCluster (o) d j)
    (S' : ClusterSite (o) d j) :
    OnPathSecondCluster (o) d j ∨
    (ReachCofinal j j ∧ GuardLimit d j t δ) ∨
    (∃ p u, PinnedSiteLocal (o) d p j u t δ) := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have ED := N.data hreg U J B
  have ER := ED.rows hreg U N B
  rcases S'.2 with Q | ⟨p,u,Mp,A,Ku,Dp⟩
  · by_cases H : ∀ r < j, ∃ b, r < b ∧ b < j ∧ Reach b j ∧ AnyMotion (o) d b ∧ ReachCofinal b b
    · exact Or.inl ⟨Q, H⟩
    push Not at H
    obtain ⟨r, hr, hno⟩ := H
    refine Or.inr (Or.inl ⟨Q, ?_⟩)
    have h := R.1.choose_spec.1
    refine ⟨h, B, Q, ?_, ?_⟩
    · intro a g k Ra l L
      have X := ChainActive.before hreg (Or.inr R.1) Ra g
      have V := U.base.top.2 (reach_trans (Reach.lower U.base.top.1 (U.limit.1.trans h).le B) L)
      exact (ER a k (no_step_of_reach Ra k) X).along k Ra Q L V
    · intro z bz
      obtain ⟨b, gb, kb, Rb⟩ := Q _ (max_lt (max_lt h hr) bz)
      have l1 := (le_max_left _ _).trans_lt gb
      have v1 := (le_max_left _ _).trans_lt l1
      have X := ChainActive.before hreg (Or.inr R.1) Rb v1.le
      have Mb := X.resolve_left v1.ne'
      have Y := ER _ kb (no_step_of_reach Rb kb) X
      exact ⟨_, (le_max_right _ _).trans_lt gb, kb, Rb,
        Y.complete Rb kb Q.no_step (hno _ ((le_max_right _ _).trans_lt l1) kb Rb Mb)⟩
  · refine Or.inr (Or.inr ⟨p, u, ?_⟩)
    have X : ¬Step j := by
      rintro ⟨r, Wr⟩
      obtain ⟨v, hv1, hv2, _, _⟩ := R.2 _ Wr.lt
      exact Wr.2 hv1 hv2
    have W : SiteWindow (o) d p j t δ := ⟨Or.inr Mp, A, B, N, ED⟩
    have CB := W.before hreg U J
    have PR := W.parent_row hreg U
    have g := Mp.choose_spec.1.le
    have CR := CB.conditional hreg U A PR g B
    have LR := CB.conditional_lift hreg U A PR g B X
    have Ep := ED.ends _ A.lt Mp
    have Ej := EndPin.of_direct_pin Ep Dp A.lt Ku
    have Rju : Reach j u := (next_iff Ku).mpr (LR.flat.recurrent_of_limit A.lt A.reach X)
    have Top : IsGreatest {v | Reach j v} u :=
      ⟨Rju, fun _ Rjv => Ep.short Dp A.lt Ku Rjv⟩
    exact ⟨Mp, A, Dp.cofinal A.lt, Ku, Dp, CB, CR, LR, Ej, Top⟩

/-- Combined gap theorem: a strict E-gap `S < C` forces a least repeated-cluster
critical site `j < w` satisfying the 3-way structural dichotomy. -/
theorem repeated_cluster_site_dichotomy_in_gap (gap : S < C) :
    ∃ q d a j w t δ, δ ≤ S ∧ LeastObstructionBound δ ∧ QuietObstruction q d t δ ∧
      PriorPaths (o) q d t δ ∧ ¬PathSuccess (o) q d t δ ∧
      PathBlock (o) d a t ∧ ReachParent a w ∧ Reach w t ∧ j < w ∧
      IsolatedSiteBefore (o) d j ∧ RepeatedCluster (o) d j ∧ ClusterSite (o) d j ∧
      (OnPathSecondCluster (o) d j ∨
        (ReachCofinal j j ∧ GuardLimit d j t δ) ∨
        (∃ p u, PinnedSiteLocal (o) d p j u t δ)) := by
  obtain ⟨q,d,a,j,w,t,δ,h,J,U,P,X,D,A,R,jw,N,RC,CS⟩ := repeated_cluster_site_in_gap hreg gap
  exact ⟨q,d,a,j,w,t,δ,h,J,U,P,X,D,A,R,jw,N,RC,CS,
    cluster_site_dichotomy hreg U J (jw.le.trans (reach_le R)) N RC CS⟩

end LogicUnity.CrossRepo.JointPinsClosureClusterSite

#print axioms LogicUnity.CrossRepo.JointPinsClosureClusterSite.EndPin.of_step
#print axioms LogicUnity.CrossRepo.JointPinsClosureClusterSite.EndPin.of_direct_pin
#print axioms LogicUnity.CrossRepo.JointPinsClosureClusterSite.IsolatedSiteBefore.data
#print axioms LogicUnity.CrossRepo.JointPinsClosureClusterSite.PathBlock.site_pass
#print axioms LogicUnity.CrossRepo.JointPinsClosureClusterSite.QuietObstruction.site_passage
#print axioms LogicUnity.CrossRepo.JointPinsClosureClusterSite.repeated_cluster_site_in_gap
#print axioms LogicUnity.CrossRepo.JointPinsClosureClusterSite.cluster_site_dichotomy
#print axioms LogicUnity.CrossRepo.JointPinsClosureClusterSite.repeated_cluster_site_dichotomy_in_gap
