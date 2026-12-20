import LogicUnity.CrossRepo.JointPinsClosureQuietRoof

/-!
# An obstruction beyond every restart

Use all bounded restarts at once. The first start where
none works has motion inputs at or above every cut whose
lower tests fit below the cut itself.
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

structure RestartObstruction (q d t c : Ω) : Prop extends TowerBoundary q d t c where
  minimal : MinimalMixed t c
  moving : ¬FixedBetween d t c
  stuck : ∀ b, ¬RestartRegion d b t c
  far : ¬NearLayer d t

variable {δ : Ω}

theorem RestartObstruction.room (U : RestartObstruction q d t δ)
    (l : a ≤ t) (w : a ⋖ b) : b < δ :=
  room_of_move U.moving l w

theorem RestartObstruction.quiet_at (U : RestartObstruction q d t δ)
    (M : Motion (o) a d r) (k : r ≤ t) : QuietRoof q r :=
  U.at_motion_before hreg (fun _ w => U.room k w) M k

include hreg in
theorem MinimalMixed.obstruction (K : MinimalMixed t δ)
    (T : Region q t δ) (e : E n x y) (h : t < x n) (v : y n < δ)
    (j : i < n) (g : q < x i) (l : x i < y i) (u : y i ≤ t) :
    ∃ d, RestartObstruction q d t δ ∧ d < x i := by
  classical
  let A := {d | d = x i ∨
    q < d ∧ d < x i ∧ Reach d t ∧ ∀ b, ¬RestartRegion d b t δ}
  have top : x i ∈ A := Or.inl rfl
  obtain ⟨d,P,M⟩ := (@wellFounded_lt Ω _ _).has_min A ⟨_,top⟩
  have f := le_of_not_gt (M _ top)
  have k := f.trans_lt (l.trans_le u)
  have G : q < d := P.elim (fun w => g.trans_eq w.symm) And.left
  have next (z) (s : q ≤ z) (p : z < d) (R : Reach z t) :
      ∃ r w, RestartRegion z r t δ ∧ r < w ∧ w < d ∧ LevelNet z w δ ∧ Region w t δ := by
    have J := p.trans_le f
    obtain ⟨r,U⟩ : ∃ r, RestartRegion z r t δ := by
      rcases s.eq_or_lt with rfl|s
      · exact ⟨_,T.restart⟩
      exact Classical.byContradiction fun H =>
        M _ (Or.inr ⟨s,J,R,fun _ B => H ⟨_,B⟩⟩) p
    obtain ⟨w,N,W,m⟩ := K.local_restart hreg U e h v j J l u
    refine ⟨r,w,U,N.past,?_,N.net,W⟩
    rcases P with b|⟨_,_,D,H⟩
    · exact m.trans_eq b.symm
    exact (le_of_not_gt fun b =>
      N.net.clear hreg p b (D.lower b.le N.high.le)).lt_of_ne
        (fun b => H _ (b ▸ W.restart))
  have L : RegionLimit q d t δ := by
    refine ⟨G,?_⟩
    intro b s
    have m := max_lt G s
    obtain ⟨z,z',⟨r,R⟩,V⟩ := greatest_start hreg T.top.1
      (le_max_left _ b) (m.trans k).le
    obtain ⟨_,w,U,j,p,_,W⟩ := next z z' (r.trans_lt m) R
    have a := U.lower.trans_lt j
    exact ⟨w,lt_of_not_ge fun i => a.not_ge
      (V (show w ∈ {v | v ≤ max q b ∧ Reach v t} from
        ⟨i.trans (le_max_right _ _),W.top.1⟩)),p,z'.trans a.le,W⟩
  obtain ⟨s,_⟩ := K.local_lower hreg T e h v j g l u
  have Z := L.no_finite hreg k T.bound e j f l s (h.trans_le (e.shape.le _ le_rfl))
  have b := f.lt_of_ne (fun r => Z (NearLayer.of_le r.ge))
  have D := (P.resolve_left b.ne).2.2.2
  have B : TowerBoundary q d t δ := by
    refine ⟨T,L,k,?_⟩
    intro z s p R
    obtain ⟨r,w,H,J,W,N,U⟩ := next z s p R
    exact ⟨r,w,H,J,W.le,N,U⟩
  exact ⟨d,⟨B,K,fun J => l.ne (J _ _ _ e h v i j b (l.le.trans u)),D,
    fun H => Z (H.down (l.le.trans u))⟩,b⟩

theorem obstruction_in_gap (gap : S < C) : ∃ q d t, RestartObstruction q d t S := by
  obtain ⟨q,t,M,K⟩ := least_mixed hreg gap
  obtain ⟨n,x,y,i,e,h,v,j,g,l,u⟩ := M.witness
  let P := fun d => ∃ b, RestartRegion d b t S
  obtain ⟨d,U,f,N⟩ := K.outside hreg (P:=P) (fun _ T => ⟨_,T.restart⟩)
    (fun _ H => H) M.1 e h v j g l u
  have w : ¬FixedBetween d t S := fun D => l.ne (D _ _ _ e h v i j f (l.le.trans u))
  exact ⟨q,d,t,U.boundary hreg K w (fun _ H => H),K,w,fun _ T => U.outside ⟨_,T⟩,N⟩

def StrongCut (d b : Ω) := d ≤ b ∧ ∀ z, d ≤ z → z ≤ b → RaisedTest d z b

theorem StrongCut.self (d : Ω) : StrongCut d d :=
  ⟨le_rfl,fun _ h k => le_antisymm h k ▸ RaisedTest.self d⟩

theorem StrongCut.next (A : StrongCut d b) (w : b ⋖ r) : StrongCut d r := by
  refine ⟨A.1.trans w.le,?_⟩
  intro z h k
  rcases k.eq_or_lt with rfl|k
  · exact ((A.2 _ A.1 le_rfl).raise w.le).next w
  exact (A.2 _ h (w.le_of_lt k)).raise w.le

theorem StrongCut.level (A : StrongCut d b) : PrefixLevel d b :=
  (A.2 _ A.1 le_rfl).lower.to_level A.1

theorem StrongCut.pin (A : StrongCut d b) (e : E n x y) (v : b < y n)
    (M : Marked (Response n x y E E) (y n) d d)
    (j : i ≤ n) (l : d ≤ x i) (h : x i ≤ b) : x i = y i := by
  classical
  obtain ⟨B,m,T⟩ := M
  obtain ⟨G,k,U⟩ := A.2 _ l h
  refine marked_finite e ?_ j (FiniteLayer.base _)
  refine ⟨B ∪ G,fun _ t => (Finset.mem_union.mp t).elim (m _) (fun p => (k _ p).trans_lt v),?_⟩
  intro F f H K
  exact U _ (fun _ m => K (Finset.mem_union_right _ m)) _ (x 0) _
    ⟨H.mono,H.fix,H.bound,H.keep⟩ (T _ _ H (fun _ m => K (Finset.mem_union_left _ m)))

theorem RestartObstruction.high (U : RestartObstruction q d t S) (A : StrongCut d b)
    (h : b ≤ t) : b < t := by
  have D := U.moving
  unfold FixedBetween at D
  push Not at D
  obtain ⟨n,x,y,e,l,v,i,j,g,z,k⟩ := D
  have u := U.base.proper _ _ _ e v _ j (U.limit.1.trans g).le z
  have m := (e.shape.le _ j.le).lt_of_ne k
  obtain ⟨s,_⟩ := U.minimal.lower hreg U.base e l v j (U.limit.1.trans g) m u
  have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
    ((U.limit.reach hreg U.lt.le).2.lower g.le z)
  have w := W.interior hreg (U.limit.rigid hreg U.lt U.base.bound) s
    (l.trans_le (e.shape.le _ le_rfl))
  exact (lt_of_not_ge fun r => k (A.pin e (h.trans_lt (l.trans_le (e.shape.le _ le_rfl)))
    w j.le g.le r)).trans (m.trans s)

theorem RestartObstruction.later (U : RestartObstruction q d t S)
    (A : StrongCut d b) (h : b ≤ t) :
    ∃ r, b < r ∧ r ≤ t ∧ AnyMotion (o) d r := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder b
  have B := A.next w
  have k := U.high hreg B (le_of_not_gt (w.2 (U.high hreg A h)))
  by_contra! H
  have D : TestedCap hreg q d p t := ⟨U.base,U.limit,A.1.trans_lt w.lt,k,B.2,
    fun a r M l => lt_of_not_ge fun g => H _ (w.lt.trans_le g) l ⟨a,M⟩⟩
  exact U.stuck _ (D.restart hreg)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.MinimalMixed.obstruction
#print axioms LogicUnity.CrossRepo.JointPinsClosure.obstruction_in_gap
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RestartObstruction.later
