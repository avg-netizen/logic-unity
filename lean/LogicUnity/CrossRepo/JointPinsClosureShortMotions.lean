import LogicUnity.CrossRepo.JointPinsClosureInteriorFree

/-!
# A test by the reach of a moved input

A marked shift of the start transports the first motion. Its
input still reaches strictly beyond the transported roof, so
a ban restricted to these configurations suffices.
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


variable {P : Ω → Ω → Prop} {u v w z' : Ω}

def ShortMotions (a v : Ω) :=
  ∀ p x y z, Motion a p x y → p < z → z < v → Reach y z → False

def ShiftInside (o' a v : Ω) :=
  ∃ x y p z, a < x ∧ Motion o' p x y ∧ Reach x y ∧ p < z ∧ z < v ∧ Reach y z

theorem ProperBand.no_shift_inside (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (L : LayerEnd a b) (N : Motion (o) r d b)
    (V : ShortMotions a v) (k : v ≤ t) (s : ∀ z < v, z ≤ c) :
    ¬ShiftInside (o) a v := by
  classical
  rintro ⟨x₀,y₀,p₀,z₀,g₀,E₀,H₀,j₀,l₀,A₀⟩
  let W := {x | ∃ y u z, a < x ∧ Motion (o) u x y ∧ Reach x y ∧ u < z ∧ z < v ∧ Reach y z}
  obtain ⟨x,⟨y,u,z,g,E,H,j,l,A⟩,I⟩ :=
    (@wellFounded_lt Ω _ _).has_min W ⟨x₀,_,_,_,g₀,E₀,H₀,j₀,l₀,A₀⟩
  have yz := E.hi.trans j
  have yv := yz.trans l
  have yc := s _ yv
  have Y := E.1.le.trans yc
  have G := M.1.trans g
  have B' := row_system hreg E.2 (i := 1) (by decide) M.lo
    ((U.limit.reach hreg U.lt.le).2.lower G.le (Y.trans B.high))
  have R := (B'.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_right
    (fun m => B.motion_clear hreg U K M ⟨_,m.2⟩ yc g E.1 H)
  have h := (j.trans l).trans_le k |>.trans U.base.bound
  have xb : b ≤ x := le_of_not_gt fun t => E.1.ne
    (B.finite_touch hreg U E.2 h (i:=1) (by decide) g.le Y
      ((L.all x t).resolve_left g.not_gt) R).1
  have yb := xb.trans_lt E.1
  have ry := le_of_not_gt ((U.immediate hreg N).2 yb)
  have ru := ry.trans_lt E.hi
  have Q : FixThrough d 2 (triple (o) x u) (triple (o) y u) := by
    intro F low
    let J := {o,d,a,p,b,r,y} ∪ F
    have O : o ∈ J := by simp [J]
    have D : d ∈ J := by simp [J]
    have X : a ∈ J := by simp [J]
    have P' : p ∈ J := by simp [J]
    have B₀ : b ∈ J := by simp [J]
    have S' : r ∈ J := by simp [J]
    have Y' : y ∈ J := by simp [J]
    have L' : F ⊆ J := fun _ m => by simp [J,m]
    have pb := le_of_not_gt (B.step.2 L.lt)
    obtain ⟨f,Q,T,fd⟩ := U.local_respond E.2 h (i:=1) (by decide)
      (G.trans E.1).le (yc.trans B.high) R J (by
      intro z m
      simp only [J,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
      rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
      exacts [M.lo.trans (G.trans (E.1.trans E.hi)),G.trans (E.1.trans E.hi),
        g.trans (E.1.trans E.hi),pb.trans_lt (yb.trans E.hi),yb.trans E.hi,ru,E.hi,low _ m])
    have fy : f y = x := Q.pin 1 (by decide) Y'
    have H' : Reach (f d) (f y) := T.keep _ _ _
      ((U.limit.reach hreg U.lt.le).2.lower (G.trans E.1).le (yc.trans B.high))
      (fun _ _ => ⟨D,Y'⟩)
    rw [fy] at H'
    have fb := (T.mono _ B₀ _ Y' yb).trans_eq fy
    have Z := B.post_guard hreg U K M N L.lt xb Y T O D X B₀ S' fd
      (fb.le.trans Y) H'
    have fixed := (Z.resolve_right (by
      intro v'
      have E' := M.map T O D X P'
      rw [T.fix _ O M.lo] at E'
      have H'' := H'.lower E'.1.le ((T.mono _ X _ B₀ L.lt).le.trans fb.le)
      have A' : Reach (f a) (f r) := T.keep _ _ _ (Reach.lower B.top.1
        (L.lt.trans N.hi).le (ry.trans yc)) (fun _ _ => ⟨X,S'⟩)
      have fr := (T.bound _ S').trans (j.trans l)
      exact I _ ⟨_,_,_,L.lt.trans v'.1,E',H'',T.mono _ P' _ S' (pb.trans_lt N.hi),fr,A'⟩
        ((T.mono _ D _ Y' (G.trans E.1)).trans_eq fy))).1
    have D' := T.restrict L'
    refine ⟨f,⟨D'.mono,fun _ m => Q.fix _ (L' m),fun _ j m => Q.pin _ j (L' m),
      D'.bound,D'.keep⟩,?_⟩
    intro z m g
    rcases g.eq_or_lt with rfl|g
    exacts [fixed,D'.fix _ m g]
  have T := B.post_promote hreg U K M N L.lt E.2 h ru (i:=1) (by decide)
    g.le yb.le yc Q
  exact V _ _ _ _ (T.relative_motion E.2 (i:=1) (by decide) g E.1) j l A

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.no_shift_inside
