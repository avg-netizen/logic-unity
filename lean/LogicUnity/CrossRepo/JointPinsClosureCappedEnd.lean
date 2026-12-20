import LogicUnity.CrossRepo.JointPinsClosureShortMotions

/-!
# Controlling copies at a threshold by short anchored motions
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


variable {u w v s' : Ω}

/-- The interval has no anchored action that crosses the level. -/
def NoOver (a v : Ω) :=
  ∀ u x y, Motion a u x y → x ≤ v → v < u → False

structure CappedBand (q d a p c t δ b r u w : Ω) : Prop where
  band : ProperBand (o) d a p c t δ
  stuck : QuietObstruction q d t δ
  prior : PriorPassages (fun _ _ => True) q d t δ
  least : LeastObstructionBound δ
  first : Motion (o) p d a
  layer : LayerEnd a b
  next : Motion (o) r d b
  past : r < u
  low : u ≤ c
  step : u ⋖ w
  motion : Motion (o) w d u
  last : ∀ z, AnyMotion (o) d z → z ≤ c → z ≤ u

theorem CappedBand.start (D : CappedBand hreg q d a p c t δ b r u w) : a < u :=
  D.layer.lt.trans (D.next.hi.trans D.past)

structure CappedEnd (q d a p c t δ b r u w v : Ω) : Prop where
  base : CappedBand hreg q d a p c t δ b r u w
  low : w ≤ v
  upper : v ≤ t
  high : ∀ z < v, z ≤ c
  short : c < v → u = c ∧ w = v
  level : PrefixLevel a v
  brief : ShortMotions a v
  quiet : NoOver a v

theorem CappedEnd.le (D : CappedEnd hreg q d a p c t δ b r u w v) : a ≤ v :=
  (D.base.start hreg).le.trans (D.base.step.le.trans D.low)

theorem CappedEnd.guard (D : CappedEnd hreg q d a p c t δ b r u w v) :
    ∃ W : Finset Ω, (∀ z ∈ W, z ≤ v) ∧
      ∀ F, W ⊆ F → ∀ s f, PosCopy s d F f → f a ≤ c ∨ f u ≤ c →
        (f d = d → f a ≤ a) ∧ (a ≤ f d → v < f d) := by
  classical
  have E := D.base
  have B := E.band
  have U := E.stuck
  have t' := E.step.le.trans D.low
  have pb := le_of_not_gt (B.step.2 E.layer.lt)
  have pr := pb.trans_lt E.next.hi
  let W : Finset Ω := {o,d,a,p,b,r,u,w}
  refine ⟨W,?_,?_⟩
  · intro z m
    simp only [W,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [botElem_le hreg _,E.motion.1.le.trans t',D.le hreg,
      (pr.trans E.past).le.trans t',(E.next.hi.trans E.past).le.trans t',E.past.le.trans t',t',D.low]
  intro F I s f H V
  have O : o ∈ F := I (by simp [W])
  have X : d ∈ F := I (by simp [W])
  have Y : a ∈ F := I (by simp [W])
  have P : p ∈ F := I (by simp [W])
  have Z : r ∈ F := I (by simp [W])
  have T : u ∈ F := I (by simp [W])
  have W' : w ∈ F := I (by simp [W])
  have G (h : a < f a) := by
    have fu : f u ≤ c := V.elim (fun l =>
      B.top.2 (JointPinsCoreHardWalls.reach_trans (Reach.lower B.top.1 h.le l)
        (show Reach (f a) (f u) from H.keep _ _ _
          (Reach.lower B.top.1 (E.start hreg).le E.low) (fun _ _ => ⟨Y,T⟩)))) id
    exact B.motion_guard hreg U E.prior E.first E.motion E.low
      (E.start hreg) H O X Y T W' fu
  constructor
  · exact fun h => le_of_not_gt fun l => l.not_ge ((G l).1 h)
  intro h
  have ha := H.mono _ X _ Y E.first.1
  have t := h.lt_of_ne (Ne.symm (G (h.trans_lt ha)).2.1)
  by_contra! fd
  have R : Reach (f d) (f r) := H.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower (E.next.1.trans E.next.hi).le
      ((E.past.le.trans E.low).trans B.high)) (fun _ _ => ⟨X,Z⟩)
  have M := E.first.map H O X Y P
  rw [H.fix _ O E.first.lo] at M
  have A' : Reach (f a) (f r) := H.keep _ _ _
    (Reach.lower B.top.1 (E.layer.lt.trans E.next.hi).le (E.past.le.trans E.low))
    (fun _ _ => ⟨Y,Z⟩)
  have b' : f p < f b := by
    have j := pb.lt_of_ne (by
      intro h
      exact E.first.1.ne (U.quiet_at hreg E.next ((E.next.hi.le.trans E.past.le).trans (E.low.trans B.high))
        _ _ _ E.first.2 h 1 (by decide) U.limit.1.le))
    exact H.mono _ P _ (I (by simp [W])) j
  have b'' := H.mono _ (I (by simp [W])) _ Z E.next.hi
  exact B.no_shift_inside hreg U E.prior E.first E.layer E.next D.brief D.upper D.high
    ⟨_,_,_,_,t,M,R.lower M.1.le (H.mono _ Y _ Z (E.layer.lt.trans E.next.hi)).le,
      b',b''.trans_le (D.level.blocks (R.param t) fd),A'.lower (H.mono _ Y _ (I (by simp [W]))
        E.layer.lt).le b''.le⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.CappedEnd.guard
