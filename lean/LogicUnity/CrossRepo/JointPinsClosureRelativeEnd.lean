import LogicUnity.CrossRepo.JointPinsClosureInteriorFree

/-!
# A prefix threshold at or past the final descent

Use the first prefix level at or above its successor. If an
increase of the old start stopped before this threshold, the
first motion would map to an earlier marked movement.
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

structure RelativeEnd (q d a p c t δ b r u w v : Ω) : Prop where
  base : LastBand hreg q d a p c t δ b r u w
  low : w ≤ v
  upper : v ≤ t
  high : ∀ z < v, z ≤ c
  short : c < v → u = c ∧ w = v
  level : PrefixLevel a v
  quiet : InteriorFree a v

theorem LastBand.start (D : LastBand hreg q d a p c t δ b r u w) : a < u :=
  D.layer.lt.trans (D.next.hi.trans D.past)

theorem LastBand.relative (D : LastBand hreg q d a p c t δ b r u w) :
    ∃ v, RelativeEnd hreg q d a p c t δ b r u w v := by
  have a' := D.start hreg
  have c' : PrefixLevel a c := by
    obtain ⟨A,L,J⟩ := D.band.level
    exact ⟨A,L,fun _ X _ _ _ H V =>
      J _ X _ _ _ H (fun _ m g => V _ m (g.trans D.first.1.le))⟩
  rcases D.low.eq_or_lt with v|v
  · have Y := (D.low.trans D.band.high).lt_of_ne fun z => D.stuck.no_top hreg (z ▸ D.motion)
    exact ⟨w,D,le_rfl,le_of_not_gt (D.step.2 Y),
      fun _ h => (D.step.le_of_lt h).trans D.low,fun _ => ⟨v,rfl⟩,
      c'.next (v ▸ D.step),fun _ _ _ M g => D.free hreg _ _ _ M g.le⟩
  have z := le_of_not_gt (D.step.2 v)
  obtain ⟨s,⟨l,L⟩,K⟩ := (@wellFounded_lt Ω _ _).has_min
    {s | w ≤ s ∧ PrefixLevel a s} ⟨c,z,c'⟩
  have k := le_of_not_gt (K _ ⟨z,c'⟩)
  have A := age_no_level hreg (a'.trans D.step.lt) l
    (fun _ g h V => K _ ⟨g,V⟩ h)
  exact ⟨_,D,l,k.trans D.band.high,fun _ h => h.le.trans k,fun z => (z.not_ge k).elim,L,(D.free hreg).interior A⟩

theorem RelativeEnd.le (D : RelativeEnd hreg q d a p c t δ b r u w v) : a ≤ v :=
  (D.base.start hreg).le.trans (D.base.step.le.trans D.low)

theorem RelativeEnd.guard (D : RelativeEnd hreg q d a p c t δ b r u w v) :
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
  let W : Finset Ω := {o,d,a,p,r,u,w}
  refine ⟨W,?_,?_⟩
  · intro z m
    simp only [W,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [botElem_le hreg _,E.motion.1.le.trans t',D.le hreg,
      (pr.trans E.past).le.trans t',E.past.le.trans t',t',D.low]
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
  have L := (H.mono _ P _ Z pr).trans_le (D.level.blocks (R.param t) fd)
  have M := E.first.map H O X Y P
  rw [H.fix _ O E.first.lo] at M
  have K := B.interior_before hreg U E.prior E.first E.layer ⟨_,E.next⟩
    D.quiet (D.upper.trans U.base.bound.le) D.high
  exact B.first_shift hreg U E.prior E.first K M t (D.high _ (M.hi.trans L)) L
    (M.1.trans (M.hi.trans L)) (R.lower M.1.le
      ((H.mono _ Y _ P B.step.lt).le.trans (H.mono _ P _ Z pr).le))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.LastBand.relative
#print axioms LogicUnity.CrossRepo.JointPinsClosure.RelativeEnd.guard
