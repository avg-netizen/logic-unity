import LogicUnity.CrossRepo.JointPinsClosureInteriorFailure

/-!
# Reflection of prefix levels at anchored motions

When a later moving point lowers the configuration, a failure
of a prefix level at an activated roof lowers with it. The
earlier threshold then forces a contradiction.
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


variable {v w u z' : Ω}

theorem ProperBand.reflect_level (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages LevelActions q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d r) (k : r ≤ c)
    (V : AnyMotion (o) d b) (l : b < r) (g : a < b)
    (D : Motion a u w z') (s : w ≤ b ∨ Age a b w) (h : u ≤ r) :
    PrefixLevel a u := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have hr := h.lt_of_ne (by
    intro e
    obtain ⟨_,N⟩ := N
    exact D.1.ne (U.quiet_at hreg N (k.trans B.high) _ _ _ D.2 e 1 (by decide)
      (U.limit.1.trans (M.1.trans D.lo)).le))
  obtain ⟨u',W⟩ := exists_covBy_of_noMaxOrder b
  obtain ⟨y',Y⟩ := exists_covBy_of_noMaxOrder u
  have v := le_of_not_gt (W.2 l)
  have v' := le_of_not_gt (Y.2 hr)
  let F : Finset Ω := {a,b,u',w,z',u,y',r}
  obtain ⟨_,N'⟩ := N
  obtain ⟨A,R,f,J,_,T,z,h',_,L,H,_,fr,S'⟩ := B.reflect hreg U K M N' (g.trans l) k F (by
    intro s m
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    exacts [(g.trans l).le,l.le,v,(D.1.trans D.hi).le.trans h,D.hi.le.trans h,h,v',le_rfl])
  have X : a ∈ F := by simp [F]
  have B' : b ∈ F := by simp [F]
  have Z : u' ∈ F := by simp [F]
  have I : w ∈ F := by simp [F]
  have P : z' ∈ F := by simp [F]
  have Q : u ∈ F := by simp [F]
  have Q' : y' ∈ F := by simp [F]
  obtain ⟨_,V⟩ := V
  have W' := S' _ _ (V.trim W) v B' Z
  have C' := J.restart.start
  have fb := (H.mono _ B' _ Z W.lt).le.trans W'
  have E := h'.eq_or_lt.resolve_right fun l => z.not_ge
    (C'.blocks (L.param l) ((H.mono _ X _ B' g).le.trans fb))
  have fw : f w ≤ R := by
    rcases s with s|s
    · exact (s.eq_or_lt.elim (fun z => (congrArg f z).le)
        (fun z => (H.mono _ I _ B' z).le)).trans fb
    have A' := s.map H X B' I
    rw [←E] at A'
    exact C'.blocks A' fb
  have D' := D.map H X I P Q
  rw [←E] at D'
  have G : f u ≤ R := le_of_not_gt fun y =>
    D'.1.ne (J.restart.quiet _ _ _ D'.2 y
      (((H.mono _ Q _ (by simp [F]) hr).trans_eq fr).trans (U.lt.trans U.base.bound))
      1 (by decide) D'.lo fw)
  refine (prefix_level_iff (D.lo.trans (D.1.trans D.hi)) Y).mpr ?_
  intro A'
  have T' := A'.map H X Q Q'
  rw [←E] at T'
  exact (H.mono _ Q _ Q' Y.lt).not_ge ((T _ _ _ D' G).blocks T' le_rfl)

theorem ProperBand.levels_to_mover (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages LevelActions q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d r) (k : r ≤ c)
    (V : AnyMotion (o) d b) (l : b < r) (A : Age a b v) (h : v ≤ r) :
    LevelActions a v := by
  intro s x y D t
  have G := (D.1.trans D.hi).le.trans t
  exact B.reflect_level hreg U K M N k V l A.lo D
    ((le_or_gt x b).imp_right (fun n => age_part hreg A le_rfl n.le G)) (t.trans h)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.reflect_level
#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.levels_to_mover
