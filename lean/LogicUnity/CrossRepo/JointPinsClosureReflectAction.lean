import LogicUnity.CrossRepo.JointPinsClosureMoverRepeat

/-!
# Reflecting an anchored motion together with an arbitrary finite test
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


variable {u w v : Ω} {P : Ω → Ω → Prop}

theorem ProperBand.reflect_action (B : ProperBand (o) d a p c t δ)
    (U : QuietObstruction q d t δ) (K : PriorPassages P q d t δ)
    (M : Motion (o) p d a) (N : AnyMotion (o) d r) (k : r ≤ c)
    (V : AnyMotion (o) d b) (l : b < r) (g : a < b)
    (D : Motion a u w v) (s : w ≤ b ∨ Age a b w) (h : u ≤ r)
    (J : Finset Ω) (low : ∀ x ∈ J, x ≤ r) :
    ∃ R f, P (f a) R ∧ PrefixLevel (f a) R ∧ Motion (f a) (f u) (f w) (f v) ∧
      f u ≤ R ∧ f b < R ∧ f r = d ∧
      ∃ t, PosCopy t (o) J f ∧ f (o) = (o) ∧
      ∀ z s, Motion (o) s d z → s ≤ r → z ∈ J → s ∈ J → f s ≤ R := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  have hr := h.lt_of_ne (by
    intro e
    obtain ⟨_,N⟩ := N
    exact D.1.ne (U.quiet_at hreg N (k.trans B.high) _ _ _ D.2 e 1 (by decide)
      (U.limit.1.trans (M.1.trans D.lo)).le))
  obtain ⟨u',W⟩ := exists_covBy_of_noMaxOrder b
  have V' := le_of_not_gt (W.2 l)
  let F : Finset Ω := {a,b,u',w,v,u,r} ∪ J
  obtain ⟨_,N'⟩ := N
  obtain ⟨A,R,f,J',_,T,z,h',_,L,H,fo,fr,S'⟩ := B.reflect hreg U K M N' (g.trans l) k F (by
    intro s m
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at m
    rcases m with (rfl|rfl|rfl|rfl|rfl|rfl|rfl)|m
    exacts [(g.trans l).le,l.le,V',(D.1.trans D.hi).le.trans h,D.hi.le.trans h,h,le_rfl,low _ m])
  have X : a ∈ F := by simp [F]
  have B' : b ∈ F := by simp [F]
  have Z : u' ∈ F := by simp [F]
  have I : w ∈ F := by simp [F]
  have P' : v ∈ F := by simp [F]
  have Q : u ∈ F := by simp [F]
  obtain ⟨_,V⟩ := V
  have W' := S' _ _ (V.trim W) V' B' Z
  have C' := J'.restart.start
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
  have D' := D.map H X I P' Q
  rw [←E] at D'
  have G : f u ≤ R := le_of_not_gt fun y =>
    D'.1.ne (J'.restart.quiet _ _ _ D'.2 y
      (((H.mono _ Q _ (by simp [F]) hr).trans_eq fr).trans (U.lt.trans U.base.bound))
      1 (by decide) D'.lo fw)
  have I' : J ⊆ F := fun _ i => by simp [F,i]
  rw [E] at T C' D'
  exact ⟨_,f,T,C',D',G,(H.mono _ B' _ Z W.lt).trans_le W',fr,_,H.restrict I',fo,
    fun _ _ m k i j => S' _ _ m k (I' i) (I' j)⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperBand.reflect_action
