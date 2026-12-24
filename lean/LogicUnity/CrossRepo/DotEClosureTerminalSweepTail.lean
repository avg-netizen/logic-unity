import LogicUnity.CrossRepo.DotEClosureTerminalSweepCrossAny

namespace LogicUnity.CrossRepo.DotEClosureTerminalSweep
open LogicUnity.CrossRepo.JointPins
open LogicUnity.CrossRepo.JointPinsCoreLocation
open LogicUnity.CrossRepo.JointPinsStageOne
open LogicUnity.CrossRepo.JointPinsStageOneBarriers
open LogicUnity.CrossRepo.JointPinsStageOneParamThreshold
open LogicUnity.CrossRepo.JointPinsOpusRestart
open LogicUnity.CrossRepo.JointPinsSlidingDichotomy
open LogicUnity.CrossRepo.JointPinsRoom
open LogicUnity.CrossRepo.JointPinsParamClosureEquiv
open LogicUnity.CrossRepo.JointPinsLaneTwoSidedPin
open LogicUnity.CrossRepo.JointPinsFiniteGapRigidity
open LogicUnity.CrossRepo.JointPinsCoreHardWalls (reach_trans reach_le reach_refl)
open LogicUnity.CrossRepo.JointPinsClosure
open LogicUnity.CrossRepo.JointPinsClosureStuckLimit (QuietObstruction)
open LogicUnity.CrossRepo.JointPinsClosureTerminalPin
open LogicUnity.CrossRepo.DotEClosureTerminalGuard
open LogicUnity.CrossRepo.JointPinsClosureNoJumpBranch
open LogicUnity.CrossRepo.GeminiEClosureHorizon
open LogicUnity.CrossRepo.JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t w k l v j δ wv lv u : Ω}

open JointPinsClosureLimitHorizon
variable (hreg : OmegaRegular Ω)
variable (B : FarRoof (botElem hreg) d r a w k c l t δ)
variable (U : QuietObstruction q d t δ) (L : LayerEnd c j)
include hreg B U L

variable {cap w_pin h_pin : Ω}

/-- The unique pivot is marked in a high row for every input already
at or after the pivot, provided the output is within the root's
reach. If the image of the root rises inside the pocket, preserving
its reach to the actual input contradicts the parent gap. -/
theorem swept_pin_target_mark (ju : j<u) (H : SweptPrefix d t δ j u)
    (R_u : Reach u cap) (ct : cap≤t) (uw : u<w_pin)
    (K : w_pin⋖h_pin) (Q : DirectPin u w_pin h_pin)
    {n i : ℕ} {x y : ℕ→Ω} (e : E n x y) (V : y n<δ) (s : i<n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (wx : w_pin≤x i) (yc : y i≤cap) (far : h_pin<y n) :
    Marked (Response n x y E E) (y n) w_pin w_pin := by
  classical
  have Single := swept_single_pin hreg ju H
  have Parent := Single.parent hreg Q uw
  have uy : u≤y i := uw.le.trans (wx.trans (e.shape.le _ s.le))
  have R : Reach u (y i) := R_u.lower uy yc
  have Mu : Marked (Response n x y E E) (y n) u u := by
    rcases swept_cofinal_row hreg B U L ju ((reach_le R_u).trans ct) H.ready
      (Q.cofinal uw) e V s uy (yc.trans ct) R Md with A|⟨K',uz,P⟩
    · exact A.1
    have eq : y i=w_pin := Single P uz Q uw
    exact (K'.2 (eq.symm ▸ K.lt) far).elim
  obtain ⟨A,Al,HA⟩:=Mu
  let F : Finset Ω := {u,w_pin,h_pin,y i}∪A
  refine ⟨F,?_,?_⟩
  · intro z hz
    simp only [F,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hz
    rcases hz with (rfl|rfl|rfl|rfl)|hz
    exacts [uw.trans (K.lt.trans far),K.lt.trans far,far,e.shape.right _ _ s le_rfl,Al _ hz]
  intro G f P I
  have fu := HA _ _ P (fun _ hz=>by apply I; simp [F,hz])
  have uG : u∈G := I (by simp [F])
  have wG : w_pin∈G := I (by simp [F])
  have hG : h_pin∈G := I (by simp [F])
  have yG : y i∈G := I (by simp [F])
  let PC : PosCopy (x n) (x 0) G f := ⟨P.mono,P.fix,P.bound,P.keep⟩
  by_contra! fw
  rcases fu.eq_or_lt with eq|rise
  · have Q' := Q.map PC uG wG hG
    have strict := P.mono _ uG _ wG uw
    rw [←eq] at strict Q'
    exact fw.ne (Single Q' strict Q uw)
  have fuw : f u<w_pin := (P.mono _ uG _ wG uw).trans fw
  have Rf' : Reach (f u) (f (y i)) :=
    PC.keep 0 _ _ R (fun _ _=>⟨uG,yG⟩)
  have Rfx : Reach (f u) (x i) := P.pin _ s.le yG ▸ Rf'
  have Rf : Reach (f u) w_pin := Rfx.lower fuw.le wx
  exact Parent.gap _ rise fuw Rf

/-- In particular all finite layers after the pivot are fixed in
such high rows; this need not assume the pivot successor is the
greatest reach. -/
theorem swept_pivot_finite_fixed (ju : j<u) (H : SweptPrefix d t δ j u)
    (R_u : Reach u cap) (ct : cap≤t) (uw : u<w_pin)
    (K : w_pin⋖h_pin) (Q : DirectPin u w_pin h_pin)
    {n i : ℕ} {x y : ℕ→Ω} (e : E n x y) (V : y n<δ) (s : i<n)
    (Md : Marked (Response n x y E E) (y n) d d)
    (F : FiniteLayer w_pin (x i)) (yc : y i≤cap) (far : h_pin<y n) :
    x i=y i :=
  marked_finite e (swept_pin_target_mark hreg B U L ju H R_u ct uw K Q e V s Md F.le yc far) s.le F

/-- Any nonstep strictly below the new greatest reach is a flat roof:
nonimmediate marked movement was already excluded by reflection;
unmarked movement would be immediate and contradict nonstep. -/
theorem horizon_flat_below (ju : j<u) (Fj : FixedBelow d j δ)
    (H : SweptPrefix d t δ j u) (R_u : Reach u cap) (cl : cap≤l)
    {z : Ω} (uz : u≤z) (zc : z<cap) (Nz : ¬Step z) : FlatRoof d z := by
  intro n x y e X Y i s g
  have zt : z≤t := zc.le.trans (cl.trans B.top.bound)
  have V := Y.trans_lt (zt.trans_lt U.base.bound)
  have it := ((e.shape.right _ _ s le_rfl).trans_eq Y).le.trans zt
  have Md : Marked (Response n x y E E) (y n) d d := by
    by_contra W
    exact Nz ⟨_,Y ▸ U.immediate hreg (QuietObstruction.exceptional hreg U e V s g it W).motion⟩
  intro m h
  rcases h.eq_or_lt with rfl|h
  · exact X.trans Y.symm
  rcases le_or_gt (x m) d with dx|dx
  · have R := (U.limit.reach hreg U.lt.le).2.lower g it
    exact (RowGuard.base U e V s g it R Md).2 m h.le dx
  by_contra eq
  have move := (e.shape.le _ h.le).lt_of_ne eq
  rcases lt_or_ge (x m) j with xj|jx
  · exact eq (Fj e V ((ju.le.trans uz).trans Y.ge) Md h dx.le xj)
  rcases lt_or_ge (x m) u with xu|ux
  · exact Nz ⟨_,Y ▸ swept_marked_immediate hreg B U L H e V Md h jx xu move⟩
  exact Nz ⟨_,Y ▸ horizon_marked_immediate hreg B U L ju H R_u cl e (Y.trans_lt zc) h Md ux move⟩

/-- Conditional diagnostic for the older ShortPin route: if the
earlier swept roots satisfy ShortPin, any new reachable nonstep
strictly after a pin must be at the top or immediately before it.
No finite tail length is assumed or enumerated. -/
theorem later_nonstep_near_top (ju : j<u) (Fj : FixedBelow d j δ)
    (H : SweptPrefix d t δ j u) (Prior : ∀ s,j≤s→s<u→ShortPin s)
    (Top : IsGreatest {z | Reach u z} cap) (cl : cap≤l)
    (uw : u<w_pin) (Q : DirectPin u w_pin h_pin)
    {z : Ω} (wz : w_pin<z) (R : Reach u z) (Nz : ¬Step z) :
    z=cap ∨ z⋖cap := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  rcases (Top.2 R).eq_or_lt with eq|zc
  · exact .inl eq
  obtain ⟨z',Kz⟩:=exists_covBy_of_noMaxOrder z
  have z'c : z'≤cap := le_of_not_gt (Kz.2 zc)
  rcases z'c.eq_or_lt with eq|z'c
  · exact .inr (eq ▸ Kz)
  exfalso
  have uz := uw.trans_le wz.le
  have dz : d<z := (B.below.low.trans (B.roof.above.trans (B.roof.roof_lt.trans
    (L.lt.trans ju)))).trans uz
  have Rdz := (U.limit.reach hreg U.lt.le).2.lower dz.le (zc.le.trans (cl.trans B.top.bound))
  have Flat := horizon_flat_below hreg B U L ju Fj H Top.1 cl uz.le zc Nz
  have Rzz' := (next_iff Kz).mpr (Flat.recurrent_of_limit dz Rdz Nz)
  obtain ⟨k,K⟩:=exists_covBy_of_noMaxOrder w_pin
  have kz : k≤z := le_of_not_gt (K.2 wz)
  have P := Q.pull (reach_refl _) uw K
  let F : Finset Ω := {j,u,w_pin,k,z,z'}
  obtain ⟨f,E⟩:=Top.1.respond F (by
    intro a ha
    simp only [F,Finset.mem_insert,Finset.mem_singleton] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl
    exacts [ju.trans (uw.trans (wz.trans zc)),uw.trans (wz.trans zc),wz.trans zc,
      kz.trans_lt zc,zc,z'c])
  let PC : PosCopy u u F f := ⟨E.mono,E.fix,E.bound,E.keep⟩
  have fj : f j=j := E.fix _ (by simp [F]) ju
  have jfu : j<f u := fj.symm.trans_lt (E.mono _ (by simp [F]) _ (by simp [F]) ju)
  have fuu : f u<u := E.bound _ (by simp [F])
  have Qf := P.map PC (by simp [F]) (by simp [F]) (by simp [F])
  have Rf : Reach (f u) (f z) := PC.keep 0 _ _ R (fun _ _=>⟨by simp [F],by simp [F]⟩)
  have Rff : Reach (f z) (f z') := PC.keep 0 _ _ Rzz' (fun _ _=>⟨by simp [F],by simp [F]⟩)
  have Nf := no_step_of_reach Rff (E.mono _ (by simp [F]) _ (by simp [F]) Kz.lt)
  exact Nf (Prior _ jfu.le fuu Qf (E.mono _ (by simp [F]) _ (by simp [F]) uw)
    Rf (E.mono _ (by simp [F]) _ (by simp [F]) wz))

#print axioms swept_pin_target_mark
#print axioms swept_pivot_finite_fixed
#print axioms horizon_flat_below
#print axioms later_nonstep_near_top
end LogicUnity.CrossRepo.DotEClosureTerminalSweep
