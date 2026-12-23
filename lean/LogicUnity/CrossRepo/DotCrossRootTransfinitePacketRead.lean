import LogicUnity.CrossRepo.DotCrossRootTransfinitePacketIter
import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaPacketCompiler
import LogicUnity.CrossRepo.DotCrossRootInternalComposeCompiler
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootTransfinitePacket
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawRankCutCertificates
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Joint RoadCrossRoot.Walk RoadCrossRoot.Compose
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open OmegaLinedSeeds Trial
open DotCrossRootCrossingOmega DotCrossRootCrossingOmegaCompiler DotCrossRootJunkWord
open DotCrossRootLowCut DotCrossRootInternalCompose DotCrossRootInternalComposeCompiler
open scoped Ordinal
private abbrev O := Ordinal.{0}

def PrefixCert (A : Pat) : Prop := Isolated A ∨ ComposeCertifiable (base++A)
def prefixTest (f : ℕ) (A : Pat) : Bool :=
  patternSyntax (base++A) && stableOK (base++A) && (isolatedOK A || composeCert f (base++A))

theorem prefixTest_sound {f : ℕ} {A : Pat} (h : prefixTest f A=true) : PrefixBody A := by
  simp only [prefixTest,Bool.and_eq_true,Bool.or_eq_true] at h
  have v := valid_iff_syntax.mpr h.1.1
  refine ⟨v,(stableOK_iff v).mp h.1.2,?_⟩
  rcases h.2 with e|e
  · exact .inl (isolatedOK_iff.mp e)
  · exact .inr (composeCert_sound f v e)

theorem prefixTest_settles {A : Pat} (a : PrefixBody A) (c : PrefixCert A) :
    ∃ N,∀ f,N≤f→prefixTest f A=true := by
  rcases c with i|⟨N,e⟩
  · exact ⟨0,fun f _=>by simp [prefixTest,valid_iff_syntax.mp a.valid,(stableOK_iff a.valid).mpr a.stable,isolatedOK_iff.mpr i]⟩
  · exact ⟨N,fun f hf=>by simp [prefixTest,valid_iff_syntax.mp a.valid,(stableOK_iff a.valid).mpr a.stable,composeCert_mono e hf]⟩

/-- Only one candidate cut inside the affine body is tested. The
host/outer limit cut is read directly; the returned pair is the
completed-host source and the transfinite body source. -/
def prePacketReadAt (f : ℕ) (P : Pat) (c : ℕ) : Option (Pat×Pat) :=
  let U := P.dropLast
  let a := fromEnd (P.getLastD ([],0)).1 3
  let H := U.take (a-1)
  let B := unLift (H.length-2) (U.drop H.length)
  let A := B.take c
  let C := unLift A.length (B.drop A.length)
  let D := C.dropLast
  let t := C.getLastD ([],0)
  if patternSyntax H=true ∧ prefixTest f A=true ∧ packetTest D t=true ∧ P=packetOmega H (prePacket A D t)
    then some (H,A) else none

theorem prePacketReadAt_sound {f c : ℕ} {P H A : Pat} (e : prePacketReadAt f P c=some (H,A)) :
    Valid H ∧ PrefixBody A ∧ ∃ D t,CrossingPacket D t ∧ P=packetOmega H (prePacket A D t) := by
  unfold prePacketReadAt at e
  dsimp only at e
  split at e
  next ok =>
    have q := Option.some.inj e
    simp only [Prod.mk.injEq] at q
    obtain ⟨rfl,rfl⟩ := q
    exact ⟨valid_iff_syntax.mpr ok.1,prefixTest_sound ok.2.1,_,_,packetTest_sound ok.2.2.1,ok.2.2.2⟩
  next=>contradiction

theorem prePacketReadAt_complete {H A D : Pat} {t : Row×ℕ} (h : Valid H) (p : CrossingPacket D t)
    {f : ℕ} (a : prefixTest f A=true) :
    prePacketReadAt f (packetOmega H (prePacket A D t)) A.length=some (H,A) := by
  unfold prePacketReadAt
  dsimp only
  have e : (packetOmega H (prePacket A D t)).dropLast=inflate H (prePacket A D t) := by simp [packetOmega]
  have atH : fromEnd ((packetOmega H (prePacket A D t)).getLastD ([],0)).1 3=off H := by
    rw [packetOmega,List.getLastD_concat]
    simp [nodeRow,fromEnd,show off H≠0 by unfold off;omega]
  rw [e,atH,show off H-1=H.length by simp [off]]
  have b : (inflate H (prePacket A D t)).take H.length=H := by simp [inflate]
  rw [b,show (inflate H (prePacket A D t)).drop H.length=Lift (H.length-2) (prePacket A D t) by simp [inflate],unLift_lift]
  have Aeq : (prePacket A D t).take A.length=A := by simp [prePacket]
  have C : (prePacket A D t).drop A.length=Lift A.length (D++[t]) := by simp [prePacket]
  rw [Aeq,C,unLift_lift,List.dropLast_concat,List.getLastD_concat,if_pos ⟨valid_iff_syntax.mp h,a,packetTest_complete p,rfl⟩]

theorem max_one_mul_omega (a : O) : max 1 a*ω=max ω (a*ω) := by
  by_cases h : 1≤a
  · have q : (ω:O)≤a*ω := by
      have z := mul_le_mul_left h ω
      rwa [one_mul] at z
    rw [max_eq_right h,max_eq_right q]
  · have q : a*ω≤(ω:O) := by
      have z := mul_le_mul_left (le_of_not_ge h) ω
      rwa [one_mul] at z
    rw [max_eq_left (le_of_not_ge h),one_mul,max_eq_left q]

def omegaMaxName (f : ℕ) (i : CutAddr) : Option CutAddr :=
  (timesOmegaR epsStep f i).bind fun j=>(noteNameR f DotCrossRootCrossingOmegaCompiler.omegaNote).map fun w=>
    if ltE epsStep j w then w else j

theorem omegaMaxName_sound {f : ℕ} {i j : CutAddr} {a : O} (d : denotesE epsStep i a)
    (e : omegaMaxName f i=some j) : denotesE epsStep j (max 1 a*ω) := by
  obtain ⟨k,ek,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨w,ew,eq⟩ := Option.map_eq_some_iff.mp e
  have dk := timesOmegaR_sound epsilon_jump d ek
  have dw := noteNameR_sound ew
  rw [DotCrossRootCrossingOmegaCompiler.omega_repr] at dw
  rw [max_one_mul_omega]
  split at eq
  · rename_i lt
    obtain rfl := eq
    have q := (comparisonE epsilon_jump dk dw).mp lt
    rw [max_eq_left q.le]
    exact dw
  · rename_i no
    obtain rfl := eq
    have q : ω≤a*ω := le_of_not_gt fun lt=>no ((comparisonE epsilon_jump dk dw).mpr lt)
    rw [max_eq_right q]
    exact dk

theorem omegaMaxName_settles {i : CutAddr} {a : O} (d : denotesE epsStep i a) :
    ∃ j,Settles (fun f=>omegaMaxName f i) j ∧ denotesE epsStep j (max 1 a*ω) := by
  obtain ⟨k,s,dk⟩ := timesOmegaR_settles epsilon_jump d
  obtain ⟨w,t,dw⟩ := noteNameR_settles DotCrossRootCrossingOmegaCompiler.omegaNote
  let j := if ltE epsStep k w then w else k
  obtain ⟨N,tn⟩ := t
  have tm : Settles (fun f=>(noteNameR f DotCrossRootCrossingOmegaCompiler.omegaNote).map fun w=>if ltE epsStep k w then w else k) j :=
    ⟨N,fun f hf=>by have e := tn f hf; dsimp only at e ⊢; rw [e];rfl⟩
  have m : Settles (fun f=>omegaMaxName f i) j :=
    s.bind (q:=fun f k=>(noteNameR f DotCrossRootCrossingOmegaCompiler.omegaNote).map fun w=>if ltE epsStep k w then w else k) tm
  obtain ⟨N,h⟩ := m
  exact ⟨j,⟨N,h⟩,omegaMaxName_sound d (h N le_rfl)⟩

def plusOmegaMax (f : ℕ) (i j : CutAddr) : Option CutAddr :=
  (omegaMaxName f j).bind fun k=>addR epsStep f i k

theorem plusOmegaMax_sound {f : ℕ} {i j k : CutAddr} {b a : O}
    (di : denotesE epsStep i b) (dj : denotesE epsStep j a) (e : plusOmegaMax f i j=some k) :
    denotesE epsStep k (b+max 1 a*ω) := by
  obtain ⟨m,em,e⟩ := Option.bind_eq_some_iff.mp e
  exact addR_sound epsilon_jump di (omegaMaxName_sound dj em) e

theorem plusOmegaMax_settles {i j : CutAddr} {b a : O}
    (di : denotesE epsStep i b) (dj : denotesE epsStep j a) :
    ∃ k,Settles (fun f=>plusOmegaMax f i j) k ∧ denotesE epsStep k (b+max 1 a*ω) := by
  obtain ⟨m,s,dm⟩ := omegaMaxName_settles dj
  obtain ⟨k,t,dk⟩ := addR_settles epsilon_jump di dm
  exact ⟨k,s.bind (q:=fun f m=>addR epsStep f i m) t,dk⟩

def prePacketNameAt (rec : Pat→Option CutAddr) (f : ℕ) (P : Pat) (c : ℕ) : Option CutAddr :=
  (prePacketReadAt f P c).bind fun (H,A)=>(rec (canonical H)).bind fun i=>
    (rec (base++A)).bind fun j=>plusOmegaMax f i j

theorem prePacketNameAt_sound {rec : Pat→Option CutAddr}
    (rs : ∀ {P i},Low P→ rec P=some i→∃ x,HasRankRaw P x∧denotesE epsStep i x)
    {f c : ℕ} {P : Pat} {i : CutAddr} (l : Low P) (e : prePacketNameAt rec f P c=some i) :
    ∃ x,HasRankRaw P x∧denotesE epsStep i x := by
  obtain ⟨⟨H,A⟩,ea,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨u,a,D,t,p,ep⟩ := prePacketReadAt_sound ea
  obtain ⟨x,hx,lx⟩ := l
  obtain ⟨b,α,hb,ha,eq⟩ := prePacketOmega_ranked_exact u a p (ep ▸ hx)
  have lb : Low (canonical H) := ⟨b,hb,le_self_add.trans_lt (eq ▸ lx)⟩
  have la : Low (base++A) := ⟨α,ha,?_⟩
  swap
  · have z : α≤max 1 α*ω := (le_max_right ..).trans (Ordinal.le_mul_left _ omega0_pos)
    exact (z.trans le_add_self).trans_lt (eq ▸ lx)
  obtain ⟨j,ej,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨k,ek,e⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨y,hy,d⟩ := rs lb ej
  obtain ⟨z,hz,d'⟩ := rs la ek
  have di := plusOmegaMax_sound d d' e
  rw [hasRankRaw_unique hy hb,hasRankRaw_unique hz ha,←eq] at di
  exact ⟨x,hx,di⟩

theorem prePacketNameAt_settles {rec : ℕ→Pat→Option CutAddr} {H A D : Pat} {t : Row×ℕ}
    (h : Valid H) (a : PrefixBody A) (c : PrefixCert A) (p : CrossingPacket D t)
    {i j : CutAddr} {b α : O}
    (u : Settles (fun f=>rec f (canonical H)) i) (v : Settles (fun f=>rec f (base++A)) j)
    (di : denotesE epsStep i b) (dj : denotesE epsStep j α) :
    ∃ k,Settles (fun f=>prePacketNameAt (rec f) f (packetOmega H (prePacket A D t)) A.length) k ∧
    denotesE epsStep k (b+max 1 α*ω) := by
  obtain ⟨L,l⟩ := prefixTest_settles a c
  obtain ⟨k,s,dk⟩ := plusOmegaMax_settles di dj
  obtain ⟨N,e⟩ := u.bind (q:=fun f i=>(rec f (base++A)).bind fun j=>plusOmegaMax f i j)
    (v.bind (q:=fun f j=>plusOmegaMax f i j) s)
  refine ⟨k,⟨max L N,fun f hf=>?_⟩,dk⟩
  unfold prePacketNameAt
  dsimp only
  rw [prePacketReadAt_complete h p (l f ((le_max_left ..).trans hf)),Option.bind_some]
  exact e f ((le_max_right ..).trans hf)

#print axioms prePacketReadAt_sound
#print axioms prePacketReadAt_complete
#print axioms prePacketNameAt_sound
#print axioms prePacketNameAt_settles
end LogicUnity.CrossRepo.DotCrossRootTransfinitePacket
