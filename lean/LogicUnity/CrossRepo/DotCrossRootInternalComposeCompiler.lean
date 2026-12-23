import LogicUnity.CrossRepo.DotCrossRootInternalComposeCertificate
import LogicUnity.CrossRepo.DotCrossRootLowBridgeCompiler
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootInternalComposeCompiler
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose RoadCrossRoot.Joint
open OmegaLinedSeeds Trial
open DotCrossRootLowCut DotCrossRootLowBridge DotCrossRootInternalCompose DotCrossRootLowCutCompiler DotCrossRootWideSumCompiler DotCrossRootWideSeam DotCrossRootWideSeamCompiler DotCrossRootWideSum DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

open DotCrossRootUnstableOmegaRepeat DotCrossRootUnstableOmegaSimple

/-- Read the isolated omega body, then (only when it contains an
unavoidable M) also read its canonical completion. -/
def omegaCompose (rec : Pat→Option CutAddr) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  let D := P.dropLast.drop 2
  if patternSyntax P=true ∧ P=omegaPointer D ∧ composeCert fuel (base++D)=true ∧ (noMOK (base++D) || composeCert fuel (canonical (base++D)))=true ∧ 0<D.length then
    (rec (base++D)).bind fun i=>
      if noMOK (base++D) then timesOmegaR epsStep fuel i
      else (rec (canonical (base++D))).bind fun j=>
        (timesOmegaR epsStep fuel j).map fun k=>if ltE epsStep i k then k else i
  else none

theorem omegaCompose_sound {rec : Pat→Option CutAddr}
    (rs : ∀ {P i}, Low P → rec P=some i → ∃ x,HasRankRaw P x ∧ denotesE epsStep i x)
    {fuel : ℕ} {P : Pat} {i : CutAddr} (l : Low P) (h : omegaCompose rec fuel P=some i) :
    ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  unfold omegaCompose at h
  dsimp only at h
  split at h
  swap; · contradiction
  next ok =>
    obtain ⟨syn,e,isol,can,pos⟩ := ok
    let D := P.dropLast.drop 2
    have vP := valid_iff_syntax.mpr syn
    have v := (omega_body (e ▸ vP)).1
    have iso := composeCert_sound fuel v isol
    have cw : ¬Clear (base++D)→InternalTree (canonical (base++D)) := by
      intro cl
      rw [Bool.or_eq_true] at can
      rcases can with h|h
      · exact (cl ((noMOK_iff _ v).mp h)).elim
      · exact composeCert_sound fuel (completes_valid (canonical_path _) v) h
    have l' := omega_parts_low_internal v iso pos cw (e ▸ l)
    obtain ⟨j,ej,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,hr,d⟩ := rs l'.1 ej
    split at h
    next clear =>
      have cl := (noMOK_iff _ v).mp clear
      exact ⟨_,e.symm ▸ omega_clear_internal v iso pos cl hr,timesOmegaR_sound epsilon_jump d h⟩
    next bad =>
      have cl : ¬Clear (base++D) := fun q=>bad ((noMOK_iff _ v).mpr q)
      obtain ⟨j',ej',h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c,hc,d'⟩ := rs (l'.2 cl) ej'
      obtain ⟨k,ek,ei⟩ := Option.map_eq_some_iff.mp h
      have dk := timesOmegaR_sound epsilon_jump d' ek
      have br : HasRankRaw P (max (c*ω) r) := e.symm ▸ omega_not_clear_internal v iso pos (cw cl) cl hr hc
      split at ei
      next yes =>
        obtain rfl := ei
        have q := (comparisonE epsilon_jump d dk).mp yes
        rw [max_eq_left q.le] at br
        exact ⟨_,br,dk⟩
      next no =>
        obtain rfl := ei
        have q : c*ω≤r := le_of_not_gt fun t=>no ((comparisonE epsilon_jump d dk).mpr t)
        rw [max_eq_right q] at br
        exact ⟨_,br,d⟩

/-- A finite cut plus deflation identifies the new sum constructor.
Unlike the old sumAt, it does not test stability of the prefix.
The finite suffix test selects the one prefix whose rank matters. -/
def sumCompose (rec : Pat→Option CutAddr) (fuel : ℕ) (P : Pat) (c : ℕ) : Option CutAddr :=
  let U := P.take c
  let D := unLift (c-2) (P.drop c)
  if patternSyntax P=true ∧ (2<c ∧ c<P.length) ∧ P=inflate U D ∧ composeCert fuel (base++D)=true then
    (rec (prefixFor U D)).bind fun i=>(rec (base++D)).bind fun j=>addR epsStep fuel i j
  else none

theorem sumCompose_sound {rec : Pat→Option CutAddr}
    (rs : ∀ {P i},Low P → rec P=some i → ∃ x,HasRankRaw P x ∧ denotesE epsStep i x)
    {fuel : ℕ} {P : Pat} {i : CutAddr} {c : ℕ} (l : Low P) (h : sumCompose rec fuel P c=some i) :
    ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  unfold sumCompose at h
  dsimp only at h
  split at h
  swap; · contradiction
  next ok =>
    obtain ⟨syn,lo,e,good⟩ := ok
    have v := valid_iff_syntax.mpr syn
    have vu := take_valid v lo.1
    have vd := deflate_valid vu (e ▸ v)
    have w := composeCert_sound fuel vd good
    have l' := sum_parts_low_internal vu vd w (e ▸ l)
    obtain ⟨j,p,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m,q,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,ha,da⟩ := rs l'.1 p
    obtain ⟨b,hb,db⟩ := rs l'.2 q
    exact ⟨_,e.symm ▸ rank_context_internal hb rfl vd w vu ha,addR_sound epsilon_jump da db h⟩


theorem omegaCompose_halts {g : Clause} (sd : SoundOn Low g) {D : Pat} (v : Valid (base++D))
    (cert : ComposeCertifiable (base++D)) (pos : 0<D.length) (l : Low (omegaPointer D))
    (certC : ¬Clear (base++D)→ComposeCertifiable (canonical (base++D)))
    (ordinary : Done g (base++D)) (norm : ¬Clear (base++D)→Done g (canonical (base++D))) :
    ∃ k N,∀ f,N≤f→(omegaCompose (compJ g f k) f (omegaPointer D)).isSome=true := by
  have iso := compose_cert_sound v cert
  have cw := fun cl=>compose_cert_sound (completes_valid (canonical_path _) v) (certC cl)
  have lp := omega_parts_low_internal v iso pos cw l
  obtain ⟨L0,b0⟩ := cert
  obtain ⟨K,s⟩ := ordinary.settle low_closed sd lp.1
  have e : (omegaPointer D).dropLast.drop 2=D := by unfold omegaPointer;rw [List.dropLast_concat];rfl
  have syn := valid_iff_syntax.mp (omega_valid v pos)
  by_cases cl : Clear (base++D)
  · obtain ⟨i,r,si,di⟩ := s K le_rfl
    obtain ⟨j,sj,dj⟩ := timesOmegaR_settles epsilon_jump di
    obtain ⟨N,done⟩ := si.bind sj
    refine ⟨K,max N L0,fun f hf=>?_⟩
    unfold omegaCompose
    dsimp only
    have a := composeCert_mono b0 ((le_max_right N L0).trans hf)
    have can : (noMOK (base++D) || composeCert f (canonical (base++D)))=true := by simp [(noMOK_iff _ v).mpr cl]
    rw [e,if_pos ⟨syn,rfl,a,can,pos⟩]
    simp only [(noMOK_iff _ v).mpr cl,if_true]
    have w := done f ((le_max_left N L0).trans hf)
    dsimp only at w
    rw [w];rfl
  · obtain ⟨LC,bc⟩ := certC cl
    obtain ⟨L,t⟩ := (norm cl).settle low_closed sd (lp.2 cl)
    let k := max K L
    obtain ⟨i,r,si,di⟩ := s k (le_max_left ..)
    obtain ⟨j,c,sj,dj⟩ := t k (le_max_right ..)
    obtain ⟨m,sm,dm⟩ := timesOmegaR_settles epsilon_jump dj
    have sm' : Settles (fun f=>(timesOmegaR epsStep f j).map fun k=>if ltE epsStep i k then k else i) (if ltE epsStep i m then m else i) := by
      obtain ⟨M,hm⟩ := sm
      exact ⟨M,fun f hf=>by
        have e : timesOmegaR epsStep f j=some m := hm f hf
        simp only [e,Option.map_some]⟩
    obtain ⟨N,done⟩ := si.bind (q:=fun f i=>(compJ g f k (canonical (base++D))).bind fun j=>
      (timesOmegaR epsStep f j).map fun k=>if ltE epsStep i k then k else i)
      (sj.bind (q:=fun f j=>(timesOmegaR epsStep f j).map fun k=>if ltE epsStep i k then k else i)
        sm')
    refine ⟨k,max N (max L0 LC),fun f hf=>?_⟩
    have no : noMOK (base++D)=false := Bool.eq_false_iff.mpr (fun q=>cl ((noMOK_iff _ v).mp q))
    unfold omegaCompose
    dsimp only
    have a := composeCert_mono b0 ((le_max_left L0 LC).trans ((le_max_right N _).trans hf))
    have b := composeCert_mono bc ((le_max_right L0 LC).trans ((le_max_right N _).trans hf))
    have can : (noMOK (base++D) || composeCert f (canonical (base++D)))=true := by simp [b]
    rw [e,if_pos ⟨syn,rfl,a,can,pos⟩]
    simp only [no,Bool.false_eq_true,if_false]
    have w := done f ((le_max_left N _).trans hf)
    dsimp only at w
    rw [w];rfl

theorem sumCompose_halts {g : Clause} (sd : SoundOn Low g) {U D : Pat}
    (u : Valid U) (v : Valid (base++D)) (cert : ComposeCertifiable (base++D))
    (lo : 2<U.length) (pos : 0<D.length) (l : Low (inflate U D))
    (p : Done g (prefixFor U D)) (q : Done g (base++D)) :
    ∃ k N,∀ f,N≤f→(sumCompose (compJ g f k) f (inflate U D) U.length).isSome=true := by
  have w := compose_cert_sound v cert
  obtain ⟨L0,b0⟩ := cert
  have lp := sum_parts_low_internal u v w l
  obtain ⟨K,p⟩ := p.settle low_closed sd lp.1
  obtain ⟨L,q⟩ := q.settle low_closed sd lp.2
  let k := max K L
  obtain ⟨i,a,si,di⟩ := p k (le_max_left ..)
  obtain ⟨j,b,sj,dj⟩ := q k (le_max_right ..)
  obtain ⟨m,sm,dm⟩ := addR_settles epsilon_jump di dj
  obtain ⟨N,done⟩ := si.bind (q:=fun f i=>(compJ g f k (base++D)).bind fun j=>addR epsStep f i j)
    (sj.bind (q:=fun f j=>addR epsStep f i j) sm)
  have t : (inflate U D).take U.length=U := by simp [inflate]
  have r : unLift (U.length-2) ((inflate U D).drop U.length)=D := by
    rw [inflate,List.drop_left];exact unLift_lift _ _
  have len : U.length<(inflate U D).length := by simp [inflate,Lift];omega
  refine ⟨k,max N L0,fun f hf=>?_⟩
  unfold sumCompose
  dsimp only
  rw [t,r,if_pos ⟨valid_iff_syntax.mp (inflate_valid u v),⟨lo,len⟩,rfl,composeCert_mono b0 ((le_max_right N L0).trans hf)⟩]
  have e := done f ((le_max_left N L0).trans hf)
  dsimp only at e
  rw [e];rfl

def ComposeAt (K : Pat→Prop) (P : Pat) : Prop :=
  ∃ D,P=omegaPointer D ∧ Valid (base++D) ∧ ComposeCertifiable (base++D) ∧
    (¬Clear (base++D)→ComposeCertifiable (canonical (base++D))) ∧ 0<D.length ∧
    JointInput K (base++D) ∧ (¬Clear (base++D)→JointInput K (canonical (base++D)))

def ComposeSum (K : Pat→Prop) (P : Pat) : Prop :=
  ∃ U D, P=inflate U D ∧ Valid U ∧ Valid (base++D) ∧ ComposeCertifiable (base++D) ∧ 2<U.length ∧ 0<D.length ∧
    JointInput K (prefixFor U D) ∧ JointInput K (base++D)

/-- Generic combined levels: one can alternate new sums and new
omega-pointers arbitrarily, with the latest base clause as a parameter. -/
def bridgeComposeAt (rec : Pat → Option CutAddr) (f : ℕ) (P : Pat) (c : ℕ) : Option CutAddr :=
  let U := P.dropLast
  let H := U.take c
  let D := unLift (c-2) (U.drop c)
  if patternSyntax P=true ∧ 2 ≤ c ∧ c < U.length ∧ U=inflate H D ∧
      P=bridgeAt (c+1) U ∧ composeCert f (canonical (base++D))=true then
    (rec (canonical H)).bind fun i=>(rec (canonical (base++D))).bind fun j=>addQuad f i j
  else none

theorem bridgeComposeAt_sound {rec : Pat → Option CutAddr}
    (rs : ∀ {P i}, Low P → rec P=some i → ∃ x,HasRankRaw P x∧denotesE epsStep i x)
    {P : Pat} {f c : ℕ} {i : CutAddr} (l : Low P) (run : bridgeComposeAt rec f P c=some i) :
    ∃ x,HasRankRaw P x∧denotesE epsStep i x := by
  unfold bridgeComposeAt at run
  dsimp only at run
  split at run
  swap;· contradiction
  next ok =>
    obtain ⟨syn,lo,fit,eq,p,cert⟩ := ok
    let U := P.dropLast
    let H := U.take c
    let D := unLift (c-2) (U.drop c)
    have vp := valid_iff_syntax.mpr syn
    have fit' : c < U.length := fit
    have up : 2 < P.length := by
      have q : U.length+1=P.length := by simp [U];have := vp.base_len;omega
      omega
    have vu : Valid U := vp.dropLast up
    have vh : Valid H := take_valid_base vu lo
    have vd : Valid (base++D) := deflate_valid vh (eq ▸ vu)
    have pos : 0 < D.length := by simp [D,unLift,List.length_drop];omega
    have size : H.length=c := by simp [H,List.length_take,Nat.min_eq_left fit'.le]
    have shape : P=bridgeAt (H.length+1) (inflate H D) := by rw [size,←eq];exact p
    have w := composeCert_sound f (completes_valid (canonical_path _) vd) cert
    have lp := bridge_parts_low vh vd pos w (shape ▸ l)
    obtain ⟨j,e,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨k,e',run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨b,hb,db⟩ := rs lp.1 e
    obtain ⟨r,hr,dr⟩ := rs lp.2 e'
    exact ⟨_,shape.symm ▸ bridge_rank_canon vh vd pos w hb hr,addQuad_sound db dr run⟩

theorem bridgeComposeAt_halts {g : Clause} (sd : SoundOn Low g)
    {H D : Pat} (h : Valid H) (v : Valid (base++D)) (pos : 0 < D.length)
    (cert : ComposeCertifiable (canonical (base++D))) (l : Low (bridgeAt (H.length+1) (inflate H D)))
    (p : Done g (canonical H)) (q : Done g (canonical (base++D))) :
    ∃ k N,∀ f,N ≤ f → (bridgeComposeAt (compJ g f k) f (bridgeAt (H.length+1) (inflate H D)) H.length).isSome=true := by
  have wc := compose_cert_sound (completes_valid (canonical_path _) v) cert
  have lp := bridge_parts_low h v pos wc l
  obtain ⟨C,hC⟩ := cert
  obtain ⟨K,p⟩ := p.settle low_closed sd lp.1
  obtain ⟨L,q⟩ := q.settle low_closed sd lp.2
  let k := max K L
  obtain ⟨i,b,si,di⟩ := p k (le_max_left ..)
  obtain ⟨j,r,sj,dj⟩ := q k (le_max_right ..)
  obtain ⟨m,sm,dm⟩ := addQuad_settles di dj
  obtain ⟨N,done⟩ := si.bind
    (q:=fun f i=>(compJ g f k (canonical (base++D))).bind fun j=>addQuad f i j)
    (sj.bind (q:=fun f j=>addQuad f i j) sm)
  let U := inflate H D
  let P := bridgeAt (H.length+1) U
  have t : P.dropLast=U := by simp [P,bridgeAt]
  have tH : U.take H.length=H := by simp [U,inflate]
  have rD : unLift (H.length-2) (U.drop H.length)=D := by
    dsimp only [U];rw [inflate,List.drop_left];exact unLift_lift _ _
  have len : H.length < U.length := by simp [U,inflate,Lift];omega
  have vP := bridgeAt_valid (a:=H.length+1) (inflate_valid h v) (by have := h.base_len;omega) (by omega : H.length+1 ≤ U.length)
  refine ⟨k,max N C,fun f hf=>?_⟩
  unfold bridgeComposeAt
  dsimp only
  change (if patternSyntax P=true ∧ 2 ≤ H.length ∧ H.length < P.dropLast.length ∧
      P.dropLast=inflate (P.dropLast.take H.length) (unLift (H.length-2) (P.dropLast.drop H.length)) ∧
      P=bridgeAt (H.length+1) P.dropLast ∧ composeCert f (canonical (base++unLift (H.length-2) (P.dropLast.drop H.length)))=true then
    (compJ g f k (canonical (P.dropLast.take H.length))).bind (fun i=>(compJ g f k (canonical (base++unLift (H.length-2) (P.dropLast.drop H.length)))).bind (fun j=>addQuad f i j))
    else none).isSome=true
  rw [t,tH,rD,if_pos ⟨valid_iff_syntax.mp vP,h.base_len,len,rfl,rfl,composeCert_mono hC ((le_max_right N C).trans hf)⟩]
  have e := done f ((le_max_left N C).trans hf)
  dsimp only at e
  rw [e]
  rfl

def ComposeBridgeAt (K : Pat→Prop) (P : Pat) : Prop :=
  ∃ H D,P=bridgeAt (H.length+1) (inflate H D) ∧ Valid H ∧ Valid (base++D) ∧
    0 < D.length ∧ ComposeCertifiable (canonical (base++D)) ∧
    JointInput K (canonical H) ∧ JointInput K (canonical (base++D))

def ComposeLevel (K : Pat→Prop) : ℕ→Pat→Prop
  | 0 => K
  | d+1 => fun P=>ComposeLevel K d P ∨ ComposeAt (ComposeLevel K d) P ∨ ComposeSum (ComposeLevel K d) P ∨ ComposeBridgeAt (ComposeLevel K d) P

def composeSupply (g : Clause) : ℕ→Clause
  | 0 => g
  | d+1 => fun f P=>(composeSupply g d f P).orElse fun _=>
    firstSome (fun k=>(omegaCompose (compJ (composeSupply g d) f k) f P).orElse fun _=>
      (firstSome (sumCompose (compJ (composeSupply g d) f k) f P) P.length).orElse fun _=>
        firstSome (bridgeComposeAt (compJ (composeSupply g d) f k) f P) P.length) (f+1)

theorem composeSupply_sound {g : Clause} (sd : SoundOn Low g) : ∀ d,SoundOn Low (composeSupply g d)
  | 0 => sd
  | d+1 => by
    intro l h
    rename_i P f i
    unfold composeSupply at h
    rcases RoadCrossRoot.Compose.Tm.orElse_cases h with h|h
    · exact composeSupply_sound sd d l h
    · obtain ⟨k,h⟩ := firstSome_some h
      have r : ∀ {P i},Low P→compJ (composeSupply g d) f k P=some i→∃ x,HasRankRaw P x ∧ denotesE epsStep i x :=
        fun lp ep=>(compJ_sound low_closed (composeSupply_sound sd d) f k lp ep).2
      rcases RoadCrossRoot.Compose.Tm.orElse_cases h with h|h
      · exact omegaCompose_sound r l h
      · rcases RoadCrossRoot.Compose.Tm.orElse_cases h with h|h
        · obtain ⟨c,h⟩ := firstSome_some h
          exact sumCompose_sound r l h
        · obtain ⟨c,h⟩ := firstSome_some h
          exact bridgeComposeAt_sound r l h

theorem composeSupply_settles {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) :
    ∀ d,SettlesOn (fun P=>Valid P ∧ Low P ∧ ComposeLevel K d P) (composeSupply g d)
  | 0 => st
  | d+1 => by
    intro h
    rename_i P
    rcases h with ⟨v,l,h|h|h|h⟩
    · obtain ⟨N,a⟩ := composeSupply_settles sd st d ⟨v,l,h⟩
      exact ⟨N,fun f hf=>orElse_some' (a f hf)⟩
    · obtain ⟨D,rfl,v,w,wc,pos,p,q⟩ := h
      have lp := omega_parts_low_internal v (compose_cert_sound v w) pos (fun cl=>compose_cert_sound (completes_valid (canonical_path _) v) (wc cl)) l
      have sd' : SoundOn Low (composeSupply g d) := composeSupply_sound sd d
      have st' : SettlesOn (fun P=>Valid P ∧ Low P ∧ ComposeLevel K d P) (composeSupply g d) := composeSupply_settles sd st d
      have p' := (low_leaves p lp.1).done low_closed sd' st' lp.1
      have q' : ¬DotCrossRootJunkWord.Clear (base++D)→Done (composeSupply g d) (canonical (base++D)) :=
        fun h=>(low_leaves (q h) (lp.2 h)).done low_closed sd' st' (lp.2 h)
      obtain ⟨k,N,h⟩ := omegaCompose_halts sd' v w pos l wc p' q'
      exact ⟨max k N,fun f hf=>orElse_some (firstSome_hits (c:=k)
        (orElse_some' (h f ((le_max_right ..).trans hf))) (by omega))⟩
    · obtain ⟨U,D,rfl,u,v,w,lo,pos,p,q⟩ := h
      have lp := sum_parts_low_internal u v (compose_cert_sound v w) l
      have sd' : SoundOn Low (composeSupply g d) := composeSupply_sound sd d
      have st' : SettlesOn (fun P=>Valid P ∧ Low P ∧ ComposeLevel K d P) (composeSupply g d) := composeSupply_settles sd st d
      have p' := (low_leaves p lp.1).done low_closed sd' st' lp.1
      have q' := (low_leaves q lp.2).done low_closed sd' st' lp.2
      obtain ⟨k,N,h⟩ := sumCompose_halts sd' u v w lo pos l p' q'
      have len : U.length<(inflate U D).length := by simp [inflate,Lift];omega
      exact ⟨max k N,fun f hf=>orElse_some (firstSome_hits (c:=k)
        (orElse_some (orElse_some' (firstSome_hits (c:=U.length) (h f ((le_max_right ..).trans hf)) len))) (by omega))⟩

    · obtain ⟨H,D,rfl,hv,dv,pos,cert,p,q⟩ := h
      have w := compose_cert_sound (completes_valid (canonical_path _) dv) cert
      have lp := bridge_parts_low hv dv pos w l
      have sd' : SoundOn Low (composeSupply g d) := composeSupply_sound sd d
      have st' : SettlesOn (fun P=>Valid P ∧ Low P ∧ ComposeLevel K d P) (composeSupply g d) := composeSupply_settles sd st d
      have p' := (low_leaves p lp.1).done low_closed sd' st' lp.1
      have q' := (low_leaves q lp.2).done low_closed sd' st' lp.2
      obtain ⟨k,N,h⟩ := bridgeComposeAt_halts sd' hv dv pos cert l p' q'
      have len : H.length<(bridgeAt (H.length+1) (inflate H D)).length := by simp [bridgeAt,inflate,Lift]
      exact ⟨max k N,fun f hf=>orElse_some (firstSome_hits (c:=k)
        (orElse_some (orElse_some (firstSome_hits (c:=H.length) (h f ((le_max_right ..).trans hf)) len))) (by omega))⟩

def nameComposeWith (g : Clause) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  firstSome (fun d=>nameJ (composeSupply g d) fuel P) (fuel+1)

theorem nameComposeWith_sound {g : Clause} (sd : SoundOn Low g) {fuel : ℕ} {P : Pat} {i : CutAddr}
    (l : Low P) (h : nameComposeWith g fuel P=some i) :
    Valid P ∧ ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  obtain ⟨d,h⟩ := firstSome_some h
  exact nameJ_sound low_closed (composeSupply_sound sd d) l h

theorem nameComposeWith_total {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) {d : ℕ} {P : Pat} {x : O}
    (h : JointInput (ComposeLevel K d) P) (t : Target P x) :
    ∃ N,∀ f,N≤f→∃ i,nameComposeWith g f P=some i ∧ denotesE epsStep i x := by
  have l : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed (composeSupply_sound sd d) (composeSupply_settles sd st d) (low_leaves h l) l
  refine ⟨max N d,fun f hf=>?_⟩
  have h : (nameComposeWith g f P).isSome=true :=
    firstSome_hits (c:=d) (a f ((le_max_left ..).trans hf)) (by omega)
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_,y,r,di⟩ := nameComposeWith_sound sd l e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ di⟩

def compareComposeWith (g : Clause) (fuel : ℕ) (P Q : Pat) : Option Ordering :=
  (nameComposeWith g fuel P).bind fun i=>(nameComposeWith g fuel Q).map fun j=>cmpE epsStep i j

theorem compareComposeWith_sound {g : Clause} (sd : SoundOn Low g)
    {fuel : ℕ} {P Q : Pat} {o : Ordering} {x y : O}
    (t : Target P x) (u : Target Q y) (h : compareComposeWith g fuel P Q=some o) :
    o.Compares x y := by
  obtain ⟨i,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,e',rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,r,hr,d⟩ := nameComposeWith_sound sd ⟨x,t.2⟩ e
  obtain ⟨_,s,hs,d'⟩ := nameComposeWith_sound sd ⟨y,u.2⟩ e'
  rw [hasRankRaw_unique t.2.1 hr,hasRankRaw_unique u.2.1 hs]
  exact cmpE_spec epsilon_jump d d'

theorem compareComposeWith_total {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) {d e : ℕ} {P Q : Pat} {x y : O}
    (hp : JointInput (ComposeLevel K d) P) (hq : JointInput (ComposeLevel K e) Q)
    (tp : Target P x) (tq : Target Q y) :
    ∃ N,∀ f,N≤f→∃ o,compareComposeWith g f P Q=some o ∧ o.Compares x y := by
  obtain ⟨N,p⟩ := nameComposeWith_total sd st hp tp
  obtain ⟨M,q⟩ := nameComposeWith_total sd st hq tq
  refine ⟨max N M,fun f hf=>?_⟩
  obtain ⟨i,i',di⟩ := p f ((le_max_left ..).trans hf)
  obtain ⟨j,j',dj⟩ := q f ((le_max_right ..).trans hf)
  exact ⟨cmpE epsStep i j,by simp [compareComposeWith,i',j'],cmpE_spec epsilon_jump di dj⟩

#print axioms bridgeComposeAt_sound
#print axioms bridgeComposeAt_halts
#print axioms composeSupply_sound
#print axioms composeSupply_settles
#print axioms nameComposeWith_total
#print axioms compareComposeWith_total
#print axioms omegaCompose_sound
#print axioms sumCompose_sound
end LogicUnity.CrossRepo.DotCrossRootInternalComposeCompiler
