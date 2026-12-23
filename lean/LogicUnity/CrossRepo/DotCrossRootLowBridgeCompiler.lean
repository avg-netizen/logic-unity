import LogicUnity.CrossRepo.DotCrossRootLowBridgeMacro
import LogicUnity.CrossRepo.DotCrossRootLowCutCompiler
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootLowBridge
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose RoadCrossRoot.Joint
open OmegaLinedSeeds Trial RawOrderedCopy
open DotCrossRootLowCut DotCrossRootLowCutCompiler DotCrossRootWideSeam DotCrossRootWideSum DotCrossRootWideSumCompiler DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem mul_four (r : O) : r*4=(r+r)+(r+r) := by
  change r*(4:ℕ)=(r+r)+(r+r)
  rw [show (4:ℕ)=2+2 by decide,Nat.cast_add,mul_add]
  have two : r*2=r+r := by
    change r*(2:ℕ)=r+r
    rw [show (2:ℕ)=1+1 by decide,Nat.cast_succ,mul_add_one,Nat.cast_one,mul_one]
  simpa only [Nat.cast_ofNat,two]

theorem canonical_body_parts {D : Pat} (v : Valid (base++D)) :
    ∃ X,canonical (base++D)=base++X := by
  obtain ⟨X,eq⟩ := (completes_valid (canonical_path _) v).starts
  exact ⟨X,eq.symm⟩

theorem bridge_rank_canon {H D : Pat} {b r : O} (h : Valid H)
    (v : Valid (base++D)) (pos : 0 < D.length) (w : InternalTree (canonical (base++D)))
    (rh : HasRankRaw (canonical H) b) (rd : HasRankRaw (canonical (base++D)) r) :
    HasRankRaw (bridgeAt (H.length+1) (inflate H D)) (b+r*4) := by
  obtain ⟨X,eq⟩ := canonical_body_parts v
  exact bridgeAt_unstable_rank h v pos eq (eq ▸ w) rh (eq ▸ rd)

theorem bridge_parts_low {H D : Pat} (h : Valid H)
    (v : Valid (base++D)) (pos : 0 < D.length) (w : InternalTree (canonical (base++D)))
    (l : Low (bridgeAt (H.length+1) (inflate H D))) :
    Low (canonical H) ∧ Low (canonical (base++D)) := by
  obtain ⟨X,eq⟩ := canonical_body_parts v
  obtain ⟨x,hx,lx⟩ := l
  obtain ⟨⟨b,hb⟩,⟨r,hr⟩⟩ := (bridgeAt_unstable_ranked_iff h v pos eq (eq ▸ w)).mp ⟨x,hx⟩
  have e := hasRankRaw_unique hx (bridgeAt_unstable_rank h v pos eq (eq ▸ w) hb hr)
  rw [e] at lx
  refine ⟨⟨b,hb,le_self_add.trans_lt lx⟩,⟨r,eq.symm ▸ hr,?_⟩⟩
  exact ((Ordinal.le_mul_left r (by norm_num : 0 < (4:O))).trans le_add_self).trans_lt lx

/-- Two doubling steps followed by one addition. No materialization
of the five actual M children is necessary for naming. -/
def addQuad (f : ℕ) (i j : CutAddr) : Option CutAddr :=
  (addR epsStep f j j).bind fun k=>(addR epsStep f k k).bind fun m=>addR epsStep f i m

theorem addQuad_sound {f : ℕ} {i j k : CutAddr} {b r : O}
    (di : denotesE epsStep i b) (dj : denotesE epsStep j r) (run : addQuad f i j=some k) :
    denotesE epsStep k (b+r*4) := by
  obtain ⟨m,em,h⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨n,en,h⟩ := Option.bind_eq_some_iff.mp h
  have d := addR_sound epsilon_jump dj dj em
  have d' := addR_sound epsilon_jump d d en
  rw [mul_four]
  exact addR_sound epsilon_jump di d' h

theorem addQuad_settles {i j : CutAddr} {b r : O}
    (di : denotesE epsStep i b) (dj : denotesE epsStep j r) :
    ∃ k,Settles (fun f=>addQuad f i j) k ∧ denotesE epsStep k (b+r*4) := by
  obtain ⟨m,sm,dm⟩ := addR_settles epsilon_jump dj dj
  obtain ⟨n,sn,dn⟩ := addR_settles epsilon_jump dm dm
  obtain ⟨k,sk,dk⟩ := addR_settles epsilon_jump di dn
  refine ⟨k,sm.bind (q:=fun f m=>(addR epsStep f m m).bind fun n=>addR epsStep f i n) (sn.bind sk),?_⟩
  rw [mul_four]
  exact dk

def bridgeNameAt (rec : Pat → Option CutAddr) (f : ℕ) (P : Pat) (c : ℕ) : Option CutAddr :=
  let U := P.dropLast
  let H := U.take c
  let D := unLift (c-2) (U.drop c)
  if patternSyntax P=true ∧ 2 ≤ c ∧ c < U.length ∧ U=inflate H D ∧
      P=bridgeAt (c+1) U ∧ certifyInternal f (canonical (base++D))=true then
    (rec (canonical H)).bind fun i=>(rec (canonical (base++D))).bind fun j=>addQuad f i j
  else none

theorem take_valid_base {U : Pat} (v : Valid U) {c : ℕ} (lo : 2 ≤ c) :
    Valid (U.take c) := by
  have p : U.take c<+:U := List.take_prefix ..
  have b : base<+:U.take c := List.prefix_of_prefix_length_le v.starts p (by
    rw [List.length_take];simp [base];have := v.base_len;omega)
  exact v.prefix b p

theorem bridgeNameAt_sound {rec : Pat → Option CutAddr}
    (rs : ∀ {P i}, Low P → rec P=some i → ∃ x,HasRankRaw P x∧denotesE epsStep i x)
    {P : Pat} {f c : ℕ} {i : CutAddr} (l : Low P) (run : bridgeNameAt rec f P c=some i) :
    ∃ x,HasRankRaw P x∧denotesE epsStep i x := by
  unfold bridgeNameAt at run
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
    have w := certifyInternal_sound f (completes_valid (canonical_path _) vd) cert
    have lp := bridge_parts_low vh vd pos w (shape ▸ l)
    obtain ⟨j,e,run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨k,e',run⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨b,hb,db⟩ := rs lp.1 e
    obtain ⟨r,hr,dr⟩ := rs lp.2 e'
    exact ⟨_,shape.symm ▸ bridge_rank_canon vh vd pos w hb hr,addQuad_sound db dr run⟩

theorem bridgeNameAt_halts {g : Clause} (sd : SoundOn Low g)
    {H D : Pat} (h : Valid H) (v : Valid (base++D)) (pos : 0 < D.length)
    (cert : Certifiable (canonical (base++D))) (l : Low (bridgeAt (H.length+1) (inflate H D)))
    (p : Done g (canonical H)) (q : Done g (canonical (base++D))) :
    ∃ k N,∀ f,N ≤ f → (bridgeNameAt (compJ g f k) f (bridgeAt (H.length+1) (inflate H D)) H.length).isSome=true := by
  have wc := cert_sound (completes_valid (canonical_path _) v) cert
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
  unfold bridgeNameAt
  dsimp only
  change (if patternSyntax P=true ∧ 2 ≤ H.length ∧ H.length < P.dropLast.length ∧
      P.dropLast=inflate (P.dropLast.take H.length) (unLift (H.length-2) (P.dropLast.drop H.length)) ∧
      P=bridgeAt (H.length+1) P.dropLast ∧ certifyInternal f (canonical (base++unLift (H.length-2) (P.dropLast.drop H.length)))=true then
    (compJ g f k (canonical (P.dropLast.take H.length))).bind (fun i=>(compJ g f k (canonical (base++unLift (H.length-2) (P.dropLast.drop H.length)))).bind (fun j=>addQuad f i j))
    else none).isSome=true
  rw [t,tH,rD,if_pos ⟨valid_iff_syntax.mp vP,h.base_len,len,rfl,rfl,certifyInternal_mono hC ((le_max_right N C).trans hf)⟩]
  have e := done f ((le_max_left N C).trans hf)
  dsimp only at e
  rw [e]
  rfl

def BridgeAtInput (K : Pat→Prop) (P : Pat) : Prop :=
  ∃ H D,P=bridgeAt (H.length+1) (inflate H D) ∧ Valid H ∧ Valid (base++D) ∧
    0 < D.length ∧ Certifiable (canonical (base++D)) ∧
    JointInput K (canonical H) ∧ JointInput K (canonical (base++D))

def BridgeLevel (K : Pat→Prop) : ℕ→Pat→Prop
  | 0 => K
  | d+1 => fun P=>BridgeLevel K d P ∨ InternalAt (BridgeLevel K d) P ∨ InternalSum (BridgeLevel K d) P ∨ BridgeAtInput (BridgeLevel K d) P

def bridgeSupply (g : Clause) : ℕ→Clause
  | 0 => g
  | d+1 => fun f P=>(bridgeSupply g d f P).orElse fun _=>
    firstSome (fun k=>(omegaInternal (compJ (bridgeSupply g d) f k) f P).orElse fun _=>
      (firstSome (sumInternal (compJ (bridgeSupply g d) f k) f P) P.length).orElse fun _=>
        firstSome (bridgeNameAt (compJ (bridgeSupply g d) f k) f P) P.length) (f+1)

theorem bridgeSupply_sound {g : Clause} (sd : SoundOn Low g) : ∀ d,SoundOn Low (bridgeSupply g d)
  | 0 => sd
  | d+1 => by
    intro l h
    rename_i P f i
    unfold bridgeSupply at h
    rcases RoadCrossRoot.Compose.Tm.orElse_cases h with h|h
    · exact bridgeSupply_sound sd d l h
    · obtain ⟨k,h⟩ := firstSome_some h
      have r : ∀ {P i},Low P→compJ (bridgeSupply g d) f k P=some i→∃ x,HasRankRaw P x ∧ denotesE epsStep i x :=
        fun lp ep=>(compJ_sound low_closed (bridgeSupply_sound sd d) f k lp ep).2
      rcases RoadCrossRoot.Compose.Tm.orElse_cases h with h|h
      · exact omegaInternal_sound r l h
      · rcases RoadCrossRoot.Compose.Tm.orElse_cases h with h|h
        · obtain ⟨c,h⟩ := firstSome_some h
          exact sumInternal_sound r l h
        · obtain ⟨c,h⟩ := firstSome_some h
          exact bridgeNameAt_sound r l h

theorem bridgeSupply_settles {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) :
    ∀ d,SettlesOn (fun P=>Valid P ∧ Low P ∧ BridgeLevel K d P) (bridgeSupply g d)
  | 0 => st
  | d+1 => by
    intro h
    rename_i P
    rcases h with ⟨v,l,h|h|h|h⟩
    · obtain ⟨N,a⟩ := bridgeSupply_settles sd st d ⟨v,l,h⟩
      exact ⟨N,fun f hf=>orElse_some' (a f hf)⟩
    · obtain ⟨D,rfl,v,w,wc,pos,p,q⟩ := h
      have lp := omega_parts_low_internal v (cert_sound v w) pos (fun cl=>cert_sound (completes_valid (canonical_path _) v) (wc cl)) l
      have sd' : SoundOn Low (bridgeSupply g d) := bridgeSupply_sound sd d
      have st' : SettlesOn (fun P=>Valid P ∧ Low P ∧ BridgeLevel K d P) (bridgeSupply g d) := bridgeSupply_settles sd st d
      have p' := (low_leaves p lp.1).done low_closed sd' st' lp.1
      have q' : ¬DotCrossRootJunkWord.Clear (base++D)→Done (bridgeSupply g d) (canonical (base++D)) :=
        fun h=>(low_leaves (q h) (lp.2 h)).done low_closed sd' st' (lp.2 h)
      obtain ⟨k,N,h⟩ := omegaInternal_halts sd' v w pos l wc p' q'
      exact ⟨max k N,fun f hf=>orElse_some (firstSome_hits (c:=k)
        (orElse_some' (h f ((le_max_right ..).trans hf))) (by omega))⟩
    · obtain ⟨U,D,rfl,u,v,w,lo,pos,p,q⟩ := h
      have lp := sum_parts_low_internal u v (cert_sound v w) l
      have sd' : SoundOn Low (bridgeSupply g d) := bridgeSupply_sound sd d
      have st' : SettlesOn (fun P=>Valid P ∧ Low P ∧ BridgeLevel K d P) (bridgeSupply g d) := bridgeSupply_settles sd st d
      have p' := (low_leaves p lp.1).done low_closed sd' st' lp.1
      have q' := (low_leaves q lp.2).done low_closed sd' st' lp.2
      obtain ⟨k,N,h⟩ := sumInternal_halts sd' u v w lo pos l p' q'
      have len : U.length<(inflate U D).length := by simp [inflate,Lift];omega
      exact ⟨max k N,fun f hf=>orElse_some (firstSome_hits (c:=k)
        (orElse_some (orElse_some' (firstSome_hits (c:=U.length) (h f ((le_max_right ..).trans hf)) len))) (by omega))⟩

    · obtain ⟨H,D,rfl,hv,dv,pos,cert,p,q⟩ := h
      have w := cert_sound (completes_valid (canonical_path _) dv) cert
      have lp := bridge_parts_low hv dv pos w l
      have sd' : SoundOn Low (bridgeSupply g d) := bridgeSupply_sound sd d
      have st' : SettlesOn (fun P=>Valid P ∧ Low P ∧ BridgeLevel K d P) (bridgeSupply g d) := bridgeSupply_settles sd st d
      have p' := (low_leaves p lp.1).done low_closed sd' st' lp.1
      have q' := (low_leaves q lp.2).done low_closed sd' st' lp.2
      obtain ⟨k,N,h⟩ := bridgeNameAt_halts sd' hv dv pos cert l p' q'
      have len : H.length<(bridgeAt (H.length+1) (inflate H D)).length := by simp [bridgeAt,inflate,Lift]
      exact ⟨max k N,fun f hf=>orElse_some (firstSome_hits (c:=k)
        (orElse_some (orElse_some (firstSome_hits (c:=H.length) (h f ((le_max_right ..).trans hf)) len))) (by omega))⟩

def nameBridgeWith (g : Clause) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  firstSome (fun d=>nameJ (bridgeSupply g d) fuel P) (fuel+1)

theorem nameBridgeWith_sound {g : Clause} (sd : SoundOn Low g) {fuel : ℕ} {P : Pat} {i : CutAddr}
    (l : Low P) (h : nameBridgeWith g fuel P=some i) :
    Valid P ∧ ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  obtain ⟨d,h⟩ := firstSome_some h
  exact nameJ_sound low_closed (bridgeSupply_sound sd d) l h

theorem nameBridgeWith_total {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) {d : ℕ} {P : Pat} {x : O}
    (h : JointInput (BridgeLevel K d) P) (t : Target P x) :
    ∃ N,∀ f,N≤f→∃ i,nameBridgeWith g f P=some i ∧ denotesE epsStep i x := by
  have l : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed (bridgeSupply_sound sd d) (bridgeSupply_settles sd st d) (low_leaves h l) l
  refine ⟨max N d,fun f hf=>?_⟩
  have h : (nameBridgeWith g f P).isSome=true :=
    firstSome_hits (c:=d) (a f ((le_max_left ..).trans hf)) (by omega)
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_,y,r,di⟩ := nameBridgeWith_sound sd l e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ di⟩

def compareBridgeWith (g : Clause) (fuel : ℕ) (P Q : Pat) : Option Ordering :=
  (nameBridgeWith g fuel P).bind fun i=>(nameBridgeWith g fuel Q).map fun j=>cmpE epsStep i j

theorem compareBridgeWith_sound {g : Clause} (sd : SoundOn Low g)
    {fuel : ℕ} {P Q : Pat} {o : Ordering} {x y : O}
    (t : Target P x) (u : Target Q y) (h : compareBridgeWith g fuel P Q=some o) :
    o.Compares x y := by
  obtain ⟨i,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,e',rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,r,hr,d⟩ := nameBridgeWith_sound sd ⟨x,t.2⟩ e
  obtain ⟨_,s,hs,d'⟩ := nameBridgeWith_sound sd ⟨y,u.2⟩ e'
  rw [hasRankRaw_unique t.2.1 hr,hasRankRaw_unique u.2.1 hs]
  exact cmpE_spec epsilon_jump d d'

theorem compareBridgeWith_total {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) {d e : ℕ} {P Q : Pat} {x y : O}
    (hp : JointInput (BridgeLevel K d) P) (hq : JointInput (BridgeLevel K e) Q)
    (tp : Target P x) (tq : Target Q y) :
    ∃ N,∀ f,N≤f→∃ o,compareBridgeWith g f P Q=some o ∧ o.Compares x y := by
  obtain ⟨N,p⟩ := nameBridgeWith_total sd st hp tp
  obtain ⟨M,q⟩ := nameBridgeWith_total sd st hq tq
  refine ⟨max N M,fun f hf=>?_⟩
  obtain ⟨i,i',di⟩ := p f ((le_max_left ..).trans hf)
  obtain ⟨j,j',dj⟩ := q f ((le_max_right ..).trans hf)
  exact ⟨cmpE epsStep i j,by simp [compareBridgeWith,i',j'],cmpE_spec epsilon_jump di dj⟩

#print axioms bridgeSupply_sound
#print axioms bridgeSupply_settles
#print axioms nameBridgeWith_total
#print axioms compareBridgeWith_total
#print axioms bridgeNameAt_halts
#print axioms bridge_rank_canon
#print axioms bridge_parts_low
#print axioms addQuad_settles
#print axioms bridgeNameAt_sound
end LogicUnity.CrossRepo.DotCrossRootLowBridge
