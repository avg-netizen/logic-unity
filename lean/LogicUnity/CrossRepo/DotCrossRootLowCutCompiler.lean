import LogicUnity.CrossRepo.DotCrossRootLowCutCertificate
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootLowCutCompiler
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose RoadCrossRoot.Joint
open OmegaLinedSeeds Trial
open DotCrossRootLowCut DotCrossRootWideSumCompiler DotCrossRootWideSeam DotCrossRootWideSeamCompiler DotCrossRootWideSum DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

open DotCrossRootUnstableOmegaRepeat DotCrossRootUnstableOmegaSimple

def Certifiable (P : Pat) : Prop := ∃ n,certifyInternal n P=true

theorem cert_sound {P : Pat} (v : Valid P) (c : Certifiable P) : InternalTree P := by
  obtain ⟨n,h⟩ := c
  exact certifyInternal_sound n v h

theorem omega_parts_low_internal {D : Pat} (v : Valid (base++D)) (iso : InternalTree (base++D)) (pos : 0<D.length)
    (cw : ¬Clear (base++D)→InternalTree (canonical (base++D))) (l : Low (omegaPointer D)) :
    Low (base++D) ∧ (¬Clear (base++D)→Low (canonical (base++D))) := by
  obtain ⟨x,h,l⟩ := l
  by_cases cl : Clear (base++D)
  · obtain ⟨r,hr⟩ := erase_internal v v iso (two_ranked v pos ⟨x,h⟩)
    have eq := hasRankRaw_unique h (omega_clear_internal v iso pos cl hr)
    exact ⟨⟨r,hr,(Ordinal.le_mul_left _ omega0_pos).trans_lt (eq ▸ l)⟩,fun p=>(p cl).elim⟩
  · obtain ⟨r,c,hr,hc,eq⟩ := omega_internal_parts v iso pos (cw cl) cl h
    rw [eq] at l
    exact ⟨⟨r,hr,(le_max_right ..).trans_lt l⟩,fun _=>⟨c,hc,
      ((Ordinal.le_mul_left _ omega0_pos).trans (le_max_left ..)).trans_lt l⟩⟩

/-- Read the isolated omega body, then (only when it contains an
unavoidable M) also read its canonical completion. -/
def omegaInternal (rec : Pat→Option CutAddr) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  let D := P.dropLast.drop 2
  if patternSyntax P=true ∧ P=omegaPointer D ∧ certifyInternal fuel (base++D)=true ∧ (noMOK (base++D) || certifyInternal fuel (canonical (base++D)))=true ∧ 0<D.length then
    (rec (base++D)).bind fun i=>
      if noMOK (base++D) then timesOmegaR epsStep fuel i
      else (rec (canonical (base++D))).bind fun j=>
        (timesOmegaR epsStep fuel j).map fun k=>if ltE epsStep i k then k else i
  else none

theorem omegaInternal_sound {rec : Pat→Option CutAddr}
    (rs : ∀ {P i}, Low P → rec P=some i → ∃ x,HasRankRaw P x ∧ denotesE epsStep i x)
    {fuel : ℕ} {P : Pat} {i : CutAddr} (l : Low P) (h : omegaInternal rec fuel P=some i) :
    ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  unfold omegaInternal at h
  dsimp only at h
  split at h
  swap; · contradiction
  next ok =>
    obtain ⟨syn,e,isol,can,pos⟩ := ok
    let D := P.dropLast.drop 2
    have vP := valid_iff_syntax.mpr syn
    have v := (omega_body (e ▸ vP)).1
    have iso := certifyInternal_sound fuel v isol
    have cw : ¬Clear (base++D)→InternalTree (canonical (base++D)) := by
      intro cl
      rw [Bool.or_eq_true] at can
      rcases can with h|h
      · exact (cl ((noMOK_iff _ v).mp h)).elim
      · exact certifyInternal_sound fuel (completes_valid (canonical_path _) v) h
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

theorem sum_parts_low_internal {U D : Pat} (v : Valid U) (w : Valid (base++D))
    (g : InternalTree (base++D)) (l : Low (inflate U D)) :
    Low (prefixFor U D) ∧ Low (base++D) := by
  obtain ⟨x,r,l⟩ := l
  obtain ⟨a,b,p,q,e⟩ := sum_parts_internal v w g r
  rw [e] at l
  exact ⟨⟨a,p,le_self_add.trans_lt l⟩,⟨b,q,le_add_self.trans_lt l⟩⟩

/-- A finite cut plus deflation identifies the new sum constructor.
Unlike the old sumAt, it does not test stability of the prefix.
The finite suffix test selects the one prefix whose rank matters. -/
def sumInternal (rec : Pat→Option CutAddr) (fuel : ℕ) (P : Pat) (c : ℕ) : Option CutAddr :=
  let U := P.take c
  let D := unLift (c-2) (P.drop c)
  if patternSyntax P=true ∧ (2<c ∧ c<P.length) ∧ P=inflate U D ∧ certifyInternal fuel (base++D)=true then
    (rec (prefixFor U D)).bind fun i=>(rec (base++D)).bind fun j=>addR epsStep fuel i j
  else none

theorem sumInternal_sound {rec : Pat→Option CutAddr}
    (rs : ∀ {P i},Low P → rec P=some i → ∃ x,HasRankRaw P x ∧ denotesE epsStep i x)
    {fuel : ℕ} {P : Pat} {i : CutAddr} {c : ℕ} (l : Low P) (h : sumInternal rec fuel P c=some i) :
    ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  unfold sumInternal at h
  dsimp only at h
  split at h
  swap; · contradiction
  next ok =>
    obtain ⟨syn,lo,e,good⟩ := ok
    have v := valid_iff_syntax.mpr syn
    have vu := take_valid v lo.1
    have vd := deflate_valid vu (e ▸ v)
    have w := certifyInternal_sound fuel vd good
    have l' := sum_parts_low_internal vu vd w (e ▸ l)
    obtain ⟨j,p,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m,q,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,ha,da⟩ := rs l'.1 p
    obtain ⟨b,hb,db⟩ := rs l'.2 q
    exact ⟨_,e.symm ▸ rank_context_internal hb rfl vd w vu ha,addR_sound epsilon_jump da db h⟩


theorem omegaInternal_halts {g : Clause} (sd : SoundOn Low g) {D : Pat} (v : Valid (base++D))
    (cert : Certifiable (base++D)) (pos : 0<D.length) (l : Low (omegaPointer D))
    (certC : ¬Clear (base++D)→Certifiable (canonical (base++D)))
    (ordinary : Done g (base++D)) (norm : ¬Clear (base++D)→Done g (canonical (base++D))) :
    ∃ k N,∀ f,N≤f→(omegaInternal (compJ g f k) f (omegaPointer D)).isSome=true := by
  have iso := cert_sound v cert
  have cw := fun cl=>cert_sound (completes_valid (canonical_path _) v) (certC cl)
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
    unfold omegaInternal
    dsimp only
    have a := certifyInternal_mono b0 ((le_max_right N L0).trans hf)
    have can : (noMOK (base++D) || certifyInternal f (canonical (base++D)))=true := by simp [(noMOK_iff _ v).mpr cl]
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
    unfold omegaInternal
    dsimp only
    have a := certifyInternal_mono b0 ((le_max_left L0 LC).trans ((le_max_right N _).trans hf))
    have b := certifyInternal_mono bc ((le_max_right L0 LC).trans ((le_max_right N _).trans hf))
    have can : (noMOK (base++D) || certifyInternal f (canonical (base++D)))=true := by simp [b]
    rw [e,if_pos ⟨syn,rfl,a,can,pos⟩]
    simp only [no,Bool.false_eq_true,if_false]
    have w := done f ((le_max_left N _).trans hf)
    dsimp only at w
    rw [w];rfl

theorem sumInternal_halts {g : Clause} (sd : SoundOn Low g) {U D : Pat}
    (u : Valid U) (v : Valid (base++D)) (cert : Certifiable (base++D))
    (lo : 2<U.length) (pos : 0<D.length) (l : Low (inflate U D))
    (p : Done g (prefixFor U D)) (q : Done g (base++D)) :
    ∃ k N,∀ f,N≤f→(sumInternal (compJ g f k) f (inflate U D) U.length).isSome=true := by
  have w := cert_sound v cert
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
  unfold sumInternal
  dsimp only
  rw [t,r,if_pos ⟨valid_iff_syntax.mp (inflate_valid u v),⟨lo,len⟩,rfl,certifyInternal_mono b0 ((le_max_right N L0).trans hf)⟩]
  have e := done f ((le_max_left N L0).trans hf)
  dsimp only at e
  rw [e];rfl

def InternalAt (K : Pat→Prop) (P : Pat) : Prop :=
  ∃ D,P=omegaPointer D ∧ Valid (base++D) ∧ Certifiable (base++D) ∧
    (¬Clear (base++D)→Certifiable (canonical (base++D))) ∧ 0<D.length ∧
    JointInput K (base++D) ∧ (¬Clear (base++D)→JointInput K (canonical (base++D)))

def InternalSum (K : Pat→Prop) (P : Pat) : Prop :=
  ∃ U D, P=inflate U D ∧ Valid U ∧ Valid (base++D) ∧ Certifiable (base++D) ∧ 2<U.length ∧ 0<D.length ∧
    JointInput K (prefixFor U D) ∧ JointInput K (base++D)

/-- Generic combined levels: one can alternate new sums and new
omega-pointers arbitrarily, with the latest base clause as a parameter. -/
def InternalLevel (K : Pat→Prop) : ℕ→Pat→Prop
  | 0 => K
  | d+1 => fun P=>InternalLevel K d P ∨ InternalAt (InternalLevel K d) P ∨ InternalSum (InternalLevel K d) P

def internalSupply (g : Clause) : ℕ→Clause
  | 0 => g
  | d+1 => fun f P=>(internalSupply g d f P).orElse fun _=>
    firstSome (fun k=>(omegaInternal (compJ (internalSupply g d) f k) f P).orElse fun _=>
      firstSome (sumInternal (compJ (internalSupply g d) f k) f P) P.length) (f+1)

theorem internalSupply_sound {g : Clause} (sd : SoundOn Low g) : ∀ d,SoundOn Low (internalSupply g d)
  | 0 => sd
  | d+1 => by
    intro l h
    rename_i P f i
    unfold internalSupply at h
    rcases RoadCrossRoot.Compose.Tm.orElse_cases h with h|h
    · exact internalSupply_sound sd d l h
    · obtain ⟨k,h⟩ := firstSome_some h
      have r : ∀ {P i},Low P→compJ (internalSupply g d) f k P=some i→∃ x,HasRankRaw P x ∧ denotesE epsStep i x :=
        fun lp ep=>(compJ_sound low_closed (internalSupply_sound sd d) f k lp ep).2
      rcases RoadCrossRoot.Compose.Tm.orElse_cases h with h|h
      · exact omegaInternal_sound r l h
      · obtain ⟨c,h⟩ := firstSome_some h
        exact sumInternal_sound r l h

theorem internalSupply_settles {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) :
    ∀ d,SettlesOn (fun P=>Valid P ∧ Low P ∧ InternalLevel K d P) (internalSupply g d)
  | 0 => st
  | d+1 => by
    intro h
    rename_i P
    rcases h with ⟨v,l,h|h|h⟩
    · obtain ⟨N,a⟩ := internalSupply_settles sd st d ⟨v,l,h⟩
      exact ⟨N,fun f hf=>orElse_some' (a f hf)⟩
    · obtain ⟨D,rfl,v,w,wc,pos,p,q⟩ := h
      have lp := omega_parts_low_internal v (cert_sound v w) pos (fun cl=>cert_sound (completes_valid (canonical_path _) v) (wc cl)) l
      have sd' : SoundOn Low (internalSupply g d) := internalSupply_sound sd d
      have st' : SettlesOn (fun P=>Valid P ∧ Low P ∧ InternalLevel K d P) (internalSupply g d) := internalSupply_settles sd st d
      have p' := (low_leaves p lp.1).done low_closed sd' st' lp.1
      have q' : ¬DotCrossRootJunkWord.Clear (base++D)→Done (internalSupply g d) (canonical (base++D)) :=
        fun h=>(low_leaves (q h) (lp.2 h)).done low_closed sd' st' (lp.2 h)
      obtain ⟨k,N,h⟩ := omegaInternal_halts sd' v w pos l wc p' q'
      exact ⟨max k N,fun f hf=>orElse_some (firstSome_hits (c:=k)
        (orElse_some' (h f ((le_max_right ..).trans hf))) (by omega))⟩
    · obtain ⟨U,D,rfl,u,v,w,lo,pos,p,q⟩ := h
      have lp := sum_parts_low_internal u v (cert_sound v w) l
      have sd' : SoundOn Low (internalSupply g d) := internalSupply_sound sd d
      have st' : SettlesOn (fun P=>Valid P ∧ Low P ∧ InternalLevel K d P) (internalSupply g d) := internalSupply_settles sd st d
      have p' := (low_leaves p lp.1).done low_closed sd' st' lp.1
      have q' := (low_leaves q lp.2).done low_closed sd' st' lp.2
      obtain ⟨k,N,h⟩ := sumInternal_halts sd' u v w lo pos l p' q'
      have len : U.length<(inflate U D).length := by simp [inflate,Lift];omega
      exact ⟨max k N,fun f hf=>orElse_some (firstSome_hits (c:=k)
        (orElse_some (firstSome_hits (c:=U.length) (h f ((le_max_right ..).trans hf)) len)) (by omega))⟩

def nameInternalWith (g : Clause) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  firstSome (fun d=>nameJ (internalSupply g d) fuel P) (fuel+1)

theorem nameInternalWith_sound {g : Clause} (sd : SoundOn Low g) {fuel : ℕ} {P : Pat} {i : CutAddr}
    (l : Low P) (h : nameInternalWith g fuel P=some i) :
    Valid P ∧ ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  obtain ⟨d,h⟩ := firstSome_some h
  exact nameJ_sound low_closed (internalSupply_sound sd d) l h

theorem nameInternalWith_total {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) {d : ℕ} {P : Pat} {x : O}
    (h : JointInput (InternalLevel K d) P) (t : Target P x) :
    ∃ N,∀ f,N≤f→∃ i,nameInternalWith g f P=some i ∧ denotesE epsStep i x := by
  have l : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed (internalSupply_sound sd d) (internalSupply_settles sd st d) (low_leaves h l) l
  refine ⟨max N d,fun f hf=>?_⟩
  have h : (nameInternalWith g f P).isSome=true :=
    firstSome_hits (c:=d) (a f ((le_max_left ..).trans hf)) (by omega)
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_,y,r,di⟩ := nameInternalWith_sound sd l e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ di⟩

def compareInternalWith (g : Clause) (fuel : ℕ) (P Q : Pat) : Option Ordering :=
  (nameInternalWith g fuel P).bind fun i=>(nameInternalWith g fuel Q).map fun j=>cmpE epsStep i j

theorem compareInternalWith_sound {g : Clause} (sd : SoundOn Low g)
    {fuel : ℕ} {P Q : Pat} {o : Ordering} {x y : O}
    (t : Target P x) (u : Target Q y) (h : compareInternalWith g fuel P Q=some o) :
    o.Compares x y := by
  obtain ⟨i,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,e',rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,r,hr,d⟩ := nameInternalWith_sound sd ⟨x,t.2⟩ e
  obtain ⟨_,s,hs,d'⟩ := nameInternalWith_sound sd ⟨y,u.2⟩ e'
  rw [hasRankRaw_unique t.2.1 hr,hasRankRaw_unique u.2.1 hs]
  exact cmpE_spec epsilon_jump d d'

theorem compareInternalWith_total {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) {d e : ℕ} {P Q : Pat} {x y : O}
    (hp : JointInput (InternalLevel K d) P) (hq : JointInput (InternalLevel K e) Q)
    (tp : Target P x) (tq : Target Q y) :
    ∃ N,∀ f,N≤f→∃ o,compareInternalWith g f P Q=some o ∧ o.Compares x y := by
  obtain ⟨N,p⟩ := nameInternalWith_total sd st hp tp
  obtain ⟨M,q⟩ := nameInternalWith_total sd st hq tq
  refine ⟨max N M,fun f hf=>?_⟩
  obtain ⟨i,i',di⟩ := p f ((le_max_left ..).trans hf)
  obtain ⟨j,j',dj⟩ := q f ((le_max_right ..).trans hf)
  exact ⟨cmpE epsStep i j,by simp [compareInternalWith,i',j'],cmpE_spec epsilon_jump di dj⟩

#print axioms internalSupply_sound
#print axioms internalSupply_settles
#print axioms nameInternalWith_total
#print axioms compareInternalWith_total
#print axioms omegaInternal_sound
#print axioms sumInternal_sound
end LogicUnity.CrossRepo.DotCrossRootLowCutCompiler
