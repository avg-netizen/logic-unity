import LogicUnity.CrossRepo.DotCrossRootTransfinitePacketRead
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

def PrePacketLevel (K : Pat→Prop) : ℕ→Pat→Prop
  | 0=>K
  | d+1=>fun P=>PrePacketLevel K d P ∨
    ∃ H A D t,Valid H ∧ PrefixBody A ∧ PrefixCert A ∧ CrossingPacket D t ∧
      P=packetOmega H (prePacket A D t) ∧
      JointInput (PrePacketLevel K d) (canonical H) ∧ JointInput (PrePacketLevel K d) (base++A)

def prePacketSupply (g : Clause) : ℕ→Clause
  | 0=>g
  | d+1=>fun f P=>(prePacketSupply g d f P).orElse fun _=>
    firstSome (fun k=>firstSome (prePacketNameAt (compJ (prePacketSupply g d) f k) f P) P.length) (f+1)

theorem prePacketSupply_sound {g : Clause} (sd : SoundOn Low g) : ∀ d,SoundOn Low (prePacketSupply g d)
  | 0=>sd
  | d+1=>by
    intro l h
    rename_i P f i
    unfold prePacketSupply at h
    rcases Tm.orElse_cases h with h|h
    · exact prePacketSupply_sound sd d l h
    · obtain ⟨k,h⟩ := firstSome_some h
      obtain ⟨c,h⟩ := firstSome_some h
      exact prePacketNameAt_sound (fun lp ep=>(compJ_sound low_closed (prePacketSupply_sound sd d) f k lp ep).2) l h

theorem prePacketSupply_settles {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) :
    ∀ d,SettlesOn (fun P=>Valid P ∧ Low P ∧ PrePacketLevel K d P) (prePacketSupply g d)
  | 0=>st
  | d+1=>by
    intro h
    rename_i P
    rcases h with ⟨v,l,h|h⟩
    · obtain ⟨N,a⟩ := prePacketSupply_settles sd st d ⟨v,l,h⟩
      exact ⟨N,fun f hf=>orElse_some' (a f hf)⟩
    · obtain ⟨H,A,D,t,u,a,c,p,rfl,j,k⟩ := h
      obtain ⟨x,hx,lx⟩ := l
      obtain ⟨b,α,hb,ha,eq⟩ := prePacketOmega_ranked_exact u a p hx
      have lb : Low (canonical H) := ⟨b,hb,le_self_add.trans_lt (eq ▸ lx)⟩
      have la : Low (base++A) := by
        have z : α≤max 1 α*ω := (le_max_right ..).trans (Ordinal.le_mul_left _ omega0_pos)
        exact ⟨α,ha,(z.trans le_add_self).trans_lt (eq ▸ lx)⟩
      have sd' : SoundOn Low (prePacketSupply g d) := prePacketSupply_sound sd d
      have st' : SettlesOn (fun P=>Valid P ∧ Low P ∧ PrePacketLevel K d P) (prePacketSupply g d) := prePacketSupply_settles sd st d
      have j' := (low_leaves j lb).done low_closed sd' st' lb
      have k' := (low_leaves k la).done low_closed sd' st' la
      obtain ⟨J,hJ⟩ := j'.settle low_closed sd' lb
      obtain ⟨L,hL⟩ := k'.settle low_closed sd' la
      let m := max J L
      obtain ⟨i,b,si,di⟩ := hJ m (le_max_left ..)
      obtain ⟨j,α,sj,dj⟩ := hL m (le_max_right ..)
      obtain ⟨k,⟨N,hN⟩,dk⟩ := prePacketNameAt_settles u a c p si sj di dj
      have len : A.length<(packetOmega H (prePacket A D t)).length := by simp [packetOmega,inflate,Lift,prePacket];omega
      refine ⟨max m N,fun f hf=>?_⟩
      have e := hN f ((le_max_right ..).trans hf)
      dsimp only at e
      have yes : (prePacketNameAt (compJ (prePacketSupply g d) f m) f (packetOmega H (prePacket A D t)) A.length).isSome=true := by
        rw [e];rfl
      have inner := firstSome_hits (f:=prePacketNameAt (compJ (prePacketSupply g d) f m) f (packetOmega H (prePacket A D t))) (c:=A.length) yes len
      have outer := firstSome_hits (f:=fun k=>firstSome (prePacketNameAt (compJ (prePacketSupply g d) f k) f (packetOmega H (prePacket A D t))) (packetOmega H (prePacket A D t)).length) (c:=m) inner (by have :=(le_max_left m N).trans hf;omega : m<f+1)
      exact orElse_some outer

def namePrePacketWith (g : Clause) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  firstSome (fun d=>nameJ (prePacketSupply g d) fuel P) (fuel+1)

theorem namePrePacketWith_sound {g : Clause} (sd : SoundOn Low g) {fuel : ℕ} {P : Pat} {i : CutAddr}
    (l : Low P) (h : namePrePacketWith g fuel P=some i) :
    Valid P ∧ ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  obtain ⟨d,h⟩ := firstSome_some h
  exact nameJ_sound low_closed (prePacketSupply_sound sd d) l h

theorem namePrePacketWith_total {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) {d : ℕ} {P : Pat} {x : O}
    (h : JointInput (PrePacketLevel K d) P) (t : Target P x) :
    ∃ N,∀ f,N≤f→∃ i,namePrePacketWith g f P=some i ∧ denotesE epsStep i x := by
  have l : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed (prePacketSupply_sound sd d) (prePacketSupply_settles sd st d) (low_leaves h l) l
  refine ⟨max N d,fun f hf=>?_⟩
  have h : (namePrePacketWith g f P).isSome=true :=
    firstSome_hits (c:=d) (a f ((le_max_left ..).trans hf)) (by omega)
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_,y,r,di⟩ := namePrePacketWith_sound sd l e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ di⟩

def comparePrePacketWith (g : Clause) (fuel : ℕ) (P Q : Pat) : Option Ordering :=
  (namePrePacketWith g fuel P).bind fun i=>(namePrePacketWith g fuel Q).map fun j=>cmpE epsStep i j

theorem comparePrePacketWith_sound {g : Clause} (sd : SoundOn Low g)
    {fuel : ℕ} {P Q : Pat} {o : Ordering} {x y : O}
    (t : Target P x) (u : Target Q y) (h : comparePrePacketWith g fuel P Q=some o) :
    o.Compares x y := by
  obtain ⟨i,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,e',rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,r,hr,d⟩ := namePrePacketWith_sound sd ⟨x,t.2⟩ e
  obtain ⟨_,s,hs,d'⟩ := namePrePacketWith_sound sd ⟨y,u.2⟩ e'
  rw [hasRankRaw_unique t.2.1 hr,hasRankRaw_unique u.2.1 hs]
  exact cmpE_spec epsilon_jump d d'

theorem comparePrePacketWith_total {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) {d e : ℕ} {P Q : Pat} {x y : O}
    (hp : JointInput (PrePacketLevel K d) P) (hq : JointInput (PrePacketLevel K e) Q)
    (tp : Target P x) (tq : Target Q y) :
    ∃ N,∀ f,N≤f→∃ o,comparePrePacketWith g f P Q=some o ∧ o.Compares x y := by
  obtain ⟨N,p⟩ := namePrePacketWith_total sd st hp tp
  obtain ⟨M,q⟩ := namePrePacketWith_total sd st hq tq
  refine ⟨max N M,fun f hf=>?_⟩
  obtain ⟨i,i',di⟩ := p f ((le_max_left ..).trans hf)
  obtain ⟨j,j',dj⟩ := q f ((le_max_right ..).trans hf)
  exact ⟨cmpE epsStep i j,by simp [comparePrePacketWith,i',j'],cmpE_spec epsilon_jump di dj⟩

#print axioms prePacketSupply_sound
#print axioms prePacketSupply_settles
#print axioms namePrePacketWith_total
#print axioms comparePrePacketWith_total
end LogicUnity.CrossRepo.DotCrossRootTransfinitePacket
