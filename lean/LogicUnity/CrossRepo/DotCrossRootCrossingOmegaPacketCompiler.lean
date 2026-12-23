import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaPacketRead
set_option maxHeartbeats 1600000
set_option linter.unusedVariables false
namespace LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal RawRankCutCertificates
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Joint RoadCrossRoot.Walk RoadCrossRoot.Compose
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open OmegaLinedSeeds Trial
open DotCrossRootCrossingOmega DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

def PacketLevel (K : Pat→Prop) : ℕ→Pat→Prop
  | 0=>K
  | d+1=>fun P=>PacketLevel K d P ∨
    ∃ H D t,Valid H ∧ CrossingPacket D t ∧ P=packetOmega H (D++[t]) ∧
      JointInput (PacketLevel K d) (canonical H)

def packetSupply (g : Clause) : ℕ→Clause
  | 0=>g
  | d+1=>fun f P=>(packetSupply g d f P).orElse fun _=>
    firstSome (fun k=>packetName (compJ (packetSupply g d) f k) f P) (f+1)

theorem packetSupply_sound {g : Clause} (sd : SoundOn Low g) : ∀ d,SoundOn Low (packetSupply g d)
  | 0=>sd
  | d+1=>by
    intro l h
    rename_i P f i
    unfold packetSupply at h
    rcases Tm.orElse_cases h with h|h
    · exact packetSupply_sound sd d l h
    · obtain ⟨k,h⟩ := firstSome_some h
      exact packetName_sound (fun lp ep=>(compJ_sound low_closed (packetSupply_sound sd d) f k lp ep).2) l h

theorem packetSupply_settles {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) :
    ∀ d,SettlesOn (fun P=>Valid P ∧ Low P ∧ PacketLevel K d P) (packetSupply g d)
  | 0=>st
  | d+1=>by
    intro h
    rename_i P
    rcases h with ⟨v,l,h|h⟩
    · obtain ⟨N,a⟩ := packetSupply_settles sd st d ⟨v,l,h⟩
      exact ⟨N,fun f hf=>orElse_some' (a f hf)⟩
    · obtain ⟨H,D,t,u,p,rfl,j⟩ := h
      obtain ⟨x,hx,lx⟩ := l
      obtain ⟨b,hb,eq⟩ := packetOmega_ranked_exact u p hx
      have lp : Low (canonical H) := ⟨b,hb,le_self_add.trans_lt (eq ▸ lx)⟩
      have sd' : SoundOn Low (packetSupply g d) := packetSupply_sound sd d
      have st' : SettlesOn (fun P=>Valid P ∧ Low P ∧ PacketLevel K d P) (packetSupply g d) := packetSupply_settles sd st d
      have p' := (low_leaves j lp).done low_closed sd' st' lp
      obtain ⟨k,hk⟩ := p'.settle low_closed sd' lp
      obtain ⟨i,x,si,di⟩ := hk k le_rfl
      obtain ⟨j,⟨N,hN⟩,dj⟩ := packetName_settles u p si di
      refine ⟨max k N,fun f hf=>orElse_some (firstSome_hits (c:=k) ?_ (by omega))⟩
      have e := hN f ((le_max_right ..).trans hf)
      dsimp only at e
      rw [e];rfl

def namePacketWith (g : Clause) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  firstSome (fun d=>nameJ (packetSupply g d) fuel P) (fuel+1)

theorem namePacketWith_sound {g : Clause} (sd : SoundOn Low g) {fuel : ℕ} {P : Pat} {i : CutAddr}
    (l : Low P) (h : namePacketWith g fuel P=some i) :
    Valid P ∧ ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  obtain ⟨d,h⟩ := firstSome_some h
  exact nameJ_sound low_closed (packetSupply_sound sd d) l h

theorem namePacketWith_total {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) {d : ℕ} {P : Pat} {x : O}
    (h : JointInput (PacketLevel K d) P) (t : Target P x) :
    ∃ N,∀ f,N≤f→∃ i,namePacketWith g f P=some i ∧ denotesE epsStep i x := by
  have l : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed (packetSupply_sound sd d) (packetSupply_settles sd st d) (low_leaves h l) l
  refine ⟨max N d,fun f hf=>?_⟩
  have h : (namePacketWith g f P).isSome=true :=
    firstSome_hits (c:=d) (a f ((le_max_left ..).trans hf)) (by omega)
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_,y,r,di⟩ := namePacketWith_sound sd l e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ di⟩

def comparePacketWith (g : Clause) (fuel : ℕ) (P Q : Pat) : Option Ordering :=
  (namePacketWith g fuel P).bind fun i=>(namePacketWith g fuel Q).map fun j=>cmpE epsStep i j

theorem comparePacketWith_sound {g : Clause} (sd : SoundOn Low g)
    {fuel : ℕ} {P Q : Pat} {o : Ordering} {x y : O}
    (t : Target P x) (u : Target Q y) (h : comparePacketWith g fuel P Q=some o) :
    o.Compares x y := by
  obtain ⟨i,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,e',rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,r,hr,d⟩ := namePacketWith_sound sd ⟨x,t.2⟩ e
  obtain ⟨_,s,hs,d'⟩ := namePacketWith_sound sd ⟨y,u.2⟩ e'
  rw [hasRankRaw_unique t.2.1 hr,hasRankRaw_unique u.2.1 hs]
  exact cmpE_spec epsilon_jump d d'

theorem comparePacketWith_total {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) {d e : ℕ} {P Q : Pat} {x y : O}
    (hp : JointInput (PacketLevel K d) P) (hq : JointInput (PacketLevel K e) Q)
    (tp : Target P x) (tq : Target Q y) :
    ∃ N,∀ f,N≤f→∃ o,comparePacketWith g f P Q=some o ∧ o.Compares x y := by
  obtain ⟨N,p⟩ := namePacketWith_total sd st hp tp
  obtain ⟨M,q⟩ := namePacketWith_total sd st hq tq
  refine ⟨max N M,fun f hf=>?_⟩
  obtain ⟨i,i',di⟩ := p f ((le_max_left ..).trans hf)
  obtain ⟨j,j',dj⟩ := q f ((le_max_right ..).trans hf)
  exact ⟨cmpE epsStep i j,by simp [comparePacketWith,i',j'],cmpE_spec epsilon_jump di dj⟩

#print axioms namePacketWith_total
#print axioms comparePacketWith_sound
#print axioms comparePacketWith_total
end LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler
