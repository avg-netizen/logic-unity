import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaPacketIter
import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler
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

def highTest (r : Row) : Bool := r.all (fun x=>decide (3≤x))
theorem highTest_iff {r : Row} : highTest r=true ↔ High r := by
  simp [highTest,High,List.all_eq_true]

def leafHighTest (r : Row×ℕ) : Bool :=
  highTest r.1 || (r.1.take 3 == [0,1,2] && r.1.length==5 && r.2==2 && highTest (r.1.drop 3))
theorem leafHighTest_iff {r : Row×ℕ} : leafHighTest r=true ↔ LeafHigh r := by
  constructor
  · intro h
    rw [leafHighTest,Bool.or_eq_true] at h
    rcases h with h|h
    · exact .high (highTest_iff.mp h)
    · simp only [Bool.and_eq_true,beq_iff_eq] at h
      rcases h with ⟨⟨⟨tk,len⟩,l⟩,hi⟩
      obtain ⟨s,j⟩ := r
      change j=2 at l
      subst j
      have e : s=[0,1,2]++s.drop 3 := by
        rw [←tk,List.take_append_drop]
      have n : (s.drop 3).length=2 := by simp [List.length_drop,len]
      exact (show (s,2)=([0,1,2]++s.drop 3,2) from congrArg (·,2) e).symm ▸
        LeafHigh.leaf n (highTest_iff.mp hi)
  · intro h
    cases h with
    | high hi => simp [leafHighTest,highTest_iff.mpr hi]
    | @leaf z len hi =>
      rw [leafHighTest,Bool.or_eq_true]
      right
      simp only [Bool.and_eq_true,beq_iff_eq]
      refine ⟨⟨⟨by simp,by simp [len]⟩,trivial⟩,?_⟩
      change highTest z=true
      exact highTest_iff.mpr hi

def zeroImageTest (t : Row×ℕ) : Bool :=
  match apEntry t.1 t.2 0 with
  | none=>false
  | some y=>decide (3≤y)
theorem zeroImageTest_iff {t : Row×ℕ} :
    zeroImageTest t=true ↔ ∃ y,3≤y ∧ apEntry t.1 t.2 0=some y := by
  unfold zeroImageTest
  cases e : apEntry t.1 t.2 0 <;> simp

def packetTest (D : Pat) (t : Row×ℕ) : Bool :=
  patternSyntax (base++D++[t]) && stableOK (base++D++[t]) &&
  D.all leafHighTest && (D.head? == some (nodeRow 0 3)) &&
  decide (0<cutLo t ∧ cutLo t<3) && zeroImageTest t && (Raw.case (base++D++[t])==.M)

theorem packetTest_sound {D : Pat} {t : Row×ℕ} (h : packetTest D t=true) : CrossingPacket D t := by
  simp only [packetTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨syn,st⟩,lo⟩,hd⟩,cut⟩,ze⟩,cl⟩ := h
  have v := valid_iff_syntax.mpr syn
  refine ⟨v,(stableOK_iff v).mp st,fun r m=>leafHighTest_iff.mp (lo r m),?_,cut.1,cut.2,zeroImageTest_iff.mp ze,cl⟩
  cases D with
  | nil=>contradiction
  | cons r D=>
    simp at hd
    subst r
    exact ⟨D,rfl⟩
theorem packetTest_complete {D : Pat} {t : Row×ℕ} (p : CrossingPacket D t) : packetTest D t=true := by
  simp only [packetTest,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨valid_iff_syntax.mp p.valid,(stableOK_iff p.valid).mpr p.stable⟩,
    fun r m=>leafHighTest_iff.mpr (p.tail r m)⟩,?_⟩,⟨p.positive,p.low⟩⟩,
      zeroImageTest_iff.mpr p.sendsZero⟩,p.isM⟩
  obtain ⟨E,e⟩ := p.first
  rw [←e]
  rfl

/-- Raw reader of the packet boundary, including arbitrary valid
unstable hosts. There is no search through E child names. -/
def packetRead (P : Pat) : Option Pat :=
  let U := P.dropLast
  let a := fromEnd (P.getLastD ([],0)).1 3
  let H := U.take (a-1)
  let B := unLift (H.length-2) (U.drop H.length)
  let D := B.dropLast
  let t := B.getLastD ([],0)
  if patternSyntax H=true ∧ packetTest D t=true ∧ P=packetOmega H (D++[t]) then some H else none

theorem packetRead_sound {P H : Pat} (e : packetRead P=some H) :
    Valid H ∧ ∃ D t,CrossingPacket D t ∧ P=packetOmega H (D++[t]) := by
  unfold packetRead at e
  dsimp only at e
  split at e
  next ok =>
    obtain rfl := Option.some.inj e
    exact ⟨valid_iff_syntax.mpr ok.1,_,_,packetTest_sound ok.2.1,ok.2.2⟩
  next=>contradiction

theorem packetRead_complete {H D : Pat} {t : Row×ℕ} (h : Valid H) (p : CrossingPacket D t) :
    packetRead (packetOmega H (D++[t]))=some H := by
  unfold packetRead
  dsimp only
  have e : (packetOmega H (D++[t])).dropLast=inflate H (D++[t]) := by simp [packetOmega]
  have a : fromEnd ((packetOmega H (D++[t])).getLastD ([],0)).1 3=off H := by
    rw [packetOmega,List.getLastD_concat]
    simp [nodeRow,fromEnd,show off H≠0 by unfold off;omega]
  rw [e,a,show off H-1=H.length by simp [off]]
  have b : (inflate H (D++[t])).take H.length=H := by simp [inflate]
  rw [b,show (inflate H (D++[t])).drop H.length=Lift (H.length-2) (D++[t]) by simp [inflate],unLift_lift,
    List.dropLast_concat,List.getLastD_concat,if_pos ⟨valid_iff_syntax.mp h,packetTest_complete p,rfl⟩]

def packetName (rec : Pat→Option CutAddr) (f : ℕ) (P : Pat) : Option CutAddr :=
  (packetRead P).bind fun H=>(rec (canonical H)).bind fun i=>addNote f i omegaNote

theorem packetName_sound {rec : Pat→Option CutAddr}
    (rs : ∀ {P i},Low P→ rec P=some i→∃ x,HasRankRaw P x ∧ denotesE epsStep i x)
    {P : Pat} {f : ℕ} {i : CutAddr} (l : Low P) (e : packetName rec f P=some i) :
    ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  obtain ⟨H,eh,r⟩ := Option.bind_eq_some_iff.mp e
  obtain ⟨v,D,t,p,ep⟩ := packetRead_sound eh
  obtain ⟨x,hx,lx⟩ := l
  obtain ⟨b,hb,eq⟩ := packetOmega_ranked_exact v p (ep ▸ hx)
  obtain ⟨j,ej,r⟩ := Option.bind_eq_some_iff.mp r
  have lb : Low (canonical H) := ⟨b,hb,le_self_add.trans_lt (eq ▸ lx)⟩
  obtain ⟨y,hy,d⟩ := rs lb ej
  have di := addNote_sound d r
  rw [omega_repr,hasRankRaw_unique hy hb,←eq] at di
  exact ⟨x,hx,di⟩

theorem packetName_settles {rec : ℕ→Pat→Option CutAddr} {H D : Pat} {t : Row×ℕ}
    (h : Valid H) (p : CrossingPacket D t) {i : CutAddr} {x : O}
    (s : Settles (fun f=>rec f (canonical H)) i) (d : denotesE epsStep i x) :
    ∃ j,Settles (fun f=>packetName (rec f) f (packetOmega H (D++[t]))) j ∧ denotesE epsStep j (x+ω) := by
  obtain ⟨j,t,e⟩ := addNote_settles d omegaNote
  obtain ⟨N,q⟩ := s.bind (q:=fun f i=>addNote f i omegaNote) t
  refine ⟨j,⟨N,fun f hf=>?_⟩,?_⟩
  · unfold packetName
    dsimp only
    rw [packetRead_complete h p,Option.bind_some]
    exact q f hf
  · rwa [omega_repr] at e

#print axioms packetTest_sound
#print axioms packetTest_complete
#print axioms packetRead_sound
#print axioms packetRead_complete
#print axioms packetName_sound
#print axioms packetName_settles
end LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler
