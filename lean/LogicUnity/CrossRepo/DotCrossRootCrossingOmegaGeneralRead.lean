import LogicUnity.CrossRepo.DotCrossRootCrossingOmegaHighRead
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

/-- No Flat guard: the ranked branch computes its finite gain by
running only its isolated leaf/high body, never evaluating the
transfinite host itself. The optional fast flat clause remains an
optimization; this is the complete reader on this ranked shape. -/
def generalCloseName (rec : Pat→Option CutAddr) (f : ℕ) (P : Pat) : Option CutAddr :=
  let H := P.take (P.length-3)
  if patternSyntax H=true ∧ P=close H then
    (readNatRank f (base++shadowBody (canonical H))).bind fun k=>
      (rec (canonical H)).bind fun i=>addNote f i (NONote.ofNat k)
  else none

theorem generalCloseName_sound {rec : Pat→Option CutAddr}
    (rs : ∀ {P i},Low P→ rec P=some i→∃ x,HasRankRaw P x∧denotesE epsStep i x)
    {f : ℕ} {P : Pat} {i : CutAddr} (l : Low P) (e : generalCloseName rec f P=some i) :
    ∃ x,HasRankRaw P x∧denotesE epsStep i x := by
  unfold generalCloseName at e
  dsimp only at e
  split at e
  next ok =>
    obtain ⟨syn,ep⟩ := ok
    have v := valid_iff_syntax.mpr syn
    obtain ⟨x,hx,lx⟩ := l
    obtain ⟨b,k,hb,hr,eq⟩ := close_rank_data v (ep ▸ hx)
    obtain ⟨n,rn,e⟩ := Option.bind_eq_some_iff.mp e
    have hk := readNatRank_sound f rn
    obtain ⟨j,rj,e⟩ := Option.bind_eq_some_iff.mp e
    have lb : Low (canonical (P.take (P.length-3))) := ⟨b,hb,le_self_add.trans_lt (eq ▸ lx)⟩
    obtain ⟨y,hy,d⟩ := rs lb rj
    have di := addNote_sound d e
    rw [nat_repr,hasRankRaw_unique hy hb,hasRankRaw_unique hk hr,←eq] at di
    exact ⟨x,hx,di⟩
  next=>contradiction

theorem generalCloseName_settles {rec : ℕ→Pat→Option CutAddr} {H : Pat} (h : Valid H)
    {x : O} (r : HasRankRaw (close H) x) {i : CutAddr} {b : O}
    (s : Settles (fun f=>rec f (canonical H)) i) (d : denotesE epsStep i b)
    (hb : HasRankRaw (canonical H) b) :
    ∃ j,Settles (fun f=>generalCloseName (rec f) f (close H)) j ∧ denotesE epsStep j x := by
  obtain ⟨c,k,hc,hk,eq⟩ := close_rank_data h r
  rw [hasRankRaw_unique hc hb] at eq
  have v : Valid (base++shadowBody (canonical H)) :=
    shadowBase_eq (canonical H) ▸ shadow_valid (valid_iff_syntax.mpr (by decide)) (canon_valid h)
  obtain ⟨n,N,en,done⟩ := readNatRank_settles hk _ rfl v (shadowBody_high _)
  obtain ⟨j,t,e⟩ := addNote_settles d (NONote.ofNat n)
  obtain ⟨M,q⟩ := s.bind (q:=fun f i=>addNote f i (NONote.ofNat n)) t
  refine ⟨j,⟨max N M,fun f hf=>?_⟩,?_⟩
  · unfold generalCloseName
    dsimp only
    rw [close_take,if_pos ⟨valid_iff_syntax.mp h,rfl⟩,done f ((le_max_left ..).trans hf),Option.bind_some]
    exact q f ((le_max_right ..).trans hf)
  · rwa [nat_repr,←en,←eq] at e

#print axioms generalCloseName_sound
#print axioms generalCloseName_settles
end LogicUnity.CrossRepo.DotCrossRootCrossingOmegaCompiler
