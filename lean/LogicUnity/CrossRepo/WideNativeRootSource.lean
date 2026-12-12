import LogicUnity.CrossRepo.WideNativeCompanionReplay
import LogicUnity.CrossRepo.WideNativePortTile

/-! The entry prefix identifies the actual native source
of the first header interpreter. Later archived producers
keep that same prefix and tag, including when the caller
is reentered from a bare-body read. -/
namespace LogicUnity.CrossRepo.WideNativeRootSource

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.WideReadChart WideArchiveStore WideNativeWarmReduce
open LogicUnity.CrossRepo.WideNativeArchiveWord WideNativeArchiveCarrier
open LogicUnity.CrossRepo.WideNativeCompanionExit
open LogicUnity.CrossRepo.WideNativePortWarmLanding (Landing)
open LogicUnity.CrossRepo.WideNativePortTile (header)
open LogicUnity.CrossRepo.WideHeaderTicket (Tag baseTag)
open LogicUnity.CrossRepo.WideEarlyBodyOrigin
open LogicUnity.CrossRepo.WideWarmSweepSource
open LogicUnity.CrossRepo.WideWarmExit (firstRow)

inductive Source : ℕ→Tag→Type
  | initial {P : Pat} {C : Chart P} {N : Native C.source C.u C.v C.parent} {i : Args}
      (R : Returned C N i) : Source (N.index/2) (baseTag (actualBase R))
  | carrier {r : ℕ} {C : Carrier (2*r+1)} {z : List ℕ}
      (W : Landing C z) (adj : C.port=C.v+1) : Source r (baseTag (header W adj))

def Source.prefix {r : ℕ} {tag : Tag} : Source r tag→Pat
  | .initial R => R.prefixRows
  | .carrier W _ => W.chart.older

def Source.word {r : ℕ} {tag : Tag} : Source r tag→List ℕ
  | @initial _ C N i _ => (actualTape C N i).tape
  | @carrier _ _ z _ _ => z

structure CertifiedSource (r : ℕ) (Q : Pat) (a c p : ℕ) (word : List ℕ) : Prop where
  body : BodySource Q.dropLast a
  early : r=0→EarlySource Q.dropLast a
  tile : ∃ s t tag imm,TileOrigin r Q.dropLast a 0 s t tag imm ∧
    Q=Q.dropLast++[firstRow s t a c] ∧ p<tag.stop ∧
    ∃ S : Source r tag,S.word=word ∧ S.prefix<+:imm

end LogicUnity.CrossRepo.WideNativeRootSource
