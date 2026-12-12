import LogicUnity.CrossRepo.WideActualHeaderRoot
import LogicUnity.CrossRepo.WideNativeLeadOrigin
import LogicUnity.CrossRepo.WideNativePortTailReplay

/-! Once a terminal caller is tied to its original native
source, its rank is exactly that of the original carrier
word in the new room. This works for both seed-native and
tail-native calls and makes the unproved comparison of
repeated carrier reentries explicit. -/
namespace LogicUnity.CrossRepo.WideNativeRootDecode

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideNativeWarmReduce WideReadChart WideArchiveStore
open LogicUnity.CrossRepo.WideNativeCompanionExit WideNativeCompanionReplay WideNativeCompanionSource
open LogicUnity.CrossRepo.WideNativeCarrierLink WideNativeArchiveCarrier WideNativeArchiveWord
open LogicUnity.CrossRepo.WideNativePortWarmLanding (Landing)
open LogicUnity.CrossRepo.WideNativePortTile (header header_tag)
open LogicUnity.CrossRepo.WideNativeCarrierTransfer (frame)
open LogicUnity.CrossRepo.WideNativePortTailReplay (rebased)
open LogicUnity.CrossRepo.WideHeaderTicket WideCallerBookFan
open LogicUnity.CrossRepo.WideHeaderRequest (hook)
open LogicUnity.CrossRepo.WideNormalizationTrace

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

theorem carrier_cast {n m : ℕ} (e : n=m) (C : Carrier n) :
    let D := (e ▸ C : Carrier m)
    D.pattern=C.pattern ∧ D.port=C.port ∧ D.before=C.before ∧ D.u=C.u ∧ D.v=C.v ∧ D.word=C.word := by
  subst m
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

structure Decoded {r : ℕ} {tag : Tag} {P : Pat} (S : Source r tag)
    (F : CallFrame (Book.root : Book r tag tag) P) where
  carrier : Carrier (2*r+1)
  adjacent : carrier.port=carrier.v+1
  word : carrier.word=S.word
  before : carrier.before=F.before
  first : carrier.u=F.a
  last : carrier.v=F.c
  replay : Replay (F.d+2) P carrier.pattern

theorem decode_original {r : ℕ} {tag : Tag} {P : Pat} (S : Source r tag)
    (F : CallFrame (Book.root : Book r tag tag) P) (keep : S.prefix<+:F.before) :
    Nonempty (Decoded S F) := by
  cases S with
  | @initial P₀ C N i R =>
    obtain ⟨A⟩ := source_exists C N i R keep
    have base := (returned_base R).trans keep
    have hi : C.site+2<F.a := by
      have up := F.above
      have e := congrArg Tag.v (actualBase_tag R)
      change (baseTag (actualBase R)).v=C.site at e
      omega
    let K := carrier A F.addr F.stable base F.history hi
    have count : N.index=2*(N.index/2)+1 := by
      obtain ⟨r,e⟩ := N.oddIndex
      rw [e]
      omega
    let D : Carrier (2*(N.index/2)+1) := count ▸ K
    obtain ⟨eq,port,pre,u,v,z⟩ := carrier_cast count K
    have a : D.port=D.v+1 := by change D.port=_; rw [port,v]; rfl
    have form : P=F.before++[hook C.anchor C.site ((cold C N i.1 i.2.1 i.2.2).owner+1) F.a F.c] := by
      have e := F.shape
      -- Substitute the concrete root tag without transporting F.
      have p := congrArg (fun T : Tag=>F.before++[hook T.u T.v T.stop F.a F.c]) (actualBase_tag R)
      exact e.trans p
    have go := (complete A F.addr F.history F.stable base).1
    rw [←carrier_pattern A F.addr F.stable base F.history hi] at go
    refine ⟨⟨D,a,z,pre,u,v,?_⟩⟩
    change Replay _ P D.pattern
    exact Eq.mp (congrArg (fun X=>Replay (F.d+2) P X) eq.symm)
      (Eq.mp (congrArg (fun X=>Replay (F.d+2) X K.pattern) form.symm) go)
  | @carrier r C z W adj =>
    have hi : C.u<F.a := by
      have p := F.above
      have a := C.u_v
      change C.v+2<F.a at p
      omega
    let N := rebased C z F.history F.addr F.stable (W.chart.base_in_older.trans keep) hi
    have form : P=F.before++[hook C.u C.v ((frame C z).owner+1) F.a F.c] := by
      have e := F.shape
      have p := congrArg (fun T : Tag=>F.before++[hook T.u T.v T.stop F.a F.c]) (header_tag W adj)
      exact e.trans p
    have run := WideNativePortTailReplay.replay W adj F.history F.addr F.stable keep hi
    have fix := Eq.mp (congrArg (fun X=>Replay (F.d+2) X N.pattern) form.symm) run
    exact ⟨⟨N,rfl,rfl,rfl,rfl,rfl,fix⟩⟩

end LogicUnity.CrossRepo.WideNativeRootDecode

#print axioms LogicUnity.CrossRepo.WideNativeRootDecode.decode_original
