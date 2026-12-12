import LogicUnity.CrossRepo.WideReturnedOrigin
import LogicUnity.CrossRepo.WideCarriedStore

/-! A real warm return installs a new seed pointing
to the complete earlier tape, not merely its cut. -/
namespace LogicUnity.CrossRepo.WideReturnedStore

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideArchiveStore WideReturnedOrigin WideCarriedStore WideCarriedBand
open LogicUnity.CrossRepo.WideRenewedBottom WideRenewalReplay WideRenewalCarry WideWarmRun
open LogicUnity.CrossRepo.WideWarmExit WideBareRibbon WideBandOrigin WideWarmRibbon WideWarmPair
open LogicUnity.CrossRepo.WideXDrain WideHeadHistory WideNormalizationTrace WideCompletionWord

theorem Returned.single {k : ℕ} {C : HeadSite k} (T : Returned C) : T.band.rows.length=1 := by
  let Q := T.swept++evens [C.u,C.v,C.v+1] [C.v+2] T.newU T.newV
  have len : Q.length+1=T.newV+2 := by
    have h := T.sweptAt
    simp [Q,WideHeadCompletion.evens_length]
    omega
  have shape : T.window.older=Q++[evenHead [C.u,C.v,C.v+1] [C.v+2,C.parent] T.newU T.newV 2] := by
    have h := evens_extend_public [C.u,C.v,C.v+1] [C.v+2] C.parent T.newU T.newV
    change evens [C.u,C.v,C.v+1] [C.v+2,C.parent] T.newU T.newV=
      evens [C.u,C.v,C.v+1] [C.v+2] T.newU T.newV++
      [evenHead [C.u,C.v,C.v+1] [C.v+2,C.parent] T.newU T.newV 2] at h
    rw [T.ribbon,h,←List.append_assoc]
  rw [(payload_of_shape T.band len shape).2,List.length_singleton]

def Returned.install {k : ℕ} {C : HeadSite k} (T : Returned C) {U : Pat} {d : ℕ}
    (D : Store k U C.u C.v C.parent d) (keep : U<+:T.swept) (lo : 3<C.u) (gap : C.v+2<C.parent) :
    Store k T.window.older T.newU T.newV T.a T.newDepth :=
  .seed T.band (returned T D.band keep lo gap) (Returned.single T) D

theorem reopened_with_store {u v : ℕ} {F : XFrame u v 0} {R : Carried F}
    (B : CarriedStore R) (z : ℕ) :
    ∃ (r : ℕ) (C : HeadSite R.words) (T : Returned C),
      R.words=2*r ∧ History T.window.older C.u C.v 1 ∧ base<+:T.window.older ∧
      T.packing.word=R.archiveWord ∧ T.newDepth=2 ∧ E F.pattern (z+1)=some C.pattern ∧
      Replay (7*r+9) C.pattern (mixedLimit T.prefixRows C.u C.v T.a T.c) ∧
      (∃ D : Store R.words T.window.older T.newU T.newV T.a T.newDepth,D.linked ∧ D.good) := by
  obtain ⟨r,par⟩ := R.evenWords
  obtain ⟨C,O,words,depth,eu,ev,pref,_,es,first,arch,parent⟩ := Carried.reopen_with_archive R z
  obtain ⟨T,tw,td,run⟩ := Opening.full_sweep O par (eu.symm ▸ R.positive)
  let U := F.older++F.layout.blocks F.owner (2^(z+1)-1)
  have keep : U<+:T.swept := arch.trans T.readOriginal
  have old : ∃ D : Store R.words U C.u C.v C.parent 1,D.good := by
    rw [eu,ev,parent]
    exact ⟨archiveBlocks F (Carried.pack R) B.store (Or.inl B.olderReader) (Or.inl rfl) (2^(z+1)-1),
      archive_good F (Carried.pack R) B.store (Or.inl B.olderReader) (Or.inl rfl) B.good B.linked
        (by change R.archiveWord++[0]≠[]; simp) (2^(z+1)-1)⟩
  obtain ⟨D,good⟩ := old
  have lo : 3<C.u := eu.symm ▸ R.history.addresses.1
  have gap : C.v+2<C.parent := by rw [ev,parent]; exact R.before.trans_le (by omega)
  have hist : History T.window.older C.u C.v 1 := by
    rw [eu,ev]
    exact R.history.extend (pref.trans T.retains)
  have oldBase := F.base_in_older.trans (pref.trans T.retains)
  have ep : T.window.older<+:T.prefixRows := ⟨T.window.window,T.window.shape.symm⟩
  obtain ⟨exit,_⟩ := (hist.extend ep).bottom_exit T.a T.c T.atC T.older
    T.increasing (oldBase.trans ep) T.stable
  have len : 2*R.words+1+(3*r+2)+(2*1+4)=7*r+9 := by omega
  exact ⟨r,C,T,par,hist,oldBase,tw.trans words,by rw [td,depth],es,
    len ▸ ((first.append run).append exit),⟨Returned.install T D keep lo gap,trivial,good⟩⟩

end LogicUnity.CrossRepo.WideReturnedStore

#print axioms LogicUnity.CrossRepo.WideReturnedStore.Returned.install
#print axioms LogicUnity.CrossRepo.WideReturnedStore.reopened_with_store
