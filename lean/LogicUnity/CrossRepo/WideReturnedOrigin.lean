import LogicUnity.CrossRepo.WideCarriedBand
import LogicUnity.CrossRepo.WideRenewedBottom

/-! The seed installed by an actual warm return points
to the exact band at the preceding owner. -/
namespace LogicUnity.CrossRepo.WideReturnedOrigin

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideRenewedBottom WideCarriedBand WideRenewalCarry WideRenewalReplay
open LogicUnity.CrossRepo.WideWarmRun WideWarmExit WideWarmRibbon WideHeadCompletion WideWarmPair
open LogicUnity.CrossRepo.WideBareRibbon WideBareBandBuild WideBandOrigin WideXDrain
open LogicUnity.CrossRepo.WideHeadHistory WideNormalizationTrace WideCompletionWord

def returned {k : ℕ} {C : HeadSite k} (T : Returned C) {U : Pat}
    (B : Band U C.u C.v C.parent) (preserves : U<+:T.swept) (lo : 3<C.u)
    (gap : C.v+2<C.parent) : Origin T.band := by
  let Q := T.swept++evens [C.u,C.v,C.v+1] [C.v+2] T.newU T.newV
  have len : Q.length+1=T.newV+2 := by
    have h := T.sweptAt
    simp [Q,evens_length]
    omega
  have shape : T.window.older=Q++[evenHead [C.u,C.v,C.v+1] [C.v+2,C.parent] T.newU T.newV 2] := by
    have h := evens_extend_public [C.u,C.v,C.v+1] [C.v+2] C.parent T.newU T.newV
    change evens [C.u,C.v,C.v+1] [C.v+2,C.parent] T.newU T.newV=
      evens [C.u,C.v,C.v+1] [C.v+2] T.newU T.newV++
      [evenHead [C.u,C.v,C.v+1] [C.v+2,C.parent] T.newU T.newV 2] at h
    rw [T.ribbon,h,←List.append_assoc]
  have fields := payload_of_shape T.band len shape
  refine ⟨U,C.u,C.v,C.parent,lo,C.head_increases,gap,T.aboveParent,B,?_,?_⟩
  · rw [fields.1]
    exact preserves.trans (List.prefix_append ..)
  · rw [fields.2]
    rfl

theorem reopened_with_origin {u v : ℕ} {F : XFrame u v 0} {R : Carried F}
    (B : CarriedBand R) (z : ℕ) :
    ∃ (r : ℕ) (C : HeadSite R.words) (T : Returned C),
      R.words=2*r ∧ History T.window.older C.u C.v 1 ∧ base<+:T.window.older ∧
      T.packing.word=R.archiveWord ∧ T.newDepth=2 ∧ E F.pattern (z+1)=some C.pattern ∧
      Replay (7*r+9) C.pattern (mixedLimit T.prefixRows C.u C.v T.a T.c) ∧
      Nonempty (Origin T.band) := by
  obtain ⟨r,par⟩ := R.evenWords
  obtain ⟨C,O,words,depth,eu,ev,pref,_,es,first,arch,parent⟩ := Carried.reopen_with_archive R z
  obtain ⟨T,tw,td,run⟩ := Opening.full_sweep O par (eu.symm ▸ R.positive)
  let U := F.older++F.layout.blocks F.owner (2^(z+1)-1)
  have earlier : U<+:T.swept := arch.trans T.readOriginal
  have old : Band U C.u C.v C.parent := by
    rw [eu,ev,parent]
    exact append_layout F B.band (Carried.pack R) (Or.inl B.oldReader) (2^(z+1)-1)
  have lo : 3<C.u := eu.symm ▸ R.history.addresses.1
  have gap : C.v+2<C.parent := by
    rw [ev,parent]
    exact R.before.trans_le (by omega)
  have hist : History T.window.older C.u C.v 1 := by
    rw [eu,ev]
    exact R.history.extend (pref.trans T.retains)
  have oldBase := F.base_in_older.trans (pref.trans T.retains)
  have ep : T.window.older<+:T.prefixRows := ⟨T.window.window,T.window.shape.symm⟩
  obtain ⟨exit,_⟩ := (hist.extend ep).bottom_exit T.a T.c T.atC T.older
    T.increasing (oldBase.trans ep) T.stable
  have len : 2*R.words+1+(3*r+2)+(2*1+4)=7*r+9 := by omega
  exact ⟨r,C,T,par,hist,oldBase,tw.trans words,by rw [td,depth],es,
    len ▸ ((first.append run).append exit),⟨returned T old earlier lo gap⟩⟩

theorem drain_preserves_older {u v : ℕ} :
    ∀ (n : ℕ) (F : XFrame u v n) (x : WideSiblingDrain.Choices n),F.older<+:(xDrain n F x).older
  | 0,F,_ => ⟨[],by simp [xDrain]⟩
  | n+1,F,x => (List.prefix_append ..).trans (drain_preserves_older n (F.next x.1) x.2)

end LogicUnity.CrossRepo.WideReturnedOrigin

#print axioms LogicUnity.CrossRepo.WideReturnedOrigin.returned
#print axioms LogicUnity.CrossRepo.WideReturnedOrigin.reopened_with_origin
