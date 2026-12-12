import LogicUnity.CrossRepo.WideRenewedBottom
import LogicUnity.CrossRepo.WideHeadHistory

/-! Join the reuse of the earlier warm window to the exact
six-transient exit at its once-translated head. -/
namespace LogicUnity.CrossRepo.WideThirdNormalize

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideWarmRun WideWarmBottom WideWarmExit WideHeadHistory
open LogicUnity.CrossRepo.WideRenewalCarry WideRenewedBottom
open LogicUnity.CrossRepo.WideXDrain WideXEndpoints WideNormalizationTrace
open LogicUnity.CrossRepo.WideSiblingDrain (Choices)

theorem Carried.reopen_through_mixed {u v : ℕ} {F : XFrame u v 0}
    (R : Carried F) (z : ℕ) :
    ∃ (r : ℕ) (C : HeadSite R.words) (T : Returned C),
      R.words=2*r ∧ History T.window.older C.u C.v 1 ∧ base<+:T.window.older ∧
      T.window.window.length+3*R.words+6=F.window.length ∧ T.packing.word=R.archiveWord ∧
      T.newDepth=2 ∧ E F.pattern (z+1)=some C.pattern ∧
      Replay (7*r+9) C.pattern (mixedLimit T.prefixRows C.u C.v T.a T.c) ∧
      case (mixedLimit T.prefixRows C.u C.v T.a T.c)=.limit := by
  obtain ⟨r,C,T,words,eu,ev,pref,size,pack,depth,e,run⟩ := Carried.reopen_through_bottom R z
  have hist : History T.window.older C.u C.v 1 := by
    rw [eu,ev]
    exact R.history.extend pref
  have baseOld := F.base_in_older.trans pref
  have ep : T.window.older<+:T.prefixRows := ⟨T.window.window,T.window.shape.symm⟩
  obtain ⟨exit,lim⟩ := (hist.extend ep).bottom_exit T.a T.c T.atC T.older
    T.increasing (baseOld.trans ep) T.stable
  have full := run.append exit
  have len : 7*r+3+(2*1+4)=7*r+9 := by omega
  exact ⟨r,C,T,words,hist,baseOld,size,pack,depth,e,len ▸ full,lim⟩

theorem actual_third_normalization (m l : ℕ) (x : Choices (2^(l+1)))
    (j : ℕ) (y : Choices (2^(j+1)-1)) (z : ℕ) :
    ∃ (k r : ℕ) (C : HeadSite k) (T : Returned C),
      k=2*r ∧ History T.window.older C.u C.v 1 ∧ base<+:T.window.older ∧
      E (coldNext m l x j y) (z+1)=some C.pattern ∧
      Replay (7*r+9) C.pattern (mixedLimit T.prefixRows C.u C.v T.a T.c) ∧
      case (mixedLimit T.prefixRows C.u C.v T.a T.c)=.limit := by
  obtain ⟨u,v,F,eq,⟨R⟩⟩ := actual_cold_carries m l x j y
  obtain ⟨r,C,T,words,hist,b,_,_,_,e,run,lim⟩ := Carried.reopen_through_mixed R z
  exact ⟨R.words,r,C,T,words,hist,b,eq.symm ▸ e,run,lim⟩

end LogicUnity.CrossRepo.WideThirdNormalize

#print axioms LogicUnity.CrossRepo.WideThirdNormalize.Carried.reopen_through_mixed
#print axioms LogicUnity.CrossRepo.WideThirdNormalize.actual_third_normalization
