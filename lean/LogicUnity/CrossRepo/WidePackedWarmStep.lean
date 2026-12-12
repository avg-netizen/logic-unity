import LogicUnity.CrossRepo.WidePackedLocal
import LogicUnity.CrossRepo.WidePackedChildStep
import LogicUnity.CrossRepo.WideRenewedBottom

/-! Popping a literal terminal warm packet transports
every remaining packet and the isolated core. -/
namespace LogicUnity.CrossRepo.WidePackedWarmStep

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WidePackedLocal WidePackedWord WidePackedX WidePackedChildStep
open LogicUnity.CrossRepo.WideCoreDeletion WideHeadHistory WidePacketWord
open LogicUnity.CrossRepo.WideWarmRun WideRenewedWarm WideRenewalReplay WideRenewedBottom
open LogicUnity.CrossRepo.WideNormalizationTrace WideWarmExit WideCompletionWord WideLimitPair

theorem Opened.warm_launch {Q : Pat} {k depth : ℕ} {V : ColdWord Q k depth}
    (S : Opened V) (w : List ℕ) (eq : S.packed.word=w++[0]) :
    ∃ (C : HeadSite k) (O : Opening C),
      C.u=V.u ∧ C.v=V.v ∧ C.parent=S.owner ∧ O.depth=depth ∧ O.packed.word=w ∧ S.older<+:C.preRows ∧
      S.pattern=C.pattern ∧ Replay (2*k+1) C.pattern (C.final k) := by
  let a := S.owner
  let b := a+1+span k w
  let W := [core S.packed.head.p S.packed.head.q V.u V.v a]++rows V.u V.v a k (a+1) w
  let P := S.packetPrefix w
  have eqP : P=S.older++W := by
    dsimp only [P,Opened.packetPrefix,W,a]
    rw [List.append_assoc]
  have stOrder := S.packed.ordered
  rw [eq] at stOrder
  let K : Packed S.older W V.u V.v a k depth :=
    ⟨S.packed.history,S.packed.before,S.packed.head,w,(List.pairwise_append.mp stOrder).1,rfl⟩
  have atP : P.length+1=b := S.prefix_at w
  have small : V.v+2<a := K.before
  have vb : a<b := by dsimp [b]; omega
  have original : Stable (S.older++W) := Packed.stable_append K S.older_at S.stable
  have st : Stable P := eqP.symm ▸ original
  have pred : completionPredecessor P a=V.v+2 :=
    eqP.symm ▸ Packed.predecessor K S.older_at
  let C := initialAt P V.u V.v a b k atP K.history.addresses.2 small vb st pred
  let J := Packed.sourceRows K
  have present : J.slice.Present C.preRows := by
    change J.slice.Present (P++[hook V.u V.v a b])
    rw [eqP]
    exact Packed.source_present K S.older_at
  have pre : S.older<+:C.preRows := by
    change S.older<+:P++[hook V.u V.v a b]
    rw [eqP]
    exact (List.prefix_append ..).trans (List.prefix_append ..)
  let O : Opening C := ⟨J,present,rfl,rfl,depth,K.extend pre⟩
  have branch : S.pattern=C.pattern := by
    rw [S.packet_end w 0 eq]
    change P++packet V.u V.v a k b 0=_
    rw [initialAt_pattern]
    simp [packet,children]
  exact ⟨C,O,rfl,rfl,rfl,rfl,rfl,pre,branch,C.run k⟩

theorem Opened.warm_step {Q : Pat} {k depth : ℕ} {V : ColdWord Q k depth}
    (S : Opened V) (w : List ℕ) (r : ℕ) (count : k=2*r) (eq : S.packed.word=w++[0]) :
    ∃ (C : HeadSite k) (T : Returned C), History T.window.older C.u C.v depth ∧
      base<+:T.window.older ∧ T.newDepth=depth+1 ∧ T.packing.word=w ∧
      archiveWeight T.packing.word<archiveWeight S.packed.word ∧
      Replay (7*r+2*depth+7) S.pattern (mixedLimit T.prefixRows C.u C.v T.a T.c) ∧
      case (mixedLimit T.prefixRows C.u C.v T.a T.c)=.limit ∧
      C.u=V.u ∧ C.v=V.v ∧ C.parent=S.owner ∧ S.older<+:T.swept := by
  obtain ⟨C,O,hu,hv,hp,od,ow,pre,patternEq,early⟩ := Opened.warm_launch S w eq
  have pos : 0<C.u := by rw [hu]; have := S.packed.history.addresses.1; omega
  obtain ⟨T,word,td,sweep⟩ := Opening.full_sweep O count pos
  have oldP : base<+:T.window.older :=
    V.base_in_older.trans (S.earlier.trans (pre.trans T.retains))
  have hist : History T.window.older C.u C.v depth :=
    od ▸ O.packed.history.extend T.retains
  have ep : T.window.older<+:T.prefixRows := ⟨T.window.window,T.window.shape.symm⟩
  obtain ⟨exit,lim⟩ := (hist.extend ep).bottom_exit _ _ T.atC T.older T.increasing
    (oldP.trans ep) T.stable
  have replay := (early.append sweep).append exit
  have len : 2*k+1+(3*r+2)+(2*depth+4)=7*r+2*depth+7 := by omega
  have ww := word.trans ow
  exact ⟨C,T,hist,oldP,by rw [td,od],ww,by rw [ww,eq]; exact warm_word_descends w,
    patternEq.symm ▸ (len ▸ replay),lim,hu,hv,hp,pre.trans T.readOriginal⟩

end LogicUnity.CrossRepo.WidePackedWarmStep

#print axioms LogicUnity.CrossRepo.WidePackedWarmStep.Opened.warm_launch
#print axioms LogicUnity.CrossRepo.WidePackedWarmStep.Opened.warm_step
