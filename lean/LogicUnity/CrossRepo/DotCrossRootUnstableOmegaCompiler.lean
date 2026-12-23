import LogicUnity.CrossRepo.DotCrossRootUnstableOmegaSimple
import LogicUnity.CrossRepo.RoadCrossRootGenJoint
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootUnstableOmegaCompiler
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose RoadCrossRoot.Joint
open OmegaLinedSeeds Trial
open DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaGain DotCrossRootUnstableOmegaRepeat
open DotCrossRootUnstableOmegaSimple DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem omega_parts_low {D : Pat} (v : Valid (base++D)) (iso : Isolated D) (pos : 0<D.length)
    (l : Low (omegaPointer D)) :
    Low (base++D) ∧ (¬Clear (base++D)→Low (canonical (base++D))) := by
  obtain ⟨x,h,l⟩ := l
  by_cases cl : Clear (base++D)
  · obtain ⟨r,hr⟩ := erase_ranked_any v v iso (two_ranked v pos ⟨x,h⟩)
    have eq := hasRankRaw_unique h (omega_clear_rank v iso pos cl hr)
    exact ⟨⟨r,hr,(Ordinal.le_mul_left _ omega0_pos).trans_lt (eq ▸ l)⟩,fun p=>(p cl).elim⟩
  · obtain ⟨r,c,hr,hc,eq⟩ := omega_not_clear_parts v iso pos cl h
    rw [eq] at l
    exact ⟨⟨r,hr,(le_max_right ..).trans_lt l⟩,fun _=>⟨c,hc,
      ((Ordinal.le_mul_left _ omega0_pos).trans (le_max_left ..)).trans_lt l⟩⟩

/-- Read the isolated omega body, then (only when it contains an
unavoidable M) also read its canonical completion. -/
def omegaNew (rec : Pat→Option CutAddr) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  let D := P.dropLast.drop 2
  if patternSyntax P=true ∧ P=omegaPointer D ∧ isolatedOK D=true ∧ 0<D.length then
    (rec (base++D)).bind fun i=>
      if noMOK (base++D) then timesOmegaR epsStep fuel i
      else (rec (canonical (base++D))).bind fun j=>
        (timesOmegaR epsStep fuel j).map fun k=>if ltE epsStep i k then k else i
  else none

theorem omegaNew_sound {rec : Pat→Option CutAddr}
    (rs : ∀ {P i}, Low P → rec P=some i → ∃ x,HasRankRaw P x ∧ denotesE epsStep i x)
    {fuel : ℕ} {P : Pat} {i : CutAddr} (l : Low P) (h : omegaNew rec fuel P=some i) :
    ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  unfold omegaNew at h
  dsimp only at h
  split at h
  swap; · contradiction
  next ok =>
    obtain ⟨syn,e,isol,pos⟩ := ok
    let D := P.dropLast.drop 2
    have vP := valid_iff_syntax.mpr syn
    have v := (omega_body (e ▸ vP)).1
    have iso := isolatedOK_iff.mp isol
    have l' := omega_parts_low v iso pos (e ▸ l)
    obtain ⟨j,ej,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,hr,d⟩ := rs l'.1 ej
    split at h
    next clear =>
      have cl := (noMOK_iff _ v).mp clear
      exact ⟨_,e.symm ▸ omega_clear_rank v iso pos cl hr,timesOmegaR_sound epsilon_jump d h⟩
    next bad =>
      have cl : ¬Clear (base++D) := fun q=>bad ((noMOK_iff _ v).mpr q)
      obtain ⟨j',ej',h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c,hc,d'⟩ := rs (l'.2 cl) ej'
      obtain ⟨k,ek,ei⟩ := Option.map_eq_some_iff.mp h
      have dk := timesOmegaR_sound epsilon_jump d' ek
      have br : HasRankRaw P (max (c*ω) r) := e.symm ▸ omega_not_clear_rank v iso pos cl hr hc
      split at ei
      next yes =>
        obtain rfl := ei
        have q := (comparisonE epsilon_jump d dk).mp yes
        rw [max_eq_left q.le] at br
        exact ⟨_,br,dk⟩
      next no =>
        obtain rfl := ei
        have q : c*ω≤r := le_of_not_gt fun t=>no ((comparisonE epsilon_jump d dk).mpr t)
        rw [max_eq_right q] at br
        exact ⟨_,br,d⟩

/-- One more recursive layer adds all isolated omega pointers whose
ordinary body and, where necessary, canonical body are handled by
the previous joint closure. -/
def NewAt (K : Pat→Prop) (P : Pat) : Prop :=
  ∃ D, P=omegaPointer D ∧ Valid (base++D) ∧ Isolated D ∧ 0<D.length ∧
    JointInput K (base++D) ∧ (¬Clear (base++D)→JointInput K (canonical (base++D)))

def Level : ℕ→Pat→Prop
  | 0 => WideG
  | d+1 => fun P=>Level d P ∨ NewAt (Level d) P

def supply : ℕ→Clause
  | 0 => allC
  | d+1 => fun fuel P=>(supply d fuel P).orElse fun _=>
    firstSome (fun k=>omegaNew (compJ (supply d) fuel k) fuel P) (fuel+1)

theorem supply_sound : ∀ d,SoundOn Low (supply d)
  | 0 => allC_sound
  | d+1 => by
    intro l h
    rename_i P f i
    unfold supply at h
    rcases RoadCrossRoot.Compose.Tm.orElse_cases h with h|h
    · exact supply_sound d l h
    · obtain ⟨k,h⟩ := firstSome_some h
      exact omegaNew_sound (fun l h=>(compJ_sound low_closed (supply_sound d) f k l h).2) l h

theorem omegaNew_halts {g : Clause} (sd : SoundOn Low g) {D : Pat} (v : Valid (base++D))
    (iso : Isolated D) (pos : 0<D.length) (l : Low (omegaPointer D))
    (ordinary : Done g (base++D)) (norm : ¬Clear (base++D)→Done g (canonical (base++D))) :
    ∃ k N,∀ f,N≤f→(omegaNew (compJ g f k) f (omegaPointer D)).isSome=true := by
  have lp := omega_parts_low v iso pos l
  obtain ⟨K,s⟩ := ordinary.settle low_closed sd lp.1
  have e : (omegaPointer D).dropLast.drop 2=D := by unfold omegaPointer;rw [List.dropLast_concat];rfl
  have syn := valid_iff_syntax.mp (omega_valid v pos)
  by_cases cl : Clear (base++D)
  · obtain ⟨i,r,si,di⟩ := s K le_rfl
    obtain ⟨j,sj,dj⟩ := timesOmegaR_settles epsilon_jump di
    obtain ⟨N,done⟩ := si.bind sj
    refine ⟨K,N,fun f hf=>?_⟩
    unfold omegaNew
    dsimp only
    rw [e,if_pos ⟨syn,rfl,isolatedOK_iff.mpr iso,pos⟩]
    simp only [(noMOK_iff _ v).mpr cl,if_true]
    have w := done f hf
    dsimp only at w
    rw [w];rfl
  · obtain ⟨L,t⟩ := (norm cl).settle low_closed sd (lp.2 cl)
    let k := max K L
    obtain ⟨i,r,si,di⟩ := s k (le_max_left ..)
    obtain ⟨j,c,sj,dj⟩ := t k (le_max_right ..)
    obtain ⟨m,sm,dm⟩ := timesOmegaR_settles epsilon_jump dj
    have sm' : Settles (fun f=>(timesOmegaR epsStep f j).map fun k=>if ltE epsStep i k then k else i) (if ltE epsStep i m then m else i) := by
      obtain ⟨M,hm⟩ := sm
      exact ⟨M,fun f hf=>by
        have e : timesOmegaR epsStep f j=some m := hm f hf
        simp only [e,Option.map_some]⟩
    obtain ⟨N,done⟩ := si.bind (q:=fun f i=>(compJ g f k (canonical (base++D))).bind fun j=>
      (timesOmegaR epsStep f j).map fun k=>if ltE epsStep i k then k else i)
      (sj.bind (q:=fun f j=>(timesOmegaR epsStep f j).map fun k=>if ltE epsStep i k then k else i)
        sm')
    refine ⟨k,N,fun f hf=>?_⟩
    have no : noMOK (base++D)=false := Bool.eq_false_iff.mpr (fun q=>cl ((noMOK_iff _ v).mp q))
    unfold omegaNew
    dsimp only
    rw [e,if_pos ⟨syn,rfl,isolatedOK_iff.mpr iso,pos⟩]
    simp only [no,Bool.false_eq_true,if_false]
    have w := done f hf
    dsimp only at w
    rw [w];rfl

theorem supply_settles : ∀ d,SettlesOn (fun P=>Valid P ∧ Low P ∧ Level d P) (supply d)
  | 0 => allC_settles
  | d+1 => by
    intro h
    rename_i P
    rcases h with ⟨v,l,h|h⟩
    · obtain ⟨N,a⟩ := supply_settles d ⟨v,l,h⟩
      exact ⟨N,fun f hf=>orElse_some' (a f hf)⟩
    · obtain ⟨D,rfl,v,iso,pos,b,c⟩ := h
      have lp := omega_parts_low v iso pos l
      have sd : SoundOn Low (supply d) := supply_sound d
      have st : SettlesOn (fun P=>Valid P ∧ Low P ∧ Level d P) (supply d) := supply_settles d
      have b' := (low_leaves b lp.1).done low_closed sd st lp.1
      have c' : ¬Clear (base++D)→Done (supply d) (canonical (base++D)) :=
        fun h=>(low_leaves (c h) (lp.2 h)).done low_closed sd st (lp.2 h)
      obtain ⟨k,N,h⟩ := omegaNew_halts sd v iso pos l b' c'
      refine ⟨max k N,fun f hf=>orElse_some (firstSome_hits (c:=k) ?_ (by omega))⟩
      exact h f ((le_max_right ..).trans hf)

def nameUnstable (fuel : ℕ) (P : Pat) : Option CutAddr :=
  firstSome (fun d=>nameJ (supply d) fuel P) (fuel+1)

theorem nameUnstable_sound {fuel : ℕ} {P : Pat} {i : CutAddr}
    (l : Low P) (h : nameUnstable fuel P=some i) :
    Valid P ∧ ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  obtain ⟨d,h⟩ := firstSome_some h
  exact nameJ_sound low_closed (supply_sound d) l h

theorem nameUnstable_total {d : ℕ} {P : Pat} {x : O}
    (h : JointInput (Level d) P) (t : Target P x) :
    ∃ N,∀ f,N≤f→∃ i,nameUnstable f P=some i ∧ denotesE epsStep i x := by
  have low : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed (supply_sound d) (supply_settles d)
    (low_leaves h low) low
  refine ⟨max N d,fun f hf=>?_⟩
  have s : (nameUnstable f P).isSome=true := by
    exact firstSome_hits (c:=d) (a f ((le_max_left ..).trans hf)) (by omega)
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp s
  obtain ⟨_,y,r,di⟩ := nameUnstable_sound low e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ di⟩

#print axioms omegaNew_sound
#print axioms supply_sound
#print axioms supply_settles
#print axioms nameUnstable_total
end LogicUnity.CrossRepo.DotCrossRootUnstableOmegaCompiler
