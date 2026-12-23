import LogicUnity.CrossRepo.DotCrossRootWideSeamRepeat
import LogicUnity.CrossRepo.RoadCrossRootGenJoint
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootWideSeam
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawOrderedCopy
open scoped Ordinal

def wideRowOK (r : Row×ℕ) : Bool :=
  decide (3≤cutLo r ∧ 3≤r.1.getD r.2 0 ∧ r.1.headD 0≠2) ||
  (decide (r=nodeRow 0 (fromEnd r.1 2)) ||
    decide (3≤fromEnd r.1 3 ∧ r=nodeRow (fromEnd r.1 3) (fromEnd r.1 2)))

def wideOK (D : Pat) : Bool := D.all wideRowOK

theorem wideRowOK_iff {i : ℕ} {r : Row×ℕ} (v : RowAt i r) (lo : 3 ≤ i) :
    wideRowOK r=true ↔ WideRow r := by
  unfold wideRowOK
  simp only [Bool.or_eq_true,decide_eq_true_eq,v.own]
  constructor
  · rintro (⟨c,m,h⟩|e|⟨p,e⟩)
    · exact .active ⟨c,m,h⟩
    · rw [e]
      exact .root (z:=[i,i+1]) rfl (by intro a h;simp at h;omega)
    · let a := fromEnd r.1 3
      have h : 3≤a := p
      rw [e]
      have k : WideRow ([0,1,2]++[a,i,i+1],3) := .node (z:=[a,i,i+1]) rfl (by intro b m;simp at m;omega)
      simpa [nodeRow,show a≠0 by omega,a] using k
  · intro h
    rcases wide_view v h with a|e|⟨p,h,lt,e⟩
    · exact .inl ⟨a.cut,a.image,a.head⟩
    · exact .inr (.inl e)
    · have e' : fromEnd r.1 3=p := by rw [e];simp [nodeRow,fromEnd,show p≠0 by omega]
      exact .inr (.inr ⟨e'.symm ▸ h,by rwa [e']⟩)

theorem wideOK_iff {D : Pat} (v : Valid (base++D)) : wideOK D=true↔WideBody D := by
  rw [wideOK,List.all_eq_true]
  have row (r) (h : r∈D) : ∃ i,3 ≤ i ∧ RowAt i r := by
    obtain ⟨j,jf,e⟩ := List.getElem_of_mem h
    have t := v.rows (base.length+j) (by simp [jf])
    simp only [List.getElem_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,e] at t
    exact ⟨_,by change 3≤base.length+j+1;simp [base],t⟩
  constructor
  · intro h r m
    obtain ⟨i,lo,u⟩ := row r m
    exact (wideRowOK_iff u lo).mp (h r m)
  · intro h r m
    obtain ⟨i,lo,u⟩ := row r m
    exact (wideRowOK_iff u lo).mpr (h r m)

#print axioms wideOK_iff
end LogicUnity.CrossRepo.DotCrossRootWideSeam

namespace LogicUnity.CrossRepo.DotCrossRootWideSeamCompiler
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose RoadCrossRoot.Joint
open OmegaLinedSeeds Trial
open DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaGain DotCrossRootUnstableOmegaRepeat
open DotCrossRootWideSeam DotCrossRootUnstableOmegaSimple DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem omega_parts_low {D : Pat} (v : Valid (base++D)) (iso : WideBody D) (pos : 0<D.length)
    (l : Low (omegaPointer D)) :
    Low (base++D) ∧ (¬Clear (base++D)→Low (canonical (base++D))) := by
  obtain ⟨x,h,l⟩ := l
  by_cases cl : Clear (base++D)
  · obtain ⟨r,hr⟩ := erase_wide v v iso (two_ranked v pos ⟨x,h⟩)
    have eq := hasRankRaw_unique h (omega_clear_wide v iso pos cl hr)
    exact ⟨⟨r,hr,(Ordinal.le_mul_left _ omega0_pos).trans_lt (eq ▸ l)⟩,fun p=>(p cl).elim⟩
  · obtain ⟨r,c,hr,hc,eq⟩ := omega_wide_parts v iso pos cl h
    rw [eq] at l
    exact ⟨⟨r,hr,(le_max_right ..).trans_lt l⟩,fun _=>⟨c,hc,
      ((Ordinal.le_mul_left _ omega0_pos).trans (le_max_left ..)).trans_lt l⟩⟩

/-- Read the isolated omega body, then (only when it contains an
unavoidable M) also read its canonical completion. -/
def omegaNew (rec : Pat→Option CutAddr) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  let D := P.dropLast.drop 2
  if patternSyntax P=true ∧ P=omegaPointer D ∧ wideOK D=true ∧ 0<D.length then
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
    have iso := (wideOK_iff v).mp isol
    have l' := omega_parts_low v iso pos (e ▸ l)
    obtain ⟨j,ej,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨r,hr,d⟩ := rs l'.1 ej
    split at h
    next clear =>
      have cl := (noMOK_iff _ v).mp clear
      exact ⟨_,e.symm ▸ omega_clear_wide v iso pos cl hr,timesOmegaR_sound epsilon_jump d h⟩
    next bad =>
      have cl : ¬Clear (base++D) := fun q=>bad ((noMOK_iff _ v).mpr q)
      obtain ⟨j',ej',h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨c,hc,d'⟩ := rs (l'.2 cl) ej'
      obtain ⟨k,ek,ei⟩ := Option.map_eq_some_iff.mp h
      have dk := timesOmegaR_sound epsilon_jump d' ek
      have br : HasRankRaw P (max (c*ω) r) := e.symm ▸ omega_not_clear_wide v iso pos cl hr hc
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
  ∃ D, P=omegaPointer D ∧ Valid (base++D) ∧ WideBody D ∧ 0<D.length ∧
    JointInput K (base++D) ∧ (¬Clear (base++D)→JointInput K (canonical (base++D)))

def ExtLevel (K : Pat→Prop) : ℕ→Pat→Prop
  | 0 => K
  | d+1 => fun P=>ExtLevel K d P ∨ NewAt (ExtLevel K d) P

def extendedSupply (g : Clause) : ℕ→Clause
  | 0 => g
  | d+1 => fun fuel P=>(extendedSupply g d fuel P).orElse fun _=>
    firstSome (fun k=>omegaNew (compJ (extendedSupply g d) fuel k) fuel P) (fuel+1)

theorem extendedSupply_sound {g : Clause} (sd : SoundOn Low g) : ∀ d,SoundOn Low (extendedSupply g d)
  | 0 => sd
  | d+1 => by
    intro l h
    rename_i P f i
    unfold extendedSupply at h
    rcases RoadCrossRoot.Compose.Tm.orElse_cases h with h|h
    · exact extendedSupply_sound sd d l h
    · obtain ⟨k,h⟩ := firstSome_some h
      exact omegaNew_sound (fun l h=>(compJ_sound low_closed (extendedSupply_sound sd d) f k l h).2) l h

theorem omegaNew_halts {g : Clause} (sd : SoundOn Low g) {D : Pat} (v : Valid (base++D))
    (iso : WideBody D) (pos : 0<D.length) (l : Low (omegaPointer D))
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
    rw [e,if_pos ⟨syn,rfl,(wideOK_iff v).mpr iso,pos⟩]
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
    rw [e,if_pos ⟨syn,rfl,(wideOK_iff v).mpr iso,pos⟩]
    simp only [no,Bool.false_eq_true,if_false]
    have w := done f hf
    dsimp only at w
    rw [w];rfl

theorem extendedSupply_settles {K : Pat→Prop} {g : Clause} (baseSound : SoundOn Low g)
    (baseSettles : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) :
    ∀ d,SettlesOn (fun P=>Valid P ∧ Low P ∧ ExtLevel K d P) (extendedSupply g d)
  | 0 => baseSettles
  | d+1 => by
    intro h
    rename_i P
    rcases h with ⟨v,l,h|h⟩
    · obtain ⟨N,a⟩ := extendedSupply_settles baseSound baseSettles d ⟨v,l,h⟩
      exact ⟨N,fun f hf=>orElse_some' (a f hf)⟩
    · obtain ⟨D,rfl,v,iso,pos,b,c⟩ := h
      have lp := omega_parts_low v iso pos l
      have sd : SoundOn Low (extendedSupply g d) := extendedSupply_sound baseSound d
      have st : SettlesOn (fun P=>Valid P ∧ Low P ∧ ExtLevel K d P) (extendedSupply g d) := extendedSupply_settles baseSound baseSettles d
      have b' := (low_leaves b lp.1).done low_closed sd st lp.1
      have c' : ¬Clear (base++D)→Done (extendedSupply g d) (canonical (base++D)) :=
        fun h=>(low_leaves (c h) (lp.2 h)).done low_closed sd st (lp.2 h)
      obtain ⟨k,N,h⟩ := omegaNew_halts sd v iso pos l b' c'
      refine ⟨max k N,fun f hf=>orElse_some (firstSome_hits (c:=k) ?_ (by omega))⟩
      exact h f ((le_max_right ..).trans hf)

def nameWideWith (g : Clause) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  firstSome (fun d=>nameJ (extendedSupply g d) fuel P) (fuel+1)

theorem nameWideWith_sound {g : Clause} (baseSound : SoundOn Low g) {fuel : ℕ} {P : Pat} {i : CutAddr}
    (l : Low P) (h : nameWideWith g fuel P=some i) :
    Valid P ∧ ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  obtain ⟨d,h⟩ := firstSome_some h
  exact nameJ_sound low_closed (extendedSupply_sound baseSound d) l h

theorem nameWideWith_total {K : Pat→Prop} {g : Clause} (baseSound : SoundOn Low g)
    (baseSettles : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) {d : ℕ} {P : Pat} {x : O}
    (h : JointInput (ExtLevel K d) P) (t : Target P x) :
    ∃ N,∀ f,N≤f→∃ i,nameWideWith g f P=some i ∧ denotesE epsStep i x := by
  have low : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed (extendedSupply_sound baseSound d) (extendedSupply_settles baseSound baseSettles d)
    (low_leaves h low) low
  refine ⟨max N d,fun f hf=>?_⟩
  have s : (nameWideWith g f P).isSome=true := by
    exact firstSome_hits (c:=d) (a f ((le_max_left ..).trans hf)) (by omega)
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp s
  obtain ⟨_,y,r,di⟩ := nameWideWith_sound baseSound low e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ di⟩


abbrev Level := ExtLevel WideG
abbrev supply := extendedSupply allC
abbrev nameWide := nameWideWith allC

theorem nameWide_sound {fuel : ℕ} {P : Pat} {i : CutAddr} (l : Low P) (h : nameWide fuel P=some i) :
    Valid P ∧ ∃ x,HasRankRaw P x ∧ denotesE epsStep i x :=
  nameWideWith_sound allC_sound l h

theorem nameWide_total {d : ℕ} {P : Pat} {x : O}
    (h : JointInput (Level d) P) (t : Target P x) :
    ∃ N,∀ f,N≤f→∃ i,nameWide f P=some i ∧ denotesE epsStep i x :=
  nameWideWith_total allC_sound allC_settles h t

#print axioms omegaNew_sound
#print axioms extendedSupply_sound
#print axioms extendedSupply_settles
#print axioms nameWideWith_total
#print axioms nameWide_total
end LogicUnity.CrossRepo.DotCrossRootWideSeamCompiler

namespace LogicUnity.CrossRepo.DotCrossRootWideSeamCompiler
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Joint
open DotCrossRootWideSeam BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open scoped Ordinal

/-- Every already-covered isolated input is retained in the expanded
low-header compiler, at the very same nesting depth. -/
theorem retains_isolated : ∀ d P,DotCrossRootUnstableOmegaCompiler.Level d P→Level d P
  | 0,_,h => h
  | d+1,P,h => by
    rcases h with h|h
    · exact .inl (retains_isolated d P h)
    · obtain ⟨D,rfl,v,i,p,b,c⟩ := h
      exact .inr ⟨D,rfl,v,wide_isolated v i,p,b.mono (retains_isolated d),
        fun h=>(c h).mono (retains_isolated d)⟩

def compareWideWith (g : Clause) (fuel : ℕ) (P Q : Pat) : Option Ordering :=
  (nameWideWith g fuel P).bind fun i=>(nameWideWith g fuel Q).map fun j=>cmpE epsStep i j

theorem compareWideWith_sound {g : Clause} (sd : SoundOn Low g)
    {fuel : ℕ} {P Q : Pat} {o : Ordering} {x y : Ordinal.{0}}
    (t : Target P x) (u : Target Q y) (h : compareWideWith g fuel P Q=some o) :
    o.Compares x y := by
  obtain ⟨i,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,e',rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,r,hr,d⟩ := nameWideWith_sound sd ⟨x,t.2⟩ e
  obtain ⟨_,s,hs,d'⟩ := nameWideWith_sound sd ⟨y,u.2⟩ e'
  rw [hasRankRaw_unique t.2.1 hr,hasRankRaw_unique u.2.1 hs]
  exact cmpE_spec epsilon_jump d d'

theorem compareWideWith_total {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) {d e : ℕ} {P Q : Pat}
    {x y : Ordinal.{0}} (hp : JointInput (ExtLevel K d) P) (hq : JointInput (ExtLevel K e) Q)
    (tp : Target P x) (tq : Target Q y) :
    ∃ N,∀ f,N≤f→∃ o,compareWideWith g f P Q=some o ∧ o.Compares x y := by
  obtain ⟨N,p⟩ := nameWideWith_total sd st hp tp
  obtain ⟨M,q⟩ := nameWideWith_total sd st hq tq
  refine ⟨max N M,fun f hf=>?_⟩
  obtain ⟨i,i',di⟩ := p f ((le_max_left ..).trans hf)
  obtain ⟨j,j',dj⟩ := q f ((le_max_right ..).trans hf)
  exact ⟨cmpE epsStep i j,by simp [compareWideWith,i',j'],cmpE_spec epsilon_jump di dj⟩

#print axioms retains_isolated
#print axioms compareWideWith_sound
#print axioms compareWideWith_total
end LogicUnity.CrossRepo.DotCrossRootWideSeamCompiler
