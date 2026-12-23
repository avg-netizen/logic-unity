import LogicUnity.CrossRepo.DotCrossRootWideSumClear
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootWideSumCompiler
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open BOPath BOPath.Above BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Compose RoadCrossRoot.Joint
open OmegaLinedSeeds Trial
open DotCrossRootWideSeam DotCrossRootWideSeamCompiler DotCrossRootWideSum DotCrossRootJunkWord
open scoped Ordinal
private abbrev O := Ordinal.{0}

def sumBodyOK (D : Pat) : Bool := noMOK (base++D) || wideOK D

theorem sumBodyOK_iff {D : Pat} (v : Valid (base++D)) :
    sumBodyOK D=true↔SumBody D := by
  rw [sumBodyOK,Bool.or_eq_true,noMOK_iff _ v,wideOK_iff v]
  rfl

theorem prefixFor_valid (U D : Pat) (u : Valid U) : Valid (prefixFor U D) := by
  unfold prefixFor;split
  · exact u
  · exact completes_valid (canonical_path U) u

theorem sum_parts_low_new {U D : Pat} (v : Valid U) (w : Valid (base++D))
    (g : SumBody D) (l : Low (inflate U D)) :
    Low (prefixFor U D) ∧ Low (base++D) := by
  obtain ⟨x,r,l⟩ := l
  obtain ⟨a,b,p,q,e⟩ := sum_parts_new v w g r
  rw [e] at l
  exact ⟨⟨a,p,le_self_add.trans_lt l⟩,⟨b,q,le_add_self.trans_lt l⟩⟩

/-- A finite cut plus deflation identifies the new sum constructor.
Unlike the old sumAt, it does not test stability of the prefix.
The finite suffix test selects the one prefix whose rank matters. -/
def sumNew (rec : Pat→Option CutAddr) (fuel : ℕ) (P : Pat) (c : ℕ) : Option CutAddr :=
  let U := P.take c
  let D := unLift (c-2) (P.drop c)
  if patternSyntax P=true ∧ (2<c ∧ c<P.length) ∧ P=inflate U D ∧ sumBodyOK D=true then
    (rec (prefixFor U D)).bind fun i=>(rec (base++D)).bind fun j=>addR epsStep fuel i j
  else none

theorem sumNew_sound {rec : Pat→Option CutAddr}
    (rs : ∀ {P i},Low P → rec P=some i → ∃ x,HasRankRaw P x ∧ denotesE epsStep i x)
    {fuel : ℕ} {P : Pat} {i : CutAddr} {c : ℕ} (l : Low P) (h : sumNew rec fuel P c=some i) :
    ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  unfold sumNew at h
  dsimp only at h
  split at h
  swap; · contradiction
  next ok =>
    obtain ⟨syn,lo,e,good⟩ := ok
    have v := valid_iff_syntax.mpr syn
    have vu := take_valid v lo.1
    have vd := deflate_valid vu (e ▸ v)
    have w := (sumBodyOK_iff vd).mp good
    have l' := sum_parts_low_new vu vd w (e ▸ l)
    obtain ⟨j,p,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨m,q,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨a,ha,da⟩ := rs l'.1 p
    obtain ⟨b,hb,db⟩ := rs l'.2 q
    exact ⟨_,e.symm ▸ sum_rank_new vu vd w ha hb,addR_sound epsilon_jump da db h⟩

theorem sumNew_halts {g : Clause} (sd : SoundOn Low g) {U D : Pat}
    (u : Valid U) (v : Valid (base++D)) (w : SumBody D)
    (lo : 2<U.length) (pos : 0<D.length) (l : Low (inflate U D))
    (p : Done g (prefixFor U D)) (q : Done g (base++D)) :
    ∃ k N,∀ f,N≤f→(sumNew (compJ g f k) f (inflate U D) U.length).isSome=true := by
  have lp := sum_parts_low_new u v w l
  obtain ⟨K,p⟩ := p.settle low_closed sd lp.1
  obtain ⟨L,q⟩ := q.settle low_closed sd lp.2
  let k := max K L
  obtain ⟨i,a,si,di⟩ := p k (le_max_left ..)
  obtain ⟨j,b,sj,dj⟩ := q k (le_max_right ..)
  obtain ⟨m,sm,dm⟩ := addR_settles epsilon_jump di dj
  obtain ⟨N,done⟩ := si.bind (q:=fun f i=>(compJ g f k (base++D)).bind fun j=>addR epsStep f i j)
    (sj.bind (q:=fun f j=>addR epsStep f i j) sm)
  have t : (inflate U D).take U.length=U := by simp [inflate]
  have r : unLift (U.length-2) ((inflate U D).drop U.length)=D := by
    rw [inflate,List.drop_left];exact unLift_lift _ _
  have len : U.length<(inflate U D).length := by simp [inflate,Lift];omega
  refine ⟨k,N,fun f hf=>?_⟩
  unfold sumNew
  dsimp only
  rw [t,r,if_pos ⟨valid_iff_syntax.mp (inflate_valid u v),⟨lo,len⟩,rfl,(sumBodyOK_iff v).mpr w⟩]
  have e := done f hf
  dsimp only at e
  rw [e];rfl

def NewSum (K : Pat→Prop) (P : Pat) : Prop :=
  ∃ U D, P=inflate U D ∧ Valid U ∧ Valid (base++D) ∧ SumBody D ∧ 2<U.length ∧ 0<D.length ∧
    JointInput K (prefixFor U D) ∧ JointInput K (base++D)

/-- Generic combined levels: one can alternate new sums and new
omega-pointers arbitrarily, with the latest base clause as a parameter. -/
def SumLevel (K : Pat→Prop) : ℕ→Pat→Prop
  | 0 => K
  | d+1 => fun P=>SumLevel K d P ∨ NewAt (SumLevel K d) P ∨ NewSum (SumLevel K d) P

def newSupply (g : Clause) : ℕ→Clause
  | 0 => g
  | d+1 => fun f P=>(newSupply g d f P).orElse fun _=>
    firstSome (fun k=>(omegaNew (compJ (newSupply g d) f k) f P).orElse fun _=>
      firstSome (sumNew (compJ (newSupply g d) f k) f P) P.length) (f+1)

theorem newSupply_sound {g : Clause} (sd : SoundOn Low g) : ∀ d,SoundOn Low (newSupply g d)
  | 0 => sd
  | d+1 => by
    intro l h
    rename_i P f i
    unfold newSupply at h
    rcases RoadCrossRoot.Compose.Tm.orElse_cases h with h|h
    · exact newSupply_sound sd d l h
    · obtain ⟨k,h⟩ := firstSome_some h
      have r : ∀ {P i},Low P→compJ (newSupply g d) f k P=some i→∃ x,HasRankRaw P x ∧ denotesE epsStep i x :=
        fun lp ep=>(compJ_sound low_closed (newSupply_sound sd d) f k lp ep).2
      rcases RoadCrossRoot.Compose.Tm.orElse_cases h with h|h
      · exact omegaNew_sound r l h
      · obtain ⟨c,h⟩ := firstSome_some h
        exact sumNew_sound r l h

theorem newSupply_settles {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) :
    ∀ d,SettlesOn (fun P=>Valid P ∧ Low P ∧ SumLevel K d P) (newSupply g d)
  | 0 => st
  | d+1 => by
    intro h
    rename_i P
    rcases h with ⟨v,l,h|h|h⟩
    · obtain ⟨N,a⟩ := newSupply_settles sd st d ⟨v,l,h⟩
      exact ⟨N,fun f hf=>orElse_some' (a f hf)⟩
    · obtain ⟨D,rfl,v,w,pos,p,q⟩ := h
      have lp := omega_parts_low v w pos l
      have sd' : SoundOn Low (newSupply g d) := newSupply_sound sd d
      have st' : SettlesOn (fun P=>Valid P ∧ Low P ∧ SumLevel K d P) (newSupply g d) := newSupply_settles sd st d
      have p' := (low_leaves p lp.1).done low_closed sd' st' lp.1
      have q' : ¬DotCrossRootJunkWord.Clear (base++D)→Done (newSupply g d) (canonical (base++D)) :=
        fun h=>(low_leaves (q h) (lp.2 h)).done low_closed sd' st' (lp.2 h)
      obtain ⟨k,N,h⟩ := omegaNew_halts sd' v w pos l p' q'
      exact ⟨max k N,fun f hf=>orElse_some (firstSome_hits (c:=k)
        (orElse_some' (h f ((le_max_right ..).trans hf))) (by omega))⟩
    · obtain ⟨U,D,rfl,u,v,w,lo,pos,p,q⟩ := h
      have lp := sum_parts_low_new u v w l
      have sd' : SoundOn Low (newSupply g d) := newSupply_sound sd d
      have st' : SettlesOn (fun P=>Valid P ∧ Low P ∧ SumLevel K d P) (newSupply g d) := newSupply_settles sd st d
      have p' := (low_leaves p lp.1).done low_closed sd' st' lp.1
      have q' := (low_leaves q lp.2).done low_closed sd' st' lp.2
      obtain ⟨k,N,h⟩ := sumNew_halts sd' u v w lo pos l p' q'
      have len : U.length<(inflate U D).length := by simp [inflate,Lift];omega
      exact ⟨max k N,fun f hf=>orElse_some (firstSome_hits (c:=k)
        (orElse_some (firstSome_hits (c:=U.length) (h f ((le_max_right ..).trans hf)) len)) (by omega))⟩

def nameSumWith (g : Clause) (fuel : ℕ) (P : Pat) : Option CutAddr :=
  firstSome (fun d=>nameJ (newSupply g d) fuel P) (fuel+1)

theorem nameSumWith_sound {g : Clause} (sd : SoundOn Low g) {fuel : ℕ} {P : Pat} {i : CutAddr}
    (l : Low P) (h : nameSumWith g fuel P=some i) :
    Valid P ∧ ∃ x,HasRankRaw P x ∧ denotesE epsStep i x := by
  obtain ⟨d,h⟩ := firstSome_some h
  exact nameJ_sound low_closed (newSupply_sound sd d) l h

theorem nameSumWith_total {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) {d : ℕ} {P : Pat} {x : O}
    (h : JointInput (SumLevel K d) P) (t : Target P x) :
    ∃ N,∀ f,N≤f→∃ i,nameSumWith g f P=some i ∧ denotesE epsStep i x := by
  have l : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed (newSupply_sound sd d) (newSupply_settles sd st d) (low_leaves h l) l
  refine ⟨max N d,fun f hf=>?_⟩
  have h : (nameSumWith g f P).isSome=true :=
    firstSome_hits (c:=d) (a f ((le_max_left ..).trans hf)) (by omega)
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨_,y,r,di⟩ := nameSumWith_sound sd l e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ di⟩

theorem retainWide {K : Pat→Prop} : ∀ d P,ExtLevel K d P→SumLevel K d P
  | 0,_,h => h
  | d+1,P,h => by
    rcases h with p|p
    · exact .inl (retainWide d P p)
    · obtain ⟨D,rfl,v,w,pos,p,q⟩ := p
      exact .inr (.inl ⟨D,rfl,v,w,pos,p.mono (retainWide d),fun h=>(q h).mono (retainWide d)⟩)

def compareSumWith (g : Clause) (fuel : ℕ) (P Q : Pat) : Option Ordering :=
  (nameSumWith g fuel P).bind fun i=>(nameSumWith g fuel Q).map fun j=>cmpE epsStep i j

theorem compareSumWith_sound {g : Clause} (sd : SoundOn Low g)
    {fuel : ℕ} {P Q : Pat} {o : Ordering} {x y : O}
    (t : Target P x) (u : Target Q y) (h : compareSumWith g fuel P Q=some o) :
    o.Compares x y := by
  obtain ⟨i,e,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨j,e',rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_,r,hr,d⟩ := nameSumWith_sound sd ⟨x,t.2⟩ e
  obtain ⟨_,s,hs,d'⟩ := nameSumWith_sound sd ⟨y,u.2⟩ e'
  rw [hasRankRaw_unique t.2.1 hr,hasRankRaw_unique u.2.1 hs]
  exact cmpE_spec epsilon_jump d d'

theorem compareSumWith_total {K : Pat→Prop} {g : Clause} (sd : SoundOn Low g)
    (st : SettlesOn (fun P=>Valid P ∧ Low P ∧ K P) g) {d e : ℕ} {P Q : Pat} {x y : O}
    (hp : JointInput (SumLevel K d) P) (hq : JointInput (SumLevel K e) Q)
    (tp : Target P x) (tq : Target Q y) :
    ∃ N,∀ f,N≤f→∃ o,compareSumWith g f P Q=some o ∧ o.Compares x y := by
  obtain ⟨N,p⟩ := nameSumWith_total sd st hp tp
  obtain ⟨M,q⟩ := nameSumWith_total sd st hq tq
  refine ⟨max N M,fun f hf=>?_⟩
  obtain ⟨i,i',di⟩ := p f ((le_max_left ..).trans hf)
  obtain ⟨j,j',dj⟩ := q f ((le_max_right ..).trans hf)
  exact ⟨cmpE epsStep i j,by simp [compareSumWith,i',j'],cmpE_spec epsilon_jump di dj⟩

abbrev Level := SumLevel WideG
abbrev supply := newSupply allC
abbrev nameSum := nameSumWith allC

#print axioms sumNew_sound
#print axioms newSupply_sound
#print axioms newSupply_settles
#print axioms nameSumWith_total
#print axioms retainWide
#print axioms compareSumWith_total
end LogicUnity.CrossRepo.DotCrossRootWideSumCompiler
