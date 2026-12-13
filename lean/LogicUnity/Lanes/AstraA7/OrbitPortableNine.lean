import LogicUnity.Lanes.AstraA7.OrbitPortableCompletion
import LogicUnity.Lanes.AstraA7.OrbitNine

/-! The W9 terminal can reopen a whole certified
first-layer donor, not just a literal root/pair
capsule. Its continuation uses the actual W8 as
the anchor of a newly sampled receiving world. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy RawReplicaSweep
open LogicUnity.Lanes.AstraA
variable {l : Site} {D U Z S : Pat} {i j k : ℕ}

def capNine (l : Site) (i j k : ℕ) : R :=
  ([l.h,l.b,l.c,i,j,k,k+1,k+2,k+3],4)

def pairOfFaces (l : Site) (i j k : ℕ) : Pat :=
  [rowNode l j k,faceRow l i j k (k+1)]

private theorem cap_nine_entry (late : l.c < i) (ij : i < j) (jk : j < k)
    {u : ℕ} (bound : u≤j)
    (shape : u < l.h ∨ u=l.h ∨ u=l.b ∨ u=l.c ∨ i≤u) :
    apEntry (capNine l i j k).1 4 u=some (launch l i j k (k+1) (k+2) u) := by
  obtain ⟨hb,bc,_⟩ := l.ord
  rcases shape with lo|rfl|rfl|rfl|hi
  · simp [capNine,apEntry,fromEnd,List.getD,lo,not_lt.mpr bound,launch]
  · rw [launch_h]
    simp [capNine,apEntry,fromEnd,List.getD,show ¬j < l.h by omega,show l.h < i by omega]
  · rw [launch_b]
    simp [capNine,apEntry,fromEnd,List.getD,show ¬j < l.b by omega,show ¬l.b < l.h by omega,
      show l.b < i by omega,hb.ne]
  · rw [launch_c]
    simp [capNine,apEntry,fromEnd,List.getD,show ¬j < l.c by omega,show ¬l.c < l.h by omega,
      late,(hb.trans bc).ne,bc.ne]
  · rw [launch_after late hi]
    have ord : Increasing (capNine l i j k).1 := by simp [capNine,Increasing,List.pairwise_cons];omega
    have e := entry_affine ord (by change 6≤9;decide) hi bound
    change _=some (k+2+u-i) at e
    rw [e,show k+2+u-i=k+2+(u-i) by omega]

theorem portable_nine_literal (pin : U.length+1=i) (fit : i+D.length=j) (dst : Z.length+1=k+2)
    (pre : U++D<+:Z) (late : l.c < i) (ij : i < j) (jk : j < k)
    (q : Portable l i D) (high : ∀ t∈D,suitable t.1=true → l.c≤gapHi t)
    (old : predecessor Z l.c=l.b) (new : predecessor Z (k+1)=k)
    (v : Valid (Z++[capNine l i j k])) (s : Stable Z) :
    Raw.case (Z++[capNine l i j k])=.M ∧
    M (Z++[capNine l i j k])=some (Z++tr (launch l i j k (k+1) (k+2)) D) := by
  let r := capNine l i j k
  let f := launch l i j k (k+1) (k+2)
  have pl : U.length+D.length≤Z.length := by simpa only [List.length_append] using pre.length_le
  have vD : Valid (U++D) := by
    have pr := pre.trans (List.prefix_append Z [r])
    exact v.prefix (List.prefix_of_prefix_length_le v.starts pr (by simp only [List.length_append];change 2≤U.length+D.length;have := l.ord.2.2;omega)) pr
  have bnd := valid_suffix_bounds vD rfl pin
  have apOut : optMap (fun t : R=>(ap t.1 r.1 r.2).map (fun w=>(w,t.2))) D=some (tr f D) := by
    apply optMap_eq_map
    intro t mt
    rw [ap_of_entries (g:=f)]
    · rfl
    · change ¬(9 < 6 ∨ i=0)
      have := l.ord.2.2
      omega
    · intro u mu
      exact cap_nine_entry late ij jk (by have := bnd t mt u mu;omega) (q t mt u mu)
  obtain ⟨W,e⟩ := pre
  have cp : copied (Z++[r])=some (Z++tr f D) := by
    rw [←e]
    exact copied_block (by change 6≤9;decide) pin (by change D.length=j-i;omega)
      (by simp only [←List.length_append,e];omega) apOut
  refine ⟨?_,portable_completion pin dst ⟨W,e⟩ late (by have := l.ord.1;have := l.ord.2.1;omega)
    jk (by omega) (by omega) q high old new v s cp⟩
  change Raw.case (Z++[r])=.M
  rw [Raw.case,if_neg (by simp;omega),cp,if_neg (by simp),
    show r=(r.1,r.2) from rfl,kind_concat (by omega)]
  simp [r,capNine]

theorem portable_nine_ready (y : levels 2 l [j,i] S) (ad : l.c+S.length=k) :
    Ready l (S++(pairOfFaces l i j k++[capNine l i j k])) := by
  obtain ⟨lj,low,A,T,rfl,a,ys,u⟩ := y
  have ij := low i (by simp)
  have jk : j < k := by have := u.1;rw [List.length_append] at ad;omega
  obtain ⟨li,_,B,D,rfl,b,y0,d⟩ := ys
  have fit : i+D.length=j := by rw [List.length_append] at a;omega
  let x : Mark := ⟨l,i,li⟩
  have r := portable_ribbon_block x d j k ij jk
  have finish := (mark_child u r (by rw [List.length_append] at ad;omega)).more a
    (show levels 1 l [i] (B++D) from ⟨li,by simp,B,D,rfl,b,y0,d⟩)
  have donor := d.apply li (by simp) b y0
  apply ready_step
  intro V _ pin valid stable
  let Z := V++((B++D)++T)++pairOfFaces l i j k
  have vz : Valid (Z++[capNine l i j k]) := by simpa only [Z,List.append_assoc] using valid
  have sz : Stable (Z++[capNine l i j k]) := by simpa only [Z,List.append_assoc] using stable
  have dst : Z.length+1=k+2 := by
    change l.c+((B++D)++T).length=k at ad
    simp only [Z,List.length_append,pairOfFaces,List.length_cons,List.length_nil] at *
    omega
  have up : V++B++D<+:Z := by
    dsimp only [Z]
    rw [List.append_assoc V B D,←List.append_assoc V (B++D) T]
    exact (List.prefix_append (V++(B++D)) T).trans (List.prefix_append ..)
  have old : predecessor Z l.c=l.b := by
    have e : predecessor (V++B) l.c=l.b := y0.2.get.anchor.predecessor pin
    have inside : l.c-1 < (V++B).length := by simp only [List.length_append];have := y0.2.pos;omega
    have pr : V++B<+:Z := (List.prefix_append ..).trans up
    obtain ⟨Y,eq⟩ := pr
    unfold predecessor at *
    rwa [←eq,List.getD_append _ _ _ _ inside]
  have new : predecessor Z (k+1)=k := by
    unfold predecessor
    have e : k+1-1=(V++((B++D)++T)).length+1 := by
      simp only [Z,List.length_append,pairOfFaces,List.length_cons,List.length_nil] at dst ⊢
      omega
    rw [e]
    change fromEnd ((V++((B++D)++T)++[rowNode l j k,faceRow l i j k (k+1)]).getD
      ((V++((B++D)++T)).length+1) ([],0)).1 3=k
    rw [List.getD_append_right _ _ _ _ (by omega),Nat.add_sub_cancel_left]
    rfl
  obtain ⟨c,m⟩ := portable_nine_literal (by simp only [List.length_append];omega : (V++B).length+1=i)
    fit dst up li ij jk (allows_portable d li) (fun t mt=>donor.high _ (List.mem_append_right _ mt)) old new vz
    (stable_prefix vz sz (List.prefix_append ..))
  let Q := Z++tr (launch l i j k (k+1) (k+2)) D
  have step : rawStep (Z++[capNine l i j k]) 0=some Q := by rw [rawStep,c,m];rfl
  have br : Branch (Z++[capNine l i j k]) (fun _=>Q) :=
    ⟨fun _=>.single ⟨0,step⟩,(transRank c m).trans ⟨fun r _=>r,fun r=>r 0⟩⟩
  refine ⟨_,by simpa only [Z,List.append_assoc] using br,fun _=>?_⟩
  refine ⟨_,?_,finish.rich⟩
  simp only [x,Q,Z,pairOfFaces,List.append_assoc,List.cons_append,List.nil_append]

#print axioms portable_nine_literal
#print axioms portable_nine_ready
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
