import LogicUnity.Lanes.AstraA7.OrbitRootMark
import LogicUnity.Lanes.AstraA7.OrbitRootedRead
import LogicUnity.Lanes.AstraA7.OrbitPortableNine

/-! Reopen the W9 donor in the rooted interpreter,
preserving its first-row predecessor as it grows. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy RawReplicaSweep
open LogicUnity.Lanes.AstraA
variable {l : Site} {D U Z S : Pat} {i j k : ℕ}

theorem rooted_nine_ready (y : rooted 2 l [j,i] S) (ad : l.c+S.length=k) :
    Ready l (S++(pairOfFaces l i j k++[capNine l i j k])) := by
  obtain ⟨lj,low,A,T,rfl,a,ys,u,rj⟩ := y
  have ij := low i (by simp)
  have jk : j < k := by have := u.1;rw [List.length_append] at ad;omega
  obtain ⟨li,_,B,D,rfl,b,y0,d,ri⟩ := ys
  have fit : i+D.length=j := by rw [List.length_append] at a;omega
  let x : Mark := ⟨l,i,li⟩
  have r := portable_ribbon_block x d j k ij jk
  have finish := (rooted_usable 1).close (root_mark_child u r (by rw [List.length_append] at ad;omega)) a
    (show rooted 1 l [i] (B++D) from ⟨li,by simp,B,D,rfl,b,y0,d,ri⟩)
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
  refine ⟨_,?_,(rooted_usable _).rich finish⟩
  simp only [x,Q,Z,pairOfFaces,List.append_assoc,List.cons_append,List.nil_append]

theorem rooted_two_faces (l : Site) (i j k : ℕ) :
    Allows (rooted 2) l [j,i] k (pairOfFaces l i j k) :=
  (root_face_action l 2 i j k (k+1) []).root_bind (site_node l j k) rfl

theorem rooted_nine_block_eq (l : Site) (i j k : ℕ) :
    Stages.block [l.h,l.b,l.c,i] j k 2 0=pairOfFaces l i j k++[capNine l i j k] := rfl

theorem rooted_nine_sound (y : rooted 2 l [j,i] S) (ad : l.c+S.length=k) :
    AnchorSound l (S++Stages.block [l.h,l.b,l.c,i] j k 2 0) := by
  have r := ((rooted_usable _).rich ((rooted_usable _).close (rooted_two_faces l i j k) ad y)).get
  have rr := rooted_nine_ready y ad
  rw [←List.append_assoc] at rr
  rw [rooted_nine_block_eq,←List.append_assoc]
  obtain ⟨hb,bc,_⟩ := l.ord
  have ci := (rooted_source y (i:=i) (by simp)).1
  have ij := y.2.1 i (by simp)
  have jk : j < k := by
    obtain ⟨_,_,_,B,rfl,e,_,a,_⟩ := y
    have := a.1
    rw [List.length_append] at ad;omega
  refine ⟨r.anchor.append _,?_,?_,rr⟩
  · intro t m
    rcases List.mem_append.mp m with m|m
    · exact r.safe t m
    obtain rfl := List.mem_singleton.mp m
    simp [capNine,suitable,gapHi];omega
  intro t m
  rcases List.mem_append.mp m with m|m
  · exact r.high t m
  obtain rfl := List.mem_singleton.mp m
  simp [capNine,suitable,gapHi];omega

theorem rooted_frame_nine (l : Site) (i j k : ℕ) :
    Allows (rooted 2) l [j,i] k (Stages.block [l.h,l.b,l.c,i] j k 2 0) := by
  refine ⟨by rw [Stages.size];decide,fun o f a t _ _ S ad y=>?_⟩
  rw [stage_map _ t]
  simpa only [List.map_cons,List.map_nil,a.h,a.b,a.c] using rooted_nine_sound (l:=o) (j:=f j) (i:=f i) y ad

#print axioms rooted_frame_nine
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
