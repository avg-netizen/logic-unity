import LogicUnity.Lanes.AstraA7.OrbitPortableNine

/-! Certify the actual lower frames that consume
the reflected stripe proof, including the W9
opening of the middle frame for arbitrary donors. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawStableCopy
open LogicUnity.Lanes.AstraA
variable {l : Site} {S : Pat} {i j k : ℕ}

theorem two_faces_anchored (l : Site) (i j k : ℕ) :
    Allows (levels 2) l [j,i] k (pairOfFaces l i j k) :=
  (face_action l 2 i j k (k+1) []).bind (site_node l j k) rfl

theorem nine_block_eq (l : Site) (i j k : ℕ) :
    Stages.block [l.h,l.b,l.c,i] j k 2 0=pairOfFaces l i j k++[capNine l i j k] := rfl

theorem nine_sound (y : levels 2 l [j,i] S) (ad : l.c+S.length=k) :
    AnchorSound l (S++Stages.block [l.h,l.b,l.c,i] j k 2 0) := by
  have r := ((two_faces_anchored l i j k).more ad y).rich.get
  have rr := portable_nine_ready y ad
  rw [←List.append_assoc] at rr
  rw [nine_block_eq,←List.append_assoc]
  obtain ⟨hb,bc,_⟩ := l.ord
  have ci := (y.source (i:=i) (by simp)).1
  have ij := y.2.1 i (by simp)
  have jk : j < k := by
    obtain ⟨_,_,_,B,rfl,e,_,a⟩ := y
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

theorem frame_nine (l : Site) (i j k : ℕ) :
    Allows (levels 2) l [j,i] k (Stages.block [l.h,l.b,l.c,i] j k 2 0) := by
  refine ⟨by rw [Stages.size];decide,fun o f a t _ _ S ad y=>?_⟩
  rw [stage_map _ t]
  simpa only [List.map_cons,List.map_nil,a.h,a.b,a.c] using nine_sound (l:=o) (j:=f j) (i:=f i) y ad

theorem middle_sound (y : levels 1 l [i] S) (ad : l.c+S.length=j) :
    AnchorSound l (S++Stages.block [l.h,l.b,l.c] i j 1 1) := by
  let T := Stages.block [l.h,l.b,l.c] i j 1 0
  have zero : Allows (levels 1) l [i] j T := read_cap l 1 i j []
  have q := (zero.more ad y).rich
  have h := q.get
  have hb := l.ord.1
  have bc := l.ord.2.1
  have ci := y.1
  have ij : i < j := by
    obtain ⟨_,_,A,B,rfl,pin,_,z⟩ := y
    rw [List.length_append] at ad
    have := z.1
    omega
  rw [Stages.splitLast,←List.append_assoc]
  refine ⟨h.anchor.append _,?_,?_,?_⟩
  · intro r mem
    rcases List.mem_append.mp mem with old|current
    · exact h.safe _ old
    obtain rfl := List.mem_singleton.mp current
    simp [Stages.pair,suitable];omega
  · intro r mem suited
    rcases List.mem_append.mp mem with old|current
    · exact h.high _ old suited
    obtain rfl := List.mem_singleton.mp current
    simp [Stages.pair,suitable] at suited
  apply ready_internal q (by change 2≤j;have := l.ord.2.2;omega)
  intro V vs v s _
  have pin : (V++S).length+1=j := by simp only [List.length_append];omega
  have vv : Valid ((V++S)++Stages.block [l.h,l.b,l.c] i j 1 (0+1)) := by
    rw [Stages.splitLast]
    simpa only [List.append_assoc] using v
  have st : Stable ((V++S)++Stages.block [l.h,l.b,l.c] i j 1 0) := by
    simpa only [List.append_assoc] using stable_prefix v s (List.prefix_append ..)
  have m := Stages.grow (j:=1) (q:=0) pin (by rfl) (by simp;omega) ij (by have := l.ord.2.2;omega) vv st
  have move : M (V++(S++T)++[Stages.pair i j (j+(1+1+0))])=
      some (V++(S++(T++Stages.block [l.h,l.b,l.c,i] j (j+2) 2 0))) := by
    have move := m.2
    change M ((V++S)++Stages.block [l.h,l.b,l.c] i j 1 (0+1))=
      some ((V++S)++T++Stages.block [l.h,l.b,l.c,i] j (j+2) 2 0) at move
    rw [Stages.splitLast] at move
    simpa only [T,List.append_assoc] using move
  have r := ((frame_nine l i j (j+2)).join zero rfl).more ad y
  exact ⟨_,move,by simpa only [List.append_assoc] using r.rich⟩

theorem middle_frame (l : Site) (i j : ℕ) :
    Allows (levels 1) l [i] j (Stages.block [l.h,l.b,l.c] i j 1 1) := by
  refine ⟨by rw [Stages.size];decide,fun o f a t _ _ S ad y=>?_⟩
  rw [stage_map _ t]
  simpa only [List.map_cons,List.map_nil,a.h,a.b,a.c] using middle_sound (l:=o) (i:=f i) y ad

theorem two_pair_frame (l : Site) (i : ℕ) :
    Allows (levels 0) l [] i (Stages.block [l.h,l.b] l.c i 0 2) := by
  refine ⟨by rw [Stages.size];decide,fun o f a t _ _ S ad y=>?_⟩
  rw [stage_map _ t]
  simpa only [List.map_cons,List.map_nil,a.h,a.b,a.c] using two_pairs_sound y.2 ad

#print axioms middle_frame
#print axioms frame_nine
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit.Anchored
