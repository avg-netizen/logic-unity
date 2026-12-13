import LogicUnity.Lanes.AstraA7.OrbitBind
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {l o : Site} {z : Deck}
variable {L : List ℕ}

theorem Double.sound (r : Double l i j k m t) (y : Bound n l (k::j::L) S)
    (ad : l.c+S.length=m) (mem : i∈j::L) : Sound l (S++[t]) := by
  have q := y.rich
  obtain ⟨_,low,A,D,rfl,d,u,z⟩ := y
  obtain ⟨ci,B,pre,e,p⟩ := u.source mem
  have jk := low j (by simp)
  have km : k+D.length=m := by rw [List.length_append] at ad;omega
  have kn : k<m := by have := z.1;omega
  have ij : i≤j := by rcases r with ⟨rfl,_⟩|⟨h,_⟩ <;> omega
  have a := q.get
  have hb := l.ord.1
  have bc := l.ord.2.1
  refine ⟨a.head.trans (List.prefix_append ..),?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact a.safe x h
    obtain rfl := List.mem_singleton.mp h
    rcases r with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [capRow,faceRow,suitable,gapHi] <;> omega
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact a.high x h
    obtain rfl := List.mem_singleton.mp h
    rcases r with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [capRow,faceRow,suitable,gapHi];omega
  apply ready_internal q (by rcases r with ⟨_,rfl⟩|⟨_,rfl⟩ <;> exact l.ord.2.2)
  intro V sz v s ca
  have a := r.call ci jk kn p sz e (P:=V++(A++D))
    ((List.prefix_append_right_inj _).mpr (pre.trans (List.prefix_append ..))) v s ca
  exact ⟨_,by rw [a];simp only [List.append_assoc],
    u.receive (by simp) d (p.replay (by omega) jk z km)⟩

theorem cap (l : Site) (n i k m L) :
    Allows (Bound n) l (k::i::L) m [capRow l i k m] := by
  refine ⟨by simp,fun o f a t _ _ S e y=>?_⟩
  rw [show tr f [capRow l i k m]=[capRow o (f i) (f k) (f m)] by
    simp [tr,capRow,mapRow,a.h,a.b,a.c,t.add]]
  exact Double.sound (Or.inl ⟨rfl,rfl⟩) y e (by simp)

theorem face_action (l : Site) (n i j k m L) :
    Allows (Bound n) l (k::j::i::L) m [faceRow l i j k m] := by
  refine ⟨by simp,fun o f a t _ _ S e y=>?_⟩
  rw [show tr f [faceRow l i j k m]=[faceRow o (f i) (f j) (f k) (f m)] by
    simp [tr,faceRow,mapRow,a.h,a.b,a.c,t.add]]
  have ij : f i<f j := by
    obtain ⟨_,_,_,_,_,_,v,_⟩ := y
    cases n with
    | zero => exact False.elim (by have := v.1;contradiction)
    | succ n => exact v.2.1 _ (by simp)
  exact Double.sound (Or.inr ⟨ij,rfl⟩) y e (by simp)

theorem read_cap (l : Site) (n i k L) :
    Allows (levels n) l (i::L) k [rowNode l i k,capRow l i k (k+1)] :=
  (cap l n i k (k+1) L).bind (site_node l i k) rfl

#print axioms Double.sound
#print axioms cap
#print axioms face_action
#print axioms read_cap
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
