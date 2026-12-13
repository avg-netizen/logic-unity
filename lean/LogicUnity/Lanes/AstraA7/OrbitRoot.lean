import LogicUnity.Lanes.AstraA7.OrbitCap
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

def rowRoot (l : Site) (i : ℕ) := translated l.h l.b l.c i

theorem seed (l : Site) : Rich l [Stages.pair l.h l.b l.c] := by
  intro o f a t
  rw [show tr f [Stages.pair l.h l.b l.c]=[Stages.pair o.h o.b o.c] by
    simp [tr,Stages.pair,mapRow,a.h,a.b,a.c,t.add]]
  obtain ⟨hb,bc,_⟩ := o.ord
  refine ⟨List.prefix_rfl,by simp [Clear,Stages.pair,suitable];omega,
    by simp [Stages.pair,suitable],?_⟩
  cases o with
  | start => exact fun _ _=>⟨_,.zero (by decide)⟩
  | up z =>
    intro D eq d
    apply Red.step
    intro U _ ad v s
    rw [←List.append_assoc] at v s
    have br := leading_call (d.get z.hh z.hb).1 d.1 ((z.M.high _).trans_lt z.hh) z.hb ad eq v
      (stable_prefix v s (List.prefix_append ..))
    apply single _ (by rw [←List.append_assoc];exact br)
    exact fun _=>⟨_,List.append_assoc ..,child z.M.per d (acted d z.hh z.hb le_rfl z.bc) eq⟩

theorem root_sound (q : Rich l S) (ad : l.c+S.length=i) : Sound l (S++[rowRoot l i]) := by
  have a := q.get
  have p := q.pos
  obtain ⟨hb,bc,_⟩ := l.ord
  refine ⟨a.head.trans (List.prefix_append ..),?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact a.safe x h
    obtain rfl := List.mem_singleton.mp h
    simp [rowRoot,translated,row,suitable,gapHi];omega
  · intro x hx
    rcases List.mem_append.mp hx with h|h
    · exact a.high x h
    obtain rfl := List.mem_singleton.mp h
    exact fun _=>le_rfl
  cases l with
  | start =>
    intro v s
    rw [←List.append_assoc] at v s ⊢
    have pre : base <+: firstRow++S := by
      obtain ⟨D,e⟩ := a.head
      rw [←e,←List.append_assoc]
      exact List.prefix_append ..
    obtain ⟨α,r⟩ := a.ready (v.prefix pre (List.prefix_append ..))
      (stable_prefix v s (List.prefix_append ..))
    have e : Raw.case (firstRow++S++[rowRoot .start i])=.successor := by
      obtain ⟨_,e⟩ := pre
      rw [←e,show rowRoot .start i=nodeRow 0 i by rfl,case_node];rfl
    exact ⟨_,.succ e (by simpa using r)⟩
  | up z =>
    intro D eq d
    change z.c+S.length=i at ad
    rw [←List.append_assoc]
    apply Red.step
    intro U _ u v s
    rw [←List.append_assoc] at v s
    have br := root_copy (d.get z.hh z.hb).1 ((z.M.high _).trans_lt z.hh) z.hb u eq
      (Z:=U++(D++S)) (by rw [←List.append_assoc];exact List.prefix_append ..) v s
    have k := (q.stem.child (show Persistent z.M.world from z.M.per) (acted d z.hh z.hb z.bc.le (by omega : z.c< i)) ad).get d eq
    apply single _ (by rw [←List.append_assoc];exact br)
    exact fun _=>⟨_,by simp only [List.append_assoc,tr],k⟩

theorem root (l : Site) (n L i) : Allows (levels n) l L i [rowRoot l i] := by
  refine ⟨by simp,fun o f a t _ _ S e y=>?_⟩
  rw [show tr f [rowRoot l i]=[rowRoot o (f i)] by
    simp [tr,rowRoot,translated,row,mapRow,a.h,a.b,a.c,t.add]]
  exact root_sound y.rich e

#print axioms seed
#print axioms root_sound
#print axioms root
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
