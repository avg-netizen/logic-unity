import LogicUnity.Lanes.AstraA9.Completion
import LogicUnity.Lanes.AstraA7.OrbitAttach
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
open LogicUnity.Lanes.AstraA
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

variable {l o : Site} {z : Deck}

def capRow (l : Site) (i k n : ℕ) : R := ([l.h,l.b,l.c,i,k,n,n+1],3)
def faceRow (l : Site) (i j k n : ℕ) : R := ([l.h,l.b,l.c,i,j,k,n,n+1],4)

def Double (l : Site) (i j k n : ℕ) (t : R) :=
  (j=i ∧ t=capRow l i k n) ∨ (i<j ∧ t=faceRow l i j k n)

theorem Double.rule (r : Double l i j k n t) (ci : l.c< i) (jk : j<k) (kn : k<n) :
    AstraA9.Action t (AstraA9.twoDom l.h l.b l.c) (substAt l j k n) := by
  obtain ⟨hb,bc,_⟩ := l.ord
  intro v w
  rcases r with ⟨rfl,rfl⟩|⟨ij,rfl⟩
  · change (if j<v then none else if v<l.h then some v else if v<l.c then
      (if v ∈ [l.h,l.b,l.c,j,k,n,n+1] then some ([l.h,l.b,l.c,j,k,n,n+1].getD
        ([l.h,l.b,l.c,j,k,n,n+1].idxOf v + 3) 0) else none) else some (n+v-l.c)) = some w → _
    unfold substAt AstraA9.twoDom
    split_ifs <;> simp_all <;> grind
  change (if i<v then none else if v<l.h then some v else if v<l.c then
      (if v ∈ [l.h,l.b,l.c,i,j,k,n,n+1] then some ([l.h,l.b,l.c,i,j,k,n,n+1].getD
        ([l.h,l.b,l.c,i,j,k,n,n+1].idxOf v + 4) 0) else none) else some (n+v-l.c)) = some w → _
  unfold substAt AstraA9.twoDom
  split_ifs <;> simp_all <;> grind

theorem Double.call_of_high (r : Double l i j k n t) (ci : l.c< i) (jk : j<k) (kn : k<n)
    (high : ∀ t∈S,suitable t.1=true → l.c≤gapHi t) (ad : V.length+1=l.c) (eq : l.c+S.length=i)
    (u : V++S <+: P) (v : Valid (P++[t])) (s : Stable (P++[t])) (ca : Raw.case (P++[t])=.M) :
    M (P++[t])=some (P++tr (substAt l j k n) S) := by
  have lo : cutLo t=l.c := by rcases r with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
  have hi : cutHi t=i := by rcases r with ⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
  have h := u.length_le
  rw [List.length_append] at h
  have sp : AstraA9.span P l.c i=S := by
    obtain ⟨D,rfl⟩ := u
    exact AstraA9.span_eq ad (by omega) _
  have cp := (AstraA9.copy_rule (r.rule ci jk kn) lo hi (by omega) (by omega) ca).2
  rw [sp] at cp
  apply Five.scheduled v (stable_prefix v s (List.prefix_append ..)) cp
  intro e m su mv
  have z : spanRows P t=S := by unfold spanRows;rw [lo,hi];exact sp
  rw [z] at m
  exact False.elim $ (not_lt.mpr (high _ m su)) (by rw [←lo];exact mv.2)

theorem Double.call (r : Double l i j k n t) (ci : l.c< i) (jk : j<k) (kn : k<n)
    (q : Rich l S) (ad : V.length+1=l.c) (eq : l.c+S.length=i)
    (u : V++S <+: P) (v : Valid (P++[t])) (s : Stable (P++[t])) (ca : Raw.case (P++[t])=.M) :
    M (P++[t])=some (P++tr (substAt l j k n) S) :=
  r.call_of_high ci jk kn q.get.high ad eq u v s ca

theorem ready_internal (q : Rich l S) (lo : 2≤cutLo t)
    (next : ∀ V : Pat,V.length+1=l.c → Valid (V++S++[t]) → Stable (V++S++[t]) →
      Raw.case (V++S++[t])=.M → ∃ E,M (V++S++[t])=some (V++E) ∧ Rich l E) :
    Ready l (S++[t]) := by
  apply ready_step
  intro V _ ad v s
  rw [←List.append_assoc] at v s ⊢
  have sz : 2≤(V++S).length := by
    rw [List.length_append];have := l.ord.2.2;have := q.pos;omega
  by_cases cp : copied (V++S++[t])=none
  · have ca : Raw.case (V++S++[t])=.del := by
      rw [Raw.case,if_neg (by rw [List.length_append,List.length_singleton];omega),if_pos cp]
    have e : StepR rawStep (V++S) (V++S++[t]) := ⟨0,by rw [rawStep,ca];simp⟩
    refine ⟨fun _=>V++S,⟨fun _=>.single e,?_⟩,fun _=>⟨_,rfl,q⟩⟩
    rw [forall_const]
    refine ⟨RawLiteralReach.Reaches.ranked (.single e),?_⟩
    rintro ⟨α,r⟩
    exact ⟨α,.del ca (by simpa using r)⟩
  have w := v.prefix (List.prefix_of_prefix_length_le v.starts (List.prefix_append ..) sz)
    (List.prefix_append ..)
  have ca := can_move (rowAt_last v) lo w cp
  obtain ⟨E,m,r⟩ := next V ad v s ca
  exact ⟨fun _=>V++E,⟨fun _=>.single ⟨0,by erw [rawStep,ca];exact m⟩,
    by rw [forall_const];exact transRank ca m⟩,fun _=>⟨_,rfl,r⟩⟩

#print axioms Double.rule
#print axioms Double.call
#print axioms ready_internal
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit

