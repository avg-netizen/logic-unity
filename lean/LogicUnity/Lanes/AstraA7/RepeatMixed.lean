import LogicUnity.Lanes.AstraA7.RepeatIntervals
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

variable {G H X : Pat}

def Mixed (X Z : Pat) (j : ℕ) :=
  let H := Z.take (j-1)
  let B := Z.drop (j-1)
  ∀ G : Pat,Sequence j B G → (∀ n,G≠copies j B n) →
    Ranked (H++G) → Under X (H++G++tr (sh j G.length) B) →
      Ranked (H++G++tr (sh j G.length) B)

theorem Mixed.reuse (mix : Mixed X Z j) (hj : 0<j) (pos : j≤Z.length)
    (pure : ∀ n,Under X (spreadAt Z j n) → Ranked (spreadAt Z j n)) :
    Reuse X (Z.take (j-1)) j (Z.drop (j-1)) j (Z.drop (j-1)) := by
  let B := Z.drop (j-1)
  refine ⟨by rw [List.length_drop];omega,fun d=>⟨.seed d rfl,?_⟩⟩
  intro G g sz r u
  obtain rfl : G.length=d := by omega
  by_cases bad : ∀ n,G≠copies j B n
  · exact mix G g bad r u
  push Not at bad
  obtain ⟨n,rfl⟩ := bad
  have eq : spreadAt Z j (n+1)=Z.take (j-1)++copies j B n++
      tr (sh j (copies j B n).length) B := by
    rw [spreadAt,RawTransientClosure.copies,←List.append_assoc,copies_len];rfl
  rw [←eq] at u ⊢
  exact pure _ u

theorem mixed_action (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (z : Enclosed h b D) (v : Valid (V++D)) (s : Stable (V++D)) (r : Ranked (V++D))
    (rz : Ranked Z) (hi : b≤j) (pos : j≤Z.length) (eq : Z.length+1=i)
    (e : X=Z++tr (action h b i j) D) (w : Valid X) (l : Stable X)
    (mix : Mixed X Z j) (pure : ∀ n,Under X (spreadAt Z j n) → Ranked (spreadAt Z j n)) :
    Ranked X := by
  have y := enclosed_ind OnReuse reuse_done reuse_step hh hb ad z v s r
  let f := action h b i j
  have up (x) (q : b≤x) : f x=x+(i-b) := by unfold f action;split_ifs <;> omega
  have lo : f h=j := by simp [f,action,hb]
  have top : f b=i := by rw [up _ le_rfl];omega
  have k : At h b f := ⟨⟨fun _ _=>if_pos (by omega),by omega,by rw [top];exact up⟩,
    by omega,by omega⟩
  have t := (y.2 f k).2.2
  rw [lo,top] at t
  have pre := List.take_prefix (j-1) Z
  have root : Under X Z := by
    rw [e] at w ⊢
    exact .pre .self (List.prefix_append ..)
      (List.prefix_of_prefix_length_le w.starts (List.prefix_append ..) (by change 2≤_;omega))
  obtain ⟨vz,sz⟩ := post w l root
  have r0 := (under_rank vz sz rz (.pre .self pre (List.prefix_of_prefix_length_le vz.starts pre
    (by change 2≤_;rw [List.length_take];omega)))).2.2
  have out := t X (Z.take (j-1)) [] (Z.drop (j-1)) (Z.drop (j-1)) j w l (by omega)
    (by rw [List.length_take];omega) .nil rfl (by rw [List.length_drop];omega)
    (by simpa using r0) (mix.reuse (by omega) pos pure)
  rw [List.append_nil,List.take_append_drop] at out
  rw [e] at out ⊢
  exact out .self

def Interleaved (P : Pat) (h : ℕ) :=
  ∀ U p,ReadyAt P h U p → ∀ (D : Pat) c,
    h+1+D.length=c → 1<D.length → Enclosed h (h+1) D →
    Ranked (host P h++D) →
    let S := body h (h+1) c U
    let i := c+S.length
    let j := c+(p-2)
    let Z := host P h++D++S
    Ranked Z → Under Floor.F (Z++[pointRow h (h+1) c j i]) →
      Mixed (Z++tr (action h (h+1) i j) D) Z j

theorem six_iff_mixed (hh : 3<h) (ad : P.length+1=h) :
    LaterSix P h ↔ Interleaved P h := by
  constructor
  · intro test U p a D c eq big z rd S i j Z rz u
    have br := six_branch (S:=S) hh ad eq z rd u
    have g := AstraA9.under_floor _ (sub u (under_call (br.call 0)))
    have rx := test _ _ a _ _ eq big z rd rz u
    exact fun G _ _ _ d=>(under_rank g.valid g.stable rx d).2.2
  intro test U p a D c eq big z rd S i j Z rz u
  have br := six_branch (S:=S) hh ad eq z rd u
  have ux := sub u (under_call (br.call 0))
  have g := AstraA9.under_floor _ ux
  have gd := AstraA9.under_floor _ (floor_pre u
    ((List.prefix_append ..).trans (List.prefix_append ..)) (by simp [host];omega :
      2≤(host P h++D).length))
  have mix := test _ _ a _ _ eq big z rd rz u
  obtain ⟨_,v,_,lo,hi,_,all⟩ := a
  have sz : Z.length+1=i := by simp only [Z,i,List.length_append,host,List.length_singleton];omega
  have jl : h+1≤j := by unfold j;omega
  have ji : j≤Z.length := by
    have l : S.length+1=U.length := body_len v _ _ _
    unfold j;unfold i at sz;omega
  apply mixed_action hh (by omega : h<h+1) (by simp [host];omega) z gd.valid gd.stable rd rz
    jl ji sz rfl g.valid g.stable mix
  intro n actual
  have bc : h+1<c := by omega
  have k := (assignment (by omega : h<h+1) bc).spread (U:=U) (V:=host P h++D)
    (by simp [host];omega) (by omega : 2≤p) (by omega) n
  rw [show rename h (h+1) c p=j by simp [rename,j,show p≠0 by omega,show p≠1 by omega]] at k
  change spreadAt Z j n=_ at k
  rw [k] at actual ⊢
  exact all n D c eq z rd (sub ux actual)

theorem floor_interleaved : Ranked Named.bo ↔
    ∀ n,Ranked (Floor.bare (n+1)) → Interleaved (Floor.bare (n+1)) (5+2*n) := by
  rw [floor_six]
  exact forall_congr' fun n=>forall_congr' fun _=>six_iff_mixed (by omega) (bare_call n).1

#print axioms Mixed.reuse
#print axioms mixed_action
#print axioms six_iff_mixed
#print axioms floor_interleaved
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
