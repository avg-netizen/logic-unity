import LogicUnity.Lanes.AstraA7.RepeatMobile
import LogicUnity.Lanes.AstraA7.RepeatFloor
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

/-- A fixed earlier context V. At all shifts the intervening block
must be ranked and enclosed, and the result must actually be below F. -/
def Local (V : Pat) (h b c : ℕ) (S : Pat) :=
  0<S.length ∧ ∀ d,
    (∀ r∈tr (sh c d) S,Inside h b r) ∧
    ∀ D : Pat,b+D.length=c+d → Enclosed h b D → Ranked (V++D) →
      Under Floor.F (V++D++tr (sh c d) S) → Ranked (V++D++tr (sh c d) S)

theorem Local.shift (a : Local V h b c S) (d) :
    Local V h b (c+d) (tr (sh c d) S) := by
  refine ⟨by simpa using a.1,fun k=>?_⟩
  have e : sh (c+d) k ∘ sh c d=sh c (d+k) := by
    funext x;simp only [Function.comp_apply,sh];split_ifs <;> omega
  rw [tr_comp,e,Nat.add_assoc]
  exact a.2 _

theorem Local.get (a : Local V h b c S) (eq : b+D.length=c) (z : Enclosed h b D)
    (r : Ranked (V++D)) (u : Under Floor.F (V++D++S)) :
    Enclosed h b (D++S) ∧ Ranked (V++D++S) := by
  have y := a.2 0
  rw [show tr (sh c 0) S=S from copies_one c S,Nat.add_zero] at y
  exact ⟨z.add y.1,y.2 _ eq z r u⟩

theorem floor_pre {X Y : Pat} (a : Under Floor.F X) (p : Y <+: X) (l : 2≤Y.length) :
    Under Floor.F Y :=
  .pre a p (List.prefix_of_prefix_length_le (AstraA9.under_floor _ a).valid.starts p l)

theorem Local.repeat (a : Local V h b c S) (ad : V.length+1=b) (bc : 3<b)
    (eq : b+D.length=c) (z : Enclosed h b D) (r : Ranked (V++D)) (k)
    (u : Under Floor.F (V++D++copies c S k)) :
    Ranked (V++D++copies c S k) := by
  suffices Enclosed h b (D++copies c S k) ∧ Ranked (V++D++copies c S k) from this.2
  induction k with
  | zero => simpa [RawTransientClosure.copies] using And.intro z r
  | succ k ih =>
    rw [RawTransientClosure.copies,←List.append_assoc (V++D)] at u
    rw [RawTransientClosure.copies,←List.append_assoc D,←List.append_assoc (V++D)]
    have p := floor_pre u (List.prefix_append ..) (by simp;omega)
    obtain ⟨x,y⟩ := ih p
    rw [List.append_assoc V D] at y u ⊢
    exact (a.shift _).get (by rw [List.length_append,copies_len];omega) x y u

theorem Enclosed.inner (a : Enclosed c i E) (bc : b≤c) (ci : c< i) (h) :
    ∀ r∈E,Inside h b r := by
  obtain ⟨T,rfl,y⟩ := a
  intro r hr
  rcases List.mem_append.mp hr with l|l
  · obtain rfl := List.mem_singleton.mp l
    exact .inr ⟨c,i,i+1,bc,by omega,by omega,rfl⟩
  rcases y _ l with t|⟨p,j,k,_,_,_,rfl⟩
  · exact .inl ⟨t.1,fun x hx=>.inr (by have := t.2 x hx;omega)⟩
  exact .inr ⟨p,j,k,by omega,by omega,by omega,rfl⟩

def OnLocal (c i : ℕ) (E : Pat) :=
  ∀ (V D S : Pat) h b, V.length+1=b → 3<b → b+D.length=c → c+S.length=i →
    Enclosed h b D → Ranked (V++D) → Local V h b c S →
    Under Floor.F (V++D++S++E) → Ranked (V++D++S++E)

theorem Local.extend (a : Local V h b c S) (ad : V.length+1=b) (hi : 3<b) (bc : b≤c)
    (eq : c+S.length=i) (y : Mobile (Bound OnLocal) c i E) :
    Local V h b c (S++E) := by
  have p := a.1
  refine ⟨by rw [List.length_append];omega,fun d=>?_⟩
  have f : At c i (sh c d) := ⟨(Move.shift (by omega) d).after (by omega),
    by simp [sh];omega,by simp [sh,show ¬i<c by omega];omega⟩
  have t := (y.2 _ f).2
  rw [show sh c d c=c+d from if_neg (by omega),show sh c d i=i+d from if_neg (by omega)] at t
  rw [tr_add]
  constructor
  · intro r hr
    exact (List.mem_append.mp hr).elim ((a.2 d).1 r) (t.1.inner (by omega : b≤c+d) (by omega) h r)
  intro D sz z r u
  rw [←List.append_assoc] at u ⊢
  exact t.2 _ _ _ _ _ ad hi sz (by rw [tr_len];omega) z r (a.shift _) u

theorem Local.many (a : Local V h b c S) (ad : V.length+1=b) (hi : 3<b) (bc : b≤c)
    (eq : c+S.length=i) (y : Mobile (Bound OnLocal) c i E) (n) :
    Local V h b c (S++copies i E n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using a
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact ih.extend ad hi bc (by rw [List.length_append,copies_len];omega)
      (slide y (by omega) (by have := a.1;omega) _)

theorem local_done (c i) : OnLocal c i [pt c i] := by
  intro V D S h b ad hi eq l z r a u
  have g := AstraA9.under_floor _ u
  have br := limit_branch fun m=>(node_run (by omega : 3≤c) g.valid m).2
  apply br.iff_rank.mpr
  intro m
  have child := sub u (under_call (br.call m))
  have sz : c-1=(V++D).length := by simp;omega
  rw [sz,List.take_left,List.drop_left] at child ⊢
  exact a.repeat ad hi eq z r _ child

theorem local_step (c i E) (e : Next (Bound OnLocal) c i E) : OnLocal c i E := by
  intro V D S h b ad hi eq l z r a u
  have g := AstraA9.under_floor _ u
  obtain ⟨q,br,out⟩ := e (V++D++S) (by simp;omega) g.valid g.stable
  apply br.iff_rank.mpr
  intro m
  have child := sub u (under_call (br.call m))
  obtain ⟨F,n,x,y⟩ := out m
  rw [x,List.append_assoc] at child ⊢
  exact ((a.many ad hi (by omega) l y (n+1)).get eq z r child).2

theorem local_action (a : Local V h b c S) (hh : 3<h) (hb : h<b) (ad : V.length+1=b)
    (eq : b+D.length=c) (z : Enclosed h b D) (r : Ranked (V++D))
    (l : c+S.length=i)
    (u : Under Floor.F (V++D++S++tr (action h b i c) D)) :
    Ranked (V++D++S++tr (action h b i c) D) := by
  have g := AstraA9.under_floor _ (floor_pre u
    ((List.prefix_append ..).trans (List.prefix_append ..)) (by simp;omega : 2≤(V++D).length))
  have y := enclosed_ind OnLocal local_done local_step hh hb ad z g.valid g.stable r
  have ci : c< i := by have := a.1;omega
  let f := action h b i c
  have up (x) (q : b≤x) : f x=x+(i-b) := by unfold f action;split_ifs <;> omega
  have lo : f h=c := by simp [f,action,hb]
  have hi : f b=i := by rw [up _ le_rfl];omega
  have k : At h b f := ⟨⟨fun _ _=>if_pos (by omega),by omega,by rw [hi];exact up⟩,
    by omega,by omega⟩
  have t := (y.2 f k).2.2
  rw [lo,hi] at t
  exact t _ _ _ _ _ ad (by omega) eq l z r a u

#print axioms Local.shift
#print axioms Local.get
#print axioms floor_pre
#print axioms Local.repeat
#print axioms Enclosed.inner
#print axioms Local.extend
#print axioms Local.many
#print axioms local_done
#print axioms local_step
#print axioms local_action
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
