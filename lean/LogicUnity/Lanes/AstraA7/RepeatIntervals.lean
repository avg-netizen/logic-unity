import LogicUnity.Lanes.AstraA7.RepeatBO
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

/-- One translated suffix at address i, followed by zero or more
enclosed blocks referring to i. -/
inductive Chunk (j : ℕ) (B : Pat) (i : ℕ) : Pat → Prop
  | seed (d : ℕ) : j+d=i → Chunk j B i (tr (sh j d) B)
  | add {T E : Pat} : Chunk j B i T → Enclosed i (i+T.length) E → Chunk j B i (T++E)

inductive Sequence (j : ℕ) (B : Pat) : Pat → Prop
  | nil : Sequence j B []
  | add {G T : Pat} : Sequence j B G → Chunk j B (j+G.length) T → Sequence j B (G++T)

variable {G H X : Pat}

/-- X bounds all the actual occurrences considered in the test. -/
def Reuse (X H : Pat) (j : ℕ) (B : Pat) (i : ℕ) (S : Pat) :=
  0<S.length ∧ ∀ d, Chunk j B (i+d) (tr (sh i d) S) ∧
    ∀ G : Pat,Sequence j B G → j+G.length=i+d → Ranked (H++G) →
      Under X (H++G++tr (sh i d) S) → Ranked (H++G++tr (sh i d) S)

theorem Reuse.shift (a : Reuse X H j B i S) (d) :
    Reuse X H j B (i+d) (tr (sh i d) S) := by
  refine ⟨by simpa using a.1,fun n=>?_⟩
  have e : sh (i+d) n ∘ sh i d=sh i (d+n) := by
    funext x;simp only [Function.comp_apply,sh];split_ifs <;> omega
  rw [tr_comp,e,Nat.add_assoc]
  exact a.2 _

theorem Reuse.get (a : Reuse X H j B i S) (g : Sequence j B G)
    (sz : j+G.length=i) (r : Ranked (H++G)) (u : Under X (H++G++S)) :
    Sequence j B (G++S) ∧ Ranked (H++G++S) := by
  have y := a.2 0
  rw [show tr (sh i 0) S=S from copies_one i S,Nat.add_zero,←sz] at y
  exact ⟨.add g y.1,y.2 _ g rfl r u⟩

theorem Reuse.repeat (a : Reuse X H j B i S) (v : Valid X) (s : Stable X) (l : 2≤H.length)
    (g : Sequence j B G) (sz : j+G.length=i) (r : Ranked (H++G)) (n)
    (u : Under X (H++G++copies i S n)) :
    Ranked (H++G++copies i S n) := by
  suffices Sequence j B (G++copies i S n) ∧ Ranked (H++G++copies i S n) from this.2
  induction n with
  | zero => simpa [RawTransientClosure.copies] using And.intro g r
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc (H++G)] at u
    rw [RawTransientClosure.copies,←List.append_assoc G,←List.append_assoc (H++G)]
    have pre := List.prefix_append (H++G++copies i S n) (tr (sh i (S.length*n)) S)
    have w := (post v s u).1
    obtain ⟨x,y⟩ := ih (.pre u pre (List.prefix_of_prefix_length_le w.starts pre
      (by change 2≤_;simp;omega)))
    rw [List.append_assoc H G] at y u ⊢
    exact (a.shift _).get x (by rw [List.length_append,copies_len];omega) y u

def OnReuse (i k : ℕ) (E : Pat) :=
  ∀ (X H G B S : Pat) j, Valid X → Stable X → 3<j → H.length+1=j → Sequence j B G →
    j+G.length=i → i+S.length=k → Ranked (H++G) → Reuse X H j B i S →
    Under X (H++G++S++E) → Ranked (H++G++S++E)

theorem Reuse.extend (a : Reuse X H j B i S) (v : Valid X) (s : Stable X)
    (hj : 3<j) (ad : H.length+1=j) (ji : j≤ i) (eq : i+S.length=k)
    (y : Mobile (Bound OnReuse) i k E) :
    Reuse X H j B i (S++E) := by
  have p := a.1
  refine ⟨by rw [List.length_append];omega,fun d=>?_⟩
  have f : At i k (sh i d) := ⟨(Move.shift (by omega) d).after (by omega),
    by simp [sh];omega,by simp [sh,show ¬k< i by omega];omega⟩
  have t := (y.2 _ f).2
  rw [show sh i d i=i+d from if_neg (by omega),show sh i d k=k+d from if_neg (by omega)] at t
  rw [tr_add]
  refine ⟨.add (a.2 d).1 (by rw [tr_len,show i+d+S.length=k+d by omega];exact t.1),?_⟩
  intro G g sz r u
  rw [←List.append_assoc] at u ⊢
  exact t.2 _ _ _ _ _ _ v s hj ad g sz (by rw [tr_len];omega) r (a.shift _) u

theorem Reuse.many (a : Reuse X H j B i S) (v : Valid X) (s : Stable X)
    (hj : 3<j) (ad : H.length+1=j) (ji : j≤ i) (eq : i+S.length=k)
    (y : Mobile (Bound OnReuse) i k E) (n) :
    Reuse X H j B i (S++copies k E n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using a
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact ih.extend v s hj ad ji (by rw [List.length_append,copies_len];omega)
      (slide y (by omega) (by have := a.1;omega) _)

theorem reuse_done (i k) : OnReuse i k [pt i k] := by
  intro X H G B S j v s hj ad g sz eq r a u
  have br := limit_branch fun m=>(node_run (by omega : 3≤ i) (post v s u).1 m).2
  apply br.iff_rank.mpr
  intro m
  have child := sub u (under_call (br.call m))
  have l : i-1=(H++G).length := by simp;omega
  rw [l,List.take_left,List.drop_left] at child ⊢
  exact a.repeat v s (by omega) g sz r _ child

theorem reuse_step (i k E) (e : Next (Bound OnReuse) i k E) : OnReuse i k E := by
  intro X H G B S j v s hj ad g sz eq r a u
  obtain ⟨w,t⟩ := post v s u
  obtain ⟨q,br,out⟩ := e (H++G++S) (by simp;omega) w t
  apply br.iff_rank.mpr
  intro m
  have child := sub u (under_call (br.call m))
  obtain ⟨F,n,x,y⟩ := out m
  rw [x,List.append_assoc] at child ⊢
  exact ((a.many v s hj ad (by omega) eq y (n+1)).get g sz r child).2

#print axioms Reuse.shift
#print axioms Reuse.get
#print axioms Reuse.repeat
#print axioms Reuse.extend
#print axioms Reuse.many
#print axioms reuse_done
#print axioms reuse_step
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
