import LogicUnity.Lanes.AstraA7.UniformTest
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawPairWords (Word L ren blocks att names Clear)
open RawReplicaSweep
namespace Uniform
variable {h b c d i j k p n m : ℕ} {U V W D E F P Q S T : Pat} {f g : ℕ → ℕ}


def Strong (i : ℕ) (D : Pat) :=
  0<D.length ∧ ∀ d (U : Pat),U.length+1=i+d → Valid (U++tr (sh i d) D) →
    Stable (U++tr (sh i d) D) → Ranked U → Ranked (U++tr (sh i d) D)

theorem Strong.apply (x : Strong i D) (ad : U.length+1=i)
    (v : Valid (U++D)) (s : Stable (U++D)) (r : Ranked U) : Ranked (U++D) := by
  have eq : tr (sh i 0) D=D := (copies_one i D)
  have k := x.2 0 U ad
  rw [eq] at k
  exact k v s r

theorem Strong.shift (x : Strong i D) (d) : Strong (i+d) (tr (sh i d) D) := by
  refine ⟨by simpa using x.1,fun k A e u t=>?_⟩
  have f : sh (i+d) k ∘ sh i d=sh i (d+k) := by
    funext a; simp only [Function.comp_apply,sh];split_ifs <;> omega
  rw [tr_comp,f] at u t ⊢
  exact x.2 _ _ (by omega) u t

theorem Strong.repeat (x : Strong i D) (ad : U.length+1=i) (hi : 3< i) (n)
    (v : Valid (U++copies i D n)) (s : Stable (U++copies i D n)) (r : Ranked U) :
    Ranked (U++copies i D n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using r
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc] at v s ⊢
    have pre := List.prefix_append (U++copies i D n) (tr (sh i (D.length*n)) D)
    have b := List.prefix_of_prefix_length_le v.starts pre
      (by change 2≤_;rw [List.length_append];omega)
    exact (x.shift _).apply (by rw [List.length_append,copies_len];omega)
      v s (ih (v.prefix b pre) (stable_prefix v s pre))

def Acts (i j : ℕ) (E : Pat) := ∀ U D : Pat,3< i → U.length+1=i → i+D.length=j →
  Strong i D → Valid (U++(D++E)) → Stable (U++(D++E)) → Ranked U → Ranked (U++(D++E))

theorem Strong.extend (x : Strong i D) (y : Mobile Acts i j E)
    (hi : 3< i) (ad : i+D.length=j) : Strong i (D++E) := by
  have p := x.1
  refine ⟨by rw [List.length_append];omega,fun d U l v s=>?_⟩
  rw [tr_add] at v s ⊢
  have a : At i j (sh i d) :=
    ⟨(Move.shift hi d).after (by omega),by simp [sh];omega,by simp [sh,show ¬j< i by omega];omega⟩
  have r := (y.2 _ a).2
  rw [show sh i d i=i+d from if_neg (by omega),show sh i d j=j+d from if_neg (by omega)] at r
  exact r U _ (by omega) l (by rw [tr_len];omega) (x.shift d) v s

theorem Strong.many (x : Strong i D) (y : Mobile Acts i j E)
    (hi : 3< i) (ad : i+D.length=j) (n) : Strong i (D++copies j E n) := by
  induction n with
  | zero => simpa [RawTransientClosure.copies] using x
  | succ n ih =>
    rw [RawTransientClosure.copies,←List.append_assoc]
    exact ih.extend (slide y hi (by have := x.1;omega) _) hi
      (by rw [List.length_append,copies_len];omega)

theorem acts (x : Live i j E) : Acts i j E := by
  apply x Acts
  constructor
  · intro i j U D hi l _ t v s r
    have br := read hi l v
    apply br.iff_rank.mpr
    intro m
    obtain ⟨v',s'⟩ := br.post v s m
    exact t.repeat l hi _ v' s' r
  intro i j E e U D hi l ad t v s r
  rw [←List.append_assoc] at v s ⊢
  obtain ⟨q,br,g⟩ := e _ (by rw [List.length_append];omega) v s
  apply br.iff_rank.mpr
  intro m
  obtain ⟨v',s'⟩ := br.post v s m
  obtain ⟨F,n,a,y⟩ := g m
  rw [a,List.append_assoc] at v' s' ⊢
  exact (t.many y hi ad (n+1)).apply l v' s' r

theorem Strong.child (x : Strong i D) (y : Good i j E) (hi : 3< i) (ad : i+D.length=j) :
    Strong i (D++E) :=
  x.extend ⟨y.1,fun _ a=>⟨(y.2 _ a).1,acts (y.2 _ a).2⟩⟩ hi ad

theorem strong_root (hi : 3< i) : Strong i [rt i] := by
  refine ⟨by simp,fun d U l v s r=>?_⟩
  have e : tr (sh i d) [rt i]=[rt (i+d)] := by
    simp [tr,rt,mapRow,sh,show 2< i by omega,show 1< i by omega,show 0< i by omega];omega
  rw [e] at v ⊢
  have b := List.prefix_of_prefix_length_le v.starts (List.prefix_append ..)
    (by change 2≤U.length;omega)
  have eq : Raw.case (U++[rt (i+d)])=.successor := by
    obtain ⟨T,e⟩ := b
    rw [←e,show rt (i+d)=nodeRow 0 (i+d) by rfl,case_node];rfl
  obtain ⟨α,u⟩ := r
  exact ⟨_,.succ eq (by simpa using u)⟩

theorem group_ranked (k : ℕ) (hi : 3< i) (ad : U.length+1=i)
    (r : Ranked U) (v : Valid (U++[rt i]++initialRows i (i+1) k))
    (s : Stable (U++[rt i]++initialRows i (i+1) k)) :
    Ranked (U++[rt i]++initialRows i (i+1) k) := by
  rw [List.append_assoc] at v s ⊢
  exact ((strong_root hi).child (initial_good _ _ _) hi rfl).apply ad v s r

#print axioms Strong.apply
#print axioms Strong.shift
#print axioms Strong.repeat
#print axioms Strong.extend
#print axioms Strong.many
#print axioms acts
#print axioms Strong.child
#print axioms strong_root
#print axioms group_ranked

end Uniform
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation
