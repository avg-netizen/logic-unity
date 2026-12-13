import LogicUnity.Lanes.AstraA8.InsertExit

/-! A ranked stack of identical blocks followed by a partial last
block. The partial form also covers children of affine M calls. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}

def Replica (p : ℕ) (H K V : Pat) (d : ℕ) :=
  3≤p ∧ H.length+1=p ∧ K.length=H.length+d ∧
  (∃ U j, 1≤j ∧ V<+:U ∧ K=Blocks H U j ∧ d=U.length*j) ∧
  H++V<+:K ∧ Six K ∧ A K ∧ Six (placed K p d V)

theorem replica_whole (lo : 3≤p) (eq : H.length+1=p)
    (pos : 1≤j) (a : A (Blocks H V j)) (s : Six (Blocks H V (j+1))) :
    Replica p H (Blocks H V j) V (V.length*j) ∧
    placed (Blocks H V j) p (V.length*j) V=Blocks H V (j+1) := by
  subst p
  have e : placed (Blocks H V j) (H.length+1) (V.length*j) V=Blocks H V (j+1) :=
    rep_out (S:=fun _=>True)
  have sub : H++V<+:Blocks H V j := by
    conv_lhs => rw [←rep_first]
    exact (List.prefix_append_right_inj _).mpr (RawLimitCofinal.copies_prefix _ _ pos)
  have b : base<+:Blocks H V j := List.prefix_of_prefix_length_le s.1.starts
    (e ▸ (show Blocks H V j<+:placed (Blocks H V j) (H.length+1) (V.length*j) V from
      List.prefix_append ..)) (by change 2≤_;rw [Blocks,List.length_append];omega)
  refine ⟨⟨lo,rfl,by simp [Blocks,RawTransientClosure.copies_len],
    ⟨V,j,pos,List.prefix_refl _,rfl,rfl⟩,sub,?_,a,by rwa [e]⟩,e⟩
  rw [←e] at s
  exact six_closed.pre s (List.prefix_append ..) b

theorem replica_repeat (s : Six T) (a : A T) (lo : 3≤p) (le : p≤T.length)
    (out : Six (Repeated p T n)) (bad : ¬A (Repeated p T n)) :
    ∃ K d, Replica p (T.take (p-1)) K (T.drop (p-1)) d ∧
      placed K p d (T.drop (p-1))<+:Repeated p T n ∧ ¬A (placed K p d (T.drop (p-1))) := by
  let H := T.take (p-1)
  let U := T.drop (p-1)
  have h : H.length+1=p := by rw [List.length_take];omega
  have b : base<+:H := List.prefix_of_prefix_length_le s.1.starts (List.take_prefix ..)
    (by change 2≤H.length;omega)
  have e : Repeated p T n=Blocks H U (2^(n+1)) := by rw [Blocks,h];rfl
  rw [e] at out bad
  obtain ⟨j,pos,t,pre,no⟩ := rep_split (S:=fun _=>True) b
    (by rw [List.take_append_drop];exact s.1) (by rw [List.take_append_drop];exact s.2.1)
    (by rwa [List.take_append_drop]) (fun _ _ _ _=>trivial)
    (by intros;trivial) (by intros;trivial) out.1 bad
  rw [rep_out] at pre no
  have good := six_closed.pre out pre (b.trans (List.prefix_append ..))
  obtain ⟨r,eq⟩ := replica_whole lo h pos t.start good
  exact ⟨_,_,r,by rw [eq,e];exact pre,by rwa [eq]⟩

theorem Failure.replica (f : Failure W q) (kind : hd q<3 ∨ Affine (W++[q])) :
    ∃ H K V d, Replica (src q) H K V d ∧ W<+:K ∧
      Below (W++[q]) (placed K (src q) d V) ∧ ¬A (placed K (src q) d V) := by
  have lo : 3≤src q := by
    by_contra! l
    exact no_base_exit (by omega : src q≤2) f.bad
  have le : src q≤W.length := by
    have b := src_lt (rowAt_last f.six.1)
    rw [(rowAt_last f.six.1).own] at b;omega
  have s := six_closed.pre f.six (List.prefix_append ..) f.pre.starts
  by_cases low : hd q<3
  · obtain ⟨Q,g,bad⟩ : ∃ Q, StepR rawStep Q (W++[q]) ∧ ¬A Q := by
      by_contra! h
      exact f.fail (.intro _ h)
    obtain ⟨n,rfl⟩ := f.simple_child lo rfl (.inl low) g
    obtain ⟨K,d,r,pre,no⟩ := replica_repeat s f.start lo le (six_step f.six g) bad
    have wk := r.2.2.2.2.1
    rw [List.take_append_drop] at wk
    exact ⟨_,K,_,d,r,wk,.pre (.step .self g) pre (wk.trans (List.prefix_append ..) |>
      f.pre.starts.trans),no⟩
  have hi := not_lt.mp low
  obtain ⟨l,aff⟩ := (affine_snoc f.six.1).mp (kind.resolve_left low)
  have fit := bad_fit f.six.1 f.pre f.start f.fail hi
  have m := high_case f.six.1 hi fit
  have run := affine_M f.six.1 (clean_stable f.six.1 f.six.2.1) l aff
  have g : StepR rawStep (child W q) (W++[q]) := ⟨0,by simp [rawStep,m,run]⟩
  have bad : ¬A (child W q) := by
    intro ok
    apply f.fail
    refine Acc.intro _ ?_
    rintro Q ⟨k,hk⟩
    rwa [step_M m run hk]
  rw [src,if_neg low] at lo le ⊢
  have sub : spanRows W q<+:W.drop (cutLo q-1) := List.take_prefix ..
  have pre : W.take (cutLo q-1)++spanRows W q<+:W :=
    ⟨_,by rw [List.append_assoc,spanRows,List.take_append_drop,List.take_append_drop]⟩
  refine ⟨_,W,spanRows W q,W.length+1-cutLo q,
    ⟨lo,by rw [List.length_take];omega,by rw [List.length_take];omega,
      ⟨_,1,le_rfl,sub,by rw [rep_first,List.take_append_drop],by rw [List.length_drop];omega⟩,
      pre,s,f.start,six_step f.six g⟩,List.prefix_refl _,.step .self g,bad⟩

#print axioms replica_whole
#print axioms replica_repeat
#print axioms Failure.replica
end LogicUnity.Lanes.AstraA8.Transform

