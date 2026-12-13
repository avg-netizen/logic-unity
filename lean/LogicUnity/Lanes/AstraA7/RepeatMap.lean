import LogicUnity.Lanes.AstraA7.TwoSuffix
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

def spreadAt (U : Pat) (p k : ℕ) :=
  U.take (p-1)++copies p (U.drop (p-1)) k

theorem Assignment.spread (A : Assignment d f) (ad : V.length=d+1)
    (lo : 2≤p) (hi : p≤U.length+1) (k) :
    spreadAt (image V f U) (f p) k=image V f (spreadAt U p k) := by
  have eq : image V f U=image V f (U.take (p-1))++tr f (U.drop (p-1)) := by
    rw [←image_add (by rw [List.length_take];omega),List.take_append_drop]
  have sz : f p-1=(image V f (U.take (p-1))).length := by
    rw [A.up p lo,image_len (by rw [List.length_take];omega) ad,List.length_take];omega
  rw [spreadAt,eq,sz,List.take_left,List.drop_left,spreadAt,
    image_add (by rw [List.length_take];omega)]
  congr 1
  generalize U.drop (p-1)=B
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [RawTransientClosure.copies,RawTransientClosure.copies,tr_add,ih,tr_len]
    congr 1
    change tr _ (tr _ _)=tr _ (tr _ _)
    rw [tr_comp,tr_comp]
    congr 1
    funext x
    simp only [Function.comp_apply,sh,A.mono.lt_iff_lt]
    split
    · rfl
    · rw [A.up x (by omega),A.up (x+_) (by omega)];omega

theorem spread_step (lo : 3≤p) (v : Valid (U++[pt p i])) (m) :
    StepR rawStep (spreadAt U p (2^(m+1))) (U++[pt p i]) :=
  ⟨m,(node_run lo v m).2⟩

theorem spread_prefix (U : Pat) (p k : ℕ) :
    spreadAt U p k <+: spreadAt U p (2^(k+1)) :=
  (List.prefix_append_right_inj _).mpr (RawLimitCofinal.copies_prefix _ _
    (by have := Nat.lt_two_pow_self (n:=k+1);omega))

theorem spread_under (lo : 3≤p) (v : Valid (U++[pt p i])) (k) :
    Under (U++[pt p i]) (spreadAt U p k) := by
  have hi := (node_run lo v k).1
  have pr := spread_prefix U p k
  exact .pre (.step .self (spread_step lo v k)) pr
    (List.prefix_of_prefix_length_le (raw_call_valid v (node_run lo v k).2).starts pr
      (by change 2≤_;rw [spreadAt,List.length_append,List.length_take];omega))

theorem spread_strict (lo : 3≤p) (v : Valid (U++[pt p i])) (s : Stable (U++[pt p i]))
    (r : Ranked (U++[pt p i])) (k) :
    Relation.TransGen (StepR rawStep) (spreadAt U p k) (U++[pt p i]) := by
  have e := spread_step lo v k
  obtain ⟨w,l,r'⟩ := under_rank v s r (.step .self e)
  have a := spread_prefix U p k
  have hi := (node_run lo v k).1
  have sz : (spreadAt U p k).length < (spreadAt U p (2^(k+1))).length := by
    simp only [spreadAt,List.length_append,copies_len]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left
      (by have := Nat.lt_two_pow_self (n:=k+1);omega) (by rw [List.length_drop];omega)) _
  have d := RawStablePrefixAccess.complete_proper_prefix_strict w l r'
    (by rw [spreadAt,List.length_append,List.length_take];omega) sz
  rw [←List.prefix_iff_eq_take.mp a] at d
  exact d.tail e

theorem LongTail.spread (l : LongTail U) (lo : 3≤p) (hi : p≤U.length) (k) :
    LongTail (spreadAt U p k) := by
  unfold LongTail spreadAt
  rw [List.drop_append_of_le_length (by rw [List.length_take];omega)]
  intro r hr
  rcases List.mem_append.mp hr with a|a
  · exact take_long l _ _ a
  clear hr
  induction k with
  | zero => simp [RawTransientClosure.copies] at a
  | succ k ih =>
    rw [RawTransientClosure.copies,List.mem_append] at a
    rcases a with a|a
    · exact ih a
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp a
    have eq : U.drop (p-1)=(U.drop 2).drop (p-3) := by
      rw [List.drop_drop,show 2+(p-3)=p-1 by omega]
    rw [eq] at hq
    exact (l q (List.mem_of_mem_drop hq)).map (by intro x _ z;unfold sh;split <;> omega)

#print axioms Assignment.spread
#print axioms spread_step
#print axioms spread_prefix
#print axioms spread_under
#print axioms spread_strict
#print axioms LongTail.spread
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
