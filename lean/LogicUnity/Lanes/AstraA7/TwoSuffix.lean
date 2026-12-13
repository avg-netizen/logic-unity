import LogicUnity.Lanes.AstraA7.TwoActual
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

theorem Need.location (n : Need P V h b Z p) (hb : h<b) :
    (Z=V ∧ p=h) ∨ (Z=V++[pt h b] ∧ p=b) ∨ b<p := by
  induction n with
  | start => exact .inl ⟨rfl,rfl⟩
  | lead => exact .inr (.inl ⟨rfl,rfl⟩)
  | pop _ _ ih | call _ _ _ _ ih => exact ih hb
  | @read U V Z t h b p x y v z _ ih =>
    have := v.base_len
    have a : 2≤y ∧ y<U.length+1 := by unfold ReadAt at z;omega
    have e := (assignment hb (show b<b+1 by omega)).mono a.2
    change rename h b (b+1) y<rename h b (b+1) (U.length+1) at e
    have g : b<rename h b (b+1) y := by unfold rename;split_ifs <;> omega
    exact .inr (.inr (by have := ih e;omega))

/-- Only addresses inside the translated history (and later blocks).
No reachability, syntax or branch premise has to be checked. -/
def SuffixTest (P : Pat) (h : ℕ) :=
  ∀ Z p,Need P (P++[rt h]) h (h+1) Z p → h+1<p → Ranked Z →
    ∀ m : ℕ,Ranked (Z.take (p-1)++copies p (Z.drop (p-1)) (2^(m+1)))

theorem suffix_iff (v : Valid P) (s : Stable P) (r : Ranked P)
    (hh : 3<h) (ad : P.length+1=h) (w : Valid (top P h)) (sw : Stable (top P h)) :
    Ask P h ↔ SuffixTest P h := by
  have sz : (seat P h).length+1=h+2 := by simp [seat];omega
  have pre : P <+: seat P h := (List.prefix_append ..).trans (List.prefix_append ..)
  have shape : largeCap h (h+1)=largeCap h (h+1) ∧ h=h ∧ h+2=h+1+1 := ⟨rfl,rfl,rfl⟩
  obtain ⟨ca,ma⟩ := big_copy ad pre sz w sw (Or.inl shape)
  let V := P++[rt h]
  let T := placed P V h (h+1)
  have a : Valid T := M_valid w ma
  have l : Stable T := raw_stable w sw ⟨0,by erw [rawStep,ca];exact ma⟩
  have u : V.length+1=h+1 := by simp [V];omega
  constructor
  · intro k Z p n hi rz
    have q := n.actual hh (by omega) u (.inl ⟨v,s⟩) a l
    have vz := (post a l q).1
    exact (limit_branch (fun m=>(node_run (p:=p) (by omega) vz m).2)).iff_rank.mp (k Z p n q rz)
  intro k Z p n q rz
  obtain ⟨vz,sz⟩ := post a l q
  rcases n.location (by omega) with ⟨rfl,hp⟩|⟨rfl,rfl⟩|hi
  · subst p
    change Ranked (V++[pt h (V.length+1)])
    change Valid (V++[pt h (V.length+1)]) at vz
    change Stable (V++[pt h (V.length+1)]) at sz
    rw [u] at vz sz ⊢
    unfold V at vz sz ⊢
    rw [List.append_assoc] at vz sz ⊢
    exact ((strong_root hh).child (pointer _ _) hh rfl).apply ad vz sz r
  · have e : (P++[rt h]++[pt h (h+1)]).length+1=h+2 := by simp;omega
    rw [e,List.append_assoc,List.append_assoc] at vz sz ⊢
    exact ((strong_root hh).child (child (pointer _ _) (pointer _ _) rfl) hh rfl).apply ad vz sz r
  exact (limit_branch (fun m=>(node_run (p:=p) (by omega) vz m).2)).iff_rank.mpr (k _ _ n hi rz)

theorem bo_suffix : Ranked Named.bo ↔
    ∀ n,Ranked (paired n) → SuffixTest (paired n) (5+2*n) := by
  rw [bo_requests]
  apply forall_congr'
  intro n
  obtain ⟨w,sw⟩ := post (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (bo_cap n).1
  exact forall_congr' fun r=>suffix_iff (Floor.pair_info n).1 (paired_stable n) r
    (by omega) (by rw [paired_history];exact (PairMoves.history_info n).1) w sw

theorem floor_suffix : Ranked Named.bo ↔
    ∀ n,Ranked (Floor.bare (n+1)) → SuffixTest (Floor.bare (n+1)) (5+2*n) := by
  rw [floor_requests]
  apply forall_congr'
  intro n
  obtain ⟨w,sw⟩ := post (valid_iff_syntax.mpr (by decide)) (stable_of_local (by decide)) (floor_cap n).1
  obtain ⟨_,v,s⟩ := bare_under (n+1)
  exact forall_congr' fun r=>suffix_iff v s r (by omega) (bare_call n).1 w sw

#print axioms Need.location
#print axioms suffix_iff
#print axioms bo_suffix
#print axioms floor_suffix
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
