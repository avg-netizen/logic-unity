import LogicUnity.Lanes.AstraA7.TwoFloor
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

theorem singleton_leading (hh : 3<h) (hb : h<b) (ad : U.length+1=b)
    (v : Valid (U++[pt h b]++[Stages.pair h b (b+1)])) (s : Stable (U++[pt h b])) :
    Ranked (U++[pt h b]++[Stages.pair h b (b+1)]) ↔ Ranked (U++[pt h b]++[pt b (b+1)]) := by
  have e : tr (action h b (b+1) b) [pt h b]=[pt b (b+1)] :=
    Frames.image hh hb (b+1) b [] 0
  rw [(leading_call (c:=b+1) (pointer _ _) hh hb ad rfl v s).iff_rank,e,forall_const]

theorem restart_iff (x : Stock (N+1) V n) :
    let U := front V n
    let a := U.length+1
    let W := U++[rt a,Stages.pair 2 a (a+1)]++[pt a (a+2)]
    Ranked W →
    (Ranked (U++restart a) ↔ Ranked (W++[pt (a+2) (a+3)]) ∧
      Boundary U W (rename a (a+2) (a+3))) := by
  intro U a W r
  have z : 3<a := by
    have l := (head_pre x).length_le
    change 6≤U.length at l
    unfold a;omega
  have e : U++restart a=W++[largeCap a (a+2)] := by simp [restart,W]
  obtain ⟨_,v,s,ca,ma⟩ := restart_call x 0
  change Valid (U++restart a) at v
  change Stable (U++restart a) at s
  change Raw.case (U++restart a)=.M at ca
  change M (U++restart a)=some ((U++restart a).dropLast++tr (rename a (a+2) (a+3)) (U.drop 1)) at ma
  rw [e] at v s ca ma ⊢
  rw [List.dropLast_concat] at ma
  have p : U <+: W := (List.prefix_append ..).trans (List.prefix_append ..)
  have sz : W.length+1=a+3 := by simp [W,a]
  rw [cap_face (a:=a) rfl p sz v s r (Or.inl ⟨rfl,rfl,rfl⟩)]
  have w := M_valid v ma
  have sub : W++[Stages.pair a (a+2) (a+3)] <+: image W (rename a (a+2) (a+3)) U := by
    have vu := List.prefix_of_prefix_length_le v.starts (p.trans (List.prefix_append ..))
      (by change 2≤_;unfold a at z;omega)
    obtain ⟨D,l⟩ := vu
    rw [←l,image_add (U:=base) (by decide),image_base]
    exact List.prefix_append ..
  have wl := w.prefix (List.prefix_of_prefix_length_le w.starts sub
    (by change 2≤_;simp;omega)) sub
  exact and_congr_left' (singleton_leading z (by omega) (by simp [a]) wl
    (stable_prefix v s (List.prefix_append ..)))

#print axioms singleton_leading
#print axioms restart_iff
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
