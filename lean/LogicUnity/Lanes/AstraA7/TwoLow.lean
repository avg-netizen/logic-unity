import LogicUnity.Lanes.AstraA7.TwoRows
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open LogicUnity.Lanes.AstraA

theorem long_pred (l : LongTail P) (v : Valid P) (hi : 3≤ i) (bd : i≤P.length) :
    2≤predecessor P i := by
  have a := v.rows (i-1) (by omega)
  have z : i-3<(P.drop 2).length := by rw [List.length_drop];omega
  have w := l _ (List.getElem_mem z)
  simp only [List.getElem_drop,show 2+(i-3)=i-1 by omega] at w
  have := w.1
  rw [predecessor,List.getD_eq_getElem _ _ (by omega),fromEnd]
  by_cases e : P[i-1].1.length=4
  · rw [e];exact w.2 e
  have c := List.pairwise_iff_getElem.mp a.increasing
  have := c 0 1 (by omega) (by omega) (by omega)
  have := c 1 (P[i-1].1.length-3) (by omega) (by omega) (by omega)
  rw [List.getD_eq_getElem _ _ (by omega)]
  omega

def Six (i : ℕ) (t : R) := ∃ x y,2≤x ∧ x<y ∧ y< i ∧ t=([0,1,x,y,i,i+1],3)

theorem low_row (l : LongTail (U++[t])) (vu : Valid U) (v : Valid (U++[t]))
    (s : Stable (U++[t])) (lo : cutLo t<2) :
    t=rt (U.length+1) ∨ Six (U.length+1) t := by
  have u := rowAt_last v
  have ⟨len,mid⟩ := (l.snoc vu).2
  have st := u.step
  unfold StepAllowed at st
  have z := u.step_fits
  have c := List.pairwise_iff_getElem.mp u.increasing
  have a := c 0 1 (by omega) (by omega) (by omega)
  rw [cutLo,fromEnd,List.getD_eq_getElem _ _ (by omega)] at lo
  have e : t.1.length-(t.2+2)=1 := by
    by_contra ne
    have := c 1 (t.1.length-(t.2+2)) (by omega) (by omega) (by omega)
    omega
  simp only [e] at lo
  have bad : t.1.length≠4 := by
    intro r
    have := mid r
    rw [List.getD_eq_getElem _ _ (by omega)] at this;omega
  have x : t.1[0]=0 := by omega
  have y : t.1[1]=1 := by omega
  have own := u.own
  have next := u.next
  rw [fromEnd,List.getD_eq_getElem _ _ (by omega)] at own next
  have x2 := c 1 2 (by omega) (by omega) (by omega)
  rcases (show t.1.length=5 ∧ t.2=2 ∨ t.1.length=6 ∧ t.2=3 by omega) with ⟨n,k⟩|⟨n,k⟩
  · left
    have su : suitable t.1=true := by simp [suitable,n]
    obtain ⟨g,hi,_⟩ := gap_bounds u su
    have h := (RawStableCopy.triv_iff_predecessor v g (by simp;omega)).mp
      (by simpa using s [] t (by simp) su)
    have gl : gapLo t=1 := by rw [gapLo,k,List.getD_eq_getElem _ _ (by omega)];exact y
    have gh : gapHi t=2 := by
      by_contra ne
      have := long_pred l v (i:=gapHi t) (by omega) (by simp;omega)
      omega
    rw [gapHi,k,List.getD_eq_getElem _ _ (by omega)] at gh
    apply Prod.ext _ k
    apply List.ext_getElem n
    intro j hj _
    have p : t.1[3]=U.length+1 := by convert own using 2;omega
    have q : t.1[4]=U.length+1+1 := by convert next using 2;omega
    have hj' : j<5 := by omega
    interval_cases j <;> assumption
  have p : t.1[4]=U.length+1 := by convert own using 2;omega
  have q : t.1[5]=U.length+1+1 := by convert next using 2;omega
  have a3 := c 3 4 (by omega) (by omega) (by omega)
  right
  refine ⟨t.1[2],t.1[3],by omega,c 2 3 _ _ (by omega),by omega,Prod.ext ?_ k⟩
  apply List.ext_getElem n
  intro j hj _
  have hj' : j<6 := by omega
  interval_cases j <;> first | rfl | assumption

theorem long_pairs (i : ℕ) (b : 3≤ i) (n : ℕ) : ∀ r∈Named.pairs i n,Long r := by
  induction n with
  | zero => simp [Named.pairs]
  | succ n ih =>
    intro r h
    rw [Named.pairs,List.mem_append] at h
    rcases h with h|h
    · exact ih _ h
    simp [Named.pair] at h
    rcases h with rfl|rfl <;> simp [Long,nodeRow]
    omega

theorem long_bare (n : ℕ) : LongTail (Floor.bare n) := by
  change ∀ r∈(base++Named.pairs 3 n).drop base.length,Long r
  rw [List.drop_left]
  exact long_pairs _ le_rfl _

theorem long_paired (n : ℕ) : LongTail (paired n) := by
  unfold LongTail paired Named.prefix4
  rw [List.append_assoc,show 2=base.length by rfl,List.drop_left]
  intro r h
  rcases List.mem_append.mp h with h|h
  · simp at h
    rcases h with rfl|rfl <;> simp [Long,nodeRow,Named.fourth]
  exact long_pairs _ (by decide) _ _ h

#print axioms long_pred
#print axioms low_row
#print axioms long_pairs
#print axioms long_bare
#print axioms long_paired
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
