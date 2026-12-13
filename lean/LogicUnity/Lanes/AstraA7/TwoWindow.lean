import LogicUnity.Lanes.AstraA7.TwoAction
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

theorem possible (m : Raw.case P=.M) : copied P≠none := by
  intro no
  simp [Raw.case,no] at m;split at m <;> contradiction

theorem pair_rank (_v : Valid (V++[Stages.pair h b c])) (vv : Valid V) (rv : Ranked V)
    (m : Raw.case (V++[Stages.pair h b c])=.M → Ranked (V++[Stages.pair h b c])) :
    Ranked (V++[Stages.pair h b c]) := by
  have z : V.length≠1 := by
    have := vv.base_len;omega
  by_cases e : copied (V++[Stages.pair h b c])=none
  · obtain ⟨α,r⟩ := rv
    exact ⟨α,.del (by rw [Raw.case,if_neg (by simp;omega),if_pos e]) (by simpa using r)⟩
  apply m
  rw [Raw.case,if_neg (by simp;omega),if_neg e,Stages.pair,kind_concat z];simp

theorem from_two (v : Valid (V++[t])) (vv : Valid V) (s : Stable V)
    (m : Raw.case (V++[t])=.M) (head : hd t=0) (l : cutLo t=2) :
    ∃ U h b, U <+: V ∧ U.length+1=cutHi t ∧ 2≤h ∧ h<b ∧ b<V.length+1 ∧
      M (V++[t])=some (image V (rename h b (V.length+1)) U) := by
  have u := rowAt_last v
  have bd := cuts u
  have fit := Five.fits_of_copy v vv (by omega) (possible m)
  have cp := Five.copied_of_fits v vv (by omega) fit
  have ma := Five.scheduled v s cp (by
    intro r hr su mv
    obtain ⟨_,w⟩ := row_mem vv (sub_span hr)
    have := gap_two w su
    have := mv.2
    omega)
  let U := V.take (cutHi t-1)
  have len : U.length+1=cutHi t := by rw [List.length_take];omega
  have span : spanRows V t=U.drop 1 := by
    rw [spanRows,l,show U=V.take (cutHi t-1) by rfl,List.drop_take]
    rw [show cutHi t-1-1=cutHi t-2 by omega]
  have vu := vv.prefix (List.prefix_of_prefix_length_le vv.starts (List.take_prefix (cutHi t-1) V)
    (show base.length≤U.length by change 2≤_;omega)) (List.take_prefix ..)
  have mem : ([0,1,2,3],1)∈spanRows V t := by
    rw [span]
    obtain ⟨D,e⟩ := vu.starts
    unfold U;rw [←e];simp [base]
  have at0 := fit _ mem 0 (by simp)
  have at1 := fit _ mem 1 (by simp)
  have ab : 2≤act t 0 := l ▸ act_band u (fun _=>at0) head.le
  obtain ⟨x,ex⟩ := at0
  obtain ⟨y,ey⟩ := at1
  have ec := entry_affine u.increasing u.step_fits le_rfl bd.1.le
  rw [u.own,Nat.add_sub_cancel] at ec
  have a := apEntry_strict u.increasing u.step_pos u.step_fits (show 0<1 by decide) ex ey
  have b := apEntry_strict u.increasing u.step_pos u.step_fits (show 1<cutLo t by omega) ey ec
  rw [act_eq u ex] at ab
  refine ⟨U,x,y,List.take_prefix ..,len,ab,a,b,?_⟩
  have e : act t=rename x y (V.length+1) := by
    funext j
    rcases j with _|_|k
    · exact act_eq u ex
    · exact act_eq u ey
    rw [act,l,if_neg (by omega),u.own]
    simp [rename];omega
  rw [ma,e,span];rfl

theorem sub (k : Under P Q) (l : Under Q Z) : Under P Z := by
  induction l with
  | self => exact k
  | pre _ p b ih => exact .pre ih p b
  | step _ e ih => exact .step ih e

/-- The exact two-name action for any prefix ending just before the
upper cut. The old row 2 supplies the separate leading pair. -/
theorem window (v : Valid (V++[t])) (s : Stable (V++[t])) (r : Ranked V)
    (m : Raw.case (V++[t])=.M) (pre : U <+: V) (vu : Valid U)
    (hh : 0<h) (hb : h<b) (bc : b<c) (ad : V.length+1=c)
    (ma : M (V++[t])=some (image V (rename h b c) U)) :
    Ranked (V++[t]) ↔ Ranked (V++[Stages.pair h b c]) ∧ Boundary U V (rename h b c) := by
  have su := stable_prefix v s (pre.trans (List.prefix_append ..))
  obtain ⟨_,rk⟩ := r
  obtain ⟨β,_,u⟩ := below_prefix su vu.base_len pre rk
  have e : StepR rawStep (image V (rename h b c) U) (V++[t]) :=
    ⟨0,by erw [rawStep,m];exact ma⟩
  rw [transRank m ma,(assignment hb bc).action (by omega) hh vu su ⟨β,u⟩
    (M_valid v ma) (raw_stable v s e),image_base]

theorem cap_face (ad : U.length+1=a) (pre : U <+: V) (sz : V.length+1=c)
    (v : Valid (V++[t])) (s : Stable (V++[t])) (r : Ranked V)
    (shape : (t=largeCap h b ∧ a=h ∧ c=b+1) ∨ t=largeFace a h b c) :
    Ranked (V++[t]) ↔ Ranked (V++[Stages.pair h b c]) ∧ Boundary U V (rename h b c) := by
  obtain ⟨m,ma⟩ := big_copy ad pre sz v s shape
  have inc := (rowAt_last v).increasing
  have z : 2<a ∧ 2<h ∧ h<b ∧ b<c := by
    rcases shape with ⟨rfl,rfl,_⟩|rfl <;>
      simp [largeCap,largeFace,Increasing,List.pairwise_cons] at inc <;> omega
  have p := pre.trans (List.prefix_append V [t])
  have vu := v.prefix (List.prefix_of_prefix_length_le v.starts p (by change 2≤_;omega)) p
  exact window v s r m pre vu (by omega) z.2.2.1 z.2.2.2 sz ma

#print axioms possible
#print axioms pair_rank
#print axioms from_two
#print axioms sub
#print axioms window
#print axioms cap_face
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
