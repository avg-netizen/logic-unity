import LogicUnity.Lanes.AstraA9.FixedRoot
import LogicUnity.CrossRepo.RawFloorDeadCap

/-! The initial translated entry is terminal whenever it occurs below F. -/
namespace LogicUnity.Lanes.AstraA9
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo RawBLPWellFormed RawRelativeClosure RawTransientClosure
open RawCallOrder (StepR rawStep)
open LogicUnity.Lanes.AstraA7 (Floor.F)
variable {P Q : Pat}

def firstEntry := frame base 0 1 2 3++[w4 3 4 5]

private theorem small_M (g : G P) (c : Raw.case P=.M) (m : M P=some Q)
    (l : P.length≤5) (pre : P.dropLast <+: firstEntry) : Q.length≤5 := by
  cases g with
  | @cap U x y z i b d v =>
    simp only [List.length_append,List.length_singleton] at l
    have := b.size
    have eq := b.starts.eq_of_length (by change 2=U.length;omega)
    subst U
    obtain rfl : i=3 := d.symm
    have : z≤2 := v.le
    obtain ⟨rfl,rfl,rfl⟩ := v.low b (by have := v.ord b;omega)
    have e : M (frame base 0 1 2 3++[w7 0 1 2 3])=some firstEntry := by decide
    erw [e] at m
    obtain rfl := Option.some.inj m
    decide
  | plain b =>
    cases b with
    | base => contradiction
    | @snoc U t b a =>
      simp only [List.length_append,List.length_singleton] at l
      rw [List.dropLast_concat] at pre
      have low {x y z} (v : Live U (.level x y z)) : x=0 ∧ y=1 ∧ z=2 := by
        rcases v.levelInfo b with ok|⟨_,_,_,_,_,w,r⟩
        · exact ok
        have := r.edgeOrd w
        have := v.ord b
        have : z≤U.length := v.le
        omega
      cases a with
      | entry e v =>
        have := v.edgeOrd b
        obtain rfl := Option.some.inj (m.symm.trans (M_entry b v e c).1)
        simp only [span,List.length_append,List.length_map,List.length_take,List.length_drop]
        omega
      | root e v =>
        obtain ⟨rfl,rfl,rfl⟩ := low v
        exact ((AstraA8.root_case b.starts).1 c).elim
      | @node x y z j k d v a _ =>
        obtain ⟨rfl,rfl,rfl⟩ := low v
        obtain ⟨B,rfl⟩ := b.starts
        rw [show w6 0 1 2 j k=nodeRow j k by simp [w6,nodeRow,show j≠0 by omega],
          case_node,if_neg (by omega)] at c
        contradiction
      | @pair z i d t =>
        obtain ⟨A,x,y,rfl⟩ := t
        obtain ⟨w,h,v⟩ := b.rootEnd
        have := w.size
        have ix : i≤3 := by
          by_contra! hi
          have eq := (List.prefix_iff_eq_take.mp pre)
          rw [d,show i=4 by omega] at eq
          change _=base++[w5 0 1 2 3]++[w6 0 1 2 3 4] at eq
          have bad := (List.append_singleton_inj.mp eq).2
          simp [w6,w5] at bad
        rw [M_pair w v h] at m
        obtain rfl := Option.some.inj m
        simp only [frame,List.length_append,List.length_singleton];omega

private theorem small_limit (v : Valid P) (c : Raw.case P=.limit) {n : ℕ}
    (e : rawStep P n=some Q) (l : P.length≤5) (pre : P.dropLast <+: firstEntry)
    (out : firstEntry <+: Q) : False := by
  obtain ⟨Y,a,rfl,lo,hi⟩ := limit_node v c
  rw [node_step v lo hi n] at e
  obtain rfl := Option.some.inj e
  rw [List.dropLast_concat] at pre
  simp only [List.length_append,List.length_singleton] at l
  have t := List.prefix_iff_eq_take.mp pre
  have p : Y.take (a-1)++copies a (Y.drop (a-1)) 2 <+:
      Y.take (a-1)++copies a (Y.drop (a-1)) (2^(n+1)) :=
    (List.prefix_append_right_inj _).mpr (RawLimitCofinal.copies_prefix _ _
      (by rw [pow_succ];have := Nat.two_pow_pos n;omega))
  have h : a≤4 := by omega
  have j : 3≤Y.length := by omega
  have k : Y.length≤4 := by omega
  rcases List.prefix_or_prefix_of_prefix p out with d|d <;>
    rw [t] at d <;> interval_cases a <;> interval_cases Y.length <;> first | omega | (revert d; decide)

theorem firstEntry_terminal (u : Under Floor.F P) (p : firstEntry <+: P) :
    P=firstEntry := by
  induction u with
  | self => revert p;decide
  | pre _ sub _ ih =>
    exact (sub.eq_of_length_le (by rw [ih (p.trans sub)];exact p.length_le)).trans
      (ih (p.trans sub))
  | @step X Y a s ih =>
    have g := under_floor _ a
    have q := RawStablePrefixAccess.stable_step_prefix g.valid g.stable s
    have bound : X.length≤5 := by
      by_contra! bad
      have eq := ih ((List.prefix_of_prefix_length_le p q (by
        rw [List.length_dropLast];change 5≤_;omega)).trans (List.dropLast_prefix _))
      rw [eq] at bad;contradiction
    have pre := List.prefix_of_prefix_length_le q p (by
      rw [List.length_dropLast];change _≤5;omega)
    apply (p.eq_of_length_le _).symm
    change Y.length≤5
    obtain ⟨n,e⟩ := s
    cases c : Raw.case X with
    | zero => simp [rawStep,c] at e
    | del | successor =>
      obtain ⟨_,rfl⟩ := (show n=0 ∧ X.dropLast=Y by simpa [rawStep,c] using e)
      rw [List.length_dropLast];omega
    | limit => exact (small_limit g.valid c e bound pre p).elim
    | M => exact small_M g c (show n=0 ∧ M X=some Y by simpa [rawStep,c] using e).2 bound pre

theorem deadCap_excluded :
    ¬ Under Floor.F RawFloorDeadCap.book ∧
    ¬ Under Floor.F (RawFloorDeadCap.book++[w4 6 8 9]) ∧
    ¬ Under Floor.F RawFloorDeadCap.capped := by
  refine ⟨fun u=>?_,fun u=>?_,fun u=>?_⟩ <;>
    have bad := firstEntry_terminal u (by decide) <;> revert bad <;> decide

#print axioms firstEntry_terminal
#print axioms deadCap_excluded
end LogicUnity.Lanes.AstraA9
