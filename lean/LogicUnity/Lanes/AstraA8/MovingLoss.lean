import LogicUnity.Lanes.AstraA8.MovingCrossing

/-! The last creation of a long row has a prefix inside the
ranked context of the later caller. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

variable {d : ℕ}

theorem ShortTail.step (h : ShortTail n p d q P) (s : Six P)
    (size : n<P.length) (pos : 3≤p) (le : p≤n) (bar : BoundedTail n ([p],0) P)
    (go : StepR rawStep Q P) (m : r∈Q.drop n) (l : LongRow p d q r) :
    ∃ W t, P=W++[t] ∧ Crossing n p q t r W := by
  obtain ⟨v,c,_⟩ := s
  obtain ⟨a,g⟩ := go
  have big : 2<P.length := by omega
  have gap {W : Pat} {t : R} (u : RowAt (W.length+1) t)
      (b : BoundedTail n ([p],0) (W++[t])) (len : n≤W.length) :
      src t<p ∨ n<src t :=
    or_iff_not_imp_left.mpr fun ne=>(b.last len).singleton (src_mem u) (not_lt.mp ne)
  cases e : Raw.case P with
  | zero => exact (step_zero e g).elim
  | del =>
    rw [step_del e g] at m
    exact (h.pre (List.dropLast_prefix _) _ m l).elim
  | successor =>
    rw [step_succ e g] at m
    exact (h.pre (List.dropLast_prefix _) _ m l).elim
  | limit =>
    obtain ⟨Y,b,rfl,pa,fit⟩ := limit_node v e
    rw [node_step v pa fit] at g
    cases g
    have se : src (nodeRow b (Y.length+1))=b := by rw [nodeRow,if_neg (by omega)];rfl
    have z := gap (rowAt_last v) bar (by simp at size;omega)
    rw [se] at z
    have vy : Valid Y := by simpa using v.dropLast big
    obtain ⟨k,eq⟩ : ∃ k,2^(a+1)=k+1 := ⟨_,(Nat.sub_add_cancel
      (Nat.one_le_two_pow (n:=a+1))).symm⟩
    rw [eq] at m
    exact ⟨Y,_,rfl,(h.pre (List.prefix_append ..)).expand vy pos le
      (by simp at size;omega) pa fit se z m l (rowAt_last v)⟩
  | M =>
    rcases nil_or_last P with rfl|⟨Z,t,rfl⟩
    · simp at size
    have u := rowAt_last v
    have vz : Valid Z := by simpa using v.dropLast big
    have hi : 3≤hd t := by
      rcases c t (by simp) (by rw [u.own]; have := vz.base_len; omega) with
        ⟨i,j,rfl⟩|⟨p,i,j,pa,rfl⟩|high
      · exact ((root_case vz.starts).1 e).elim
      · unfold Raw.case at e
        rw [kind_concat (by have := vz.base_len; omega)] at e
        simp at e
        split_ifs at e
      · exact high.1
    have co : copied (Z++[t])≠none := by
      intro no
      unfold Raw.case at e
      rw [if_neg big.ne',if_pos no] at e
      contradiction
    have fit := fits_of_copy v hi co
    have len : n≤Z.length := by simp at size;omega
    rw [step_M e (m_run v (clean_pre c (List.prefix_append ..)) hi fit) g,
      List.drop_append_of_le_length len] at m
    have old := h.pre (List.prefix_append Z [t])
    rcases List.mem_append.mp m with a|a
    · exact (old r a l).elim
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp a
    exact ⟨Z,t,rfl,old.copy vz pos le len u hi fit (gap u bar len) mw l⟩

theorem ShortTail.survives (h : ShortTail n p d q P) (lost : ¬ShortTail n p d q Q)
    (sub : P<+:W) (next : Q<+:W) : P<+:Q ∧ P.length<Q.length := by
  have lt := lt_of_not_ge (fun le=>lost (h.pre (List.prefix_of_prefix_length_le next sub le)))
  exact ⟨List.prefix_of_prefix_length_le sub next lt.le,lt⟩

def NewLong (K P Q : Pat) (p d : ℕ) (q : R) :=
  ∃ W s V r, K<+:W ∧ W<+:Q ∧ W.length<Q.length ∧
    Below P (W++[s]) ∧ StepR rawStep V (W++[s]) ∧ Below V Q ∧
    ShortTail K.length p d q (W++[s]) ∧ r∈V.drop K.length ∧
    LongRow p d q r ∧ Crossing K.length p q s r W

theorem ShortTail.loss (h : ShortTail K.length p d q P)
    (s : Six P) (pre : K<+:P) (a : A K) (pos : 3≤p) (le : p≤K.length)
    (bar : BoundedTail K.length ([p],0) P)
    (path : Below P Q) (bad : ¬A Q) (lost : ¬ShortTail K.length p d q Q) :
    NewLong K P Q p d q := by
  induction path with
  | self => exact (lost h).elim
  | pre reach pr b ih =>
    have u := Below.six s reach
    obtain ⟨W,t,V,r,k,sub,_,d,g,l,w,m,f⟩ := ih (fun ok=>bad (acc_pre u.1 u.2.1 ok b pr))
      (fun c=>lost (c.pre pr))
    obtain ⟨keep,len⟩ := (w.pre (List.prefix_append ..)).survives lost sub pr
    exact ⟨W,t,V,r,k,keep,len,d,g,.pre l pr b,w,m,f⟩
  | @step U V reach go ih =>
    have n : ¬A U := fun ok=>bad (ok.inv go)
    obtain ⟨u,k,lt,_⟩ := Below.live s pre a reach n
    have sub := stable_step_prefix u.1 (clean_stable u.1 u.2.1) go
    by_cases ok : ShortTail K.length p d q U
    · obtain ⟨r,m,l⟩ := not_forall.mp lost |>.imp fun _ neg=>not_forall.mp neg
      have long := Classical.byContradiction l
      obtain ⟨W,t,rfl,c⟩ := ok.step u lt pos le (bar.below s pre a reach n) go m long
      rw [List.dropLast_concat] at sub
      obtain ⟨keep,len⟩ := (ok.pre (List.prefix_append ..)).survives lost sub (List.prefix_refl _)
      exact ⟨W,t,V,r,List.prefix_of_prefix_length_le k (List.prefix_append ..)
        (by simp at lt;omega),keep,len,reach,go,.self,ok,m,long,c⟩
    obtain ⟨W,t,Z,r,b,keep,len,l,g,d,w,m,f⟩ := ih n ok
    have kv := (List.prefix_of_prefix_length_le keep (List.dropLast_prefix U)
      (by rw [List.length_dropLast];omega)).trans sub
    obtain ⟨same,more⟩ := (w.pre (List.prefix_append ..)).survives lost kv (List.prefix_refl _)
    exact ⟨W,t,Z,r,b,same,more,l,g,.step d go,w,m,f⟩

#print axioms ShortTail.step
#print axioms ShortTail.survives
#print axioms ShortTail.loss
end LogicUnity.Lanes.AstraA8.Transform
