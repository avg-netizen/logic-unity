import LogicUnity.Lanes.AstraA8.RelativeCuts

/-! Compare each row after a frozen prefix on names from that prefix.
The order is strict at the largest differing name. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P K W Q B : Pat} {q r t : R} {i j k n p : ℕ} {x y z : Checked}

def Lower (k : ℕ) (r q : R) : Prop :=
  ∃ a∈q.1, a≤k ∧ a∉r.1 ∧ ∀ b∈r.1, a<b → b≤k → b∈q.1

def BoundedFrom (n k : ℕ) (q : R) (P : Pat) :=
  ∀ r∈P.drop n, Lower k r q

abbrev BoundedTail (k : ℕ) := BoundedFrom k k

/-- Only an actual read from the omitted part of the context can
invalidate a comparison made on a smaller set of names. -/
def ReadsGap (n k : ℕ) (P : Pat) :=
  ∃ W r, P=W++[r] ∧ src r≤n ∧ k<src r ∧ (hd r<3 ∨ k<hd r)

theorem Lower.irrefl : ¬Lower k q q := by
  rintro ⟨_,m,_,no,_⟩
  exact no m

theorem Lower.sub (h : Lower k t q) (s : ∀ x∈r.1, x≤k → x∈t.1) : Lower k r q := by
  obtain ⟨a,m,l,no,all⟩ := h
  exact ⟨a,m,l,fun u=>no (s _ u l),fun b u d e=>all b (s _ u e) d e⟩

theorem Lower.trans (g : Lower k r t) (h : Lower k t q) : Lower k r q := by
  obtain ⟨a,m,l,no,all⟩ := h
  obtain ⟨b,v,e,n,f⟩ := g
  rcases lt_or_ge b a with lt|le
  · exact ⟨a,m,l,fun u=>no (f _ u lt l),fun i mi d w=>all i (f i mi (lt.trans d) w) d w⟩
  have lt := le.lt_of_ne (by rintro rfl; contradiction)
  exact ⟨b,all b v lt e,e,n,fun i mi d w=>all i (f i mi d w) (lt.trans d) w⟩

theorem act_old (u : RowAt i r) (low : j<cutLo r) (hi : hd r≤act r j) (pos : 0<hd r) :
    hd r<act r j ∧ act r j∈r.1 := by
  have d : Dom r j := by
    intro _
    unfold act at hi
    rw [if_pos low] at hi
    cases e : apEntry r.1 r.2 j with
    | some y => exact ⟨y,rfl⟩
    | none => rw [e] at hi;exact False.elim (hi.not_gt pos)
  have lt : hd r≤j := by
    by_contra! l
    have b := cuts u
    have eq : act r j=j := act_eq u (by
      unfold apEntry; erw [if_neg (show ¬cutHi r<j by omega),if_pos l])
    omega
  have gt := act_band u d lt
  refine ⟨by omega,?_⟩
  obtain ⟨y,e⟩ := d low
  rw [act_eq u e] at gt ⊢
  have b := cuts u
  unfold apEntry at e
  erw [if_neg (show ¬cutHi r<j by omega),if_neg (not_lt.mpr lt),if_pos low] at e
  split at e
  · have a := Option.some.inj e
    rw [←a]
    have fit : r.1.idxOf j+r.2<r.1.length := by
      by_contra! short
      simp [List.getD,List.getElem?_eq_none short] at a
      omega
    rw [List.getD_eq_getElem _ _ fit]
    exact List.getElem_mem _
  contradiction

theorem BoundedFrom.pre (h : BoundedFrom n k q P) (p : Q<+:P) : BoundedFrom n k q Q := by
  intro r m
  exact h _ ((p.drop n).subset m)

theorem BoundedFrom.append (h : BoundedFrom n k q W) (l : n≤W.length)
    (a : ∀ r∈B, Lower k r q) : BoundedFrom n k q (W++B) := by
  rw [BoundedFrom,List.drop_append_of_le_length l]
  exact fun r m=>(List.mem_append.mp m).elim (h r) (a r)

theorem BoundedFrom.last (h : BoundedFrom n k q (W++[r])) (l : n≤W.length) : Lower k r q :=
  h _ (by rw [List.drop_append_of_le_length l];simp)

theorem BoundedFrom.copy (h : BoundedFrom n k q (W++[r])) (l : n≤W.length)
    (kn : k≤n) (safe : ¬ReadsGap n k (W++[r]))
    (u : RowAt (W.length+1) r) (hi : 3≤hd r) (fit : Fits r (spanRows W r)) :
    BoundedFrom n k q (W++(spanRows W r).map (mapRow (act r))) := by
  have pre := h.pre (List.prefix_append ..)
  apply pre.append l
  intro s m
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp m
  rcases le_or_gt (cutLo r) n with sm|big
  · apply Lower.trans _ (h.last l)
    have he : hd r≤cutLo r := head_le_cut u.increasing u.step_fits
    have small : hd r≤k := by
      by_contra! large
      apply safe
      refine ⟨W,r,rfl,?_⟩
      rw [src,if_neg (by omega)]
      exact ⟨sm,by omega,.inr large⟩
    have prop (b) (mb : b∈(mapRow (act r) t).1) (a : hd r≤b) (e : b≤k) :
        hd r<b ∧ b∈r.1 := by
      obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mb
      apply act_old u _ a (by omega)
      by_contra! z
      rw [act,if_neg (by omega),u.own] at e
      omega
    exact ⟨hd r,head_mem u,by omega,fun m=>(prop _ m le_rfl (by omega)).1.false,
      fun b mb d e=>(prop b mb d.le e).2⟩
  have sub : W.drop (cutLo r-1) <:+ W.drop n := by
    rw [show cutLo r-1=n+(cutLo r-1-n) by omega,←List.drop_drop]
    exact List.drop_suffix ..
  apply (pre t (sub.subset (List.mem_of_mem_take mt))).sub
  intro b mb le
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp mb
  rw [(external u (kn.trans_lt big) (fit.dom _ mt _ mx) le).1]
  exact mx

theorem BoundedFrom.repeat (h : BoundedFrom n k q (W++[([0,1,2,p,i,j],3)]))
    (kn : k≤n) (safe : ¬ReadsGap n k (W++[([0,1,2,p,i,j],3)]))
    (l : n≤W.length) (pos : 3≤p) (le : p≤W.length) (m : ℕ) :
    BoundedFrom n k q (W.take (p-1)++RawTransientClosure.copies p (W.drop (p-1)) m) := by
  have pre := h.pre (List.prefix_append ..)
  cases m with
  | zero => rw [RawTransientClosure.copies,List.append_nil];exact pre.pre (List.take_prefix ..)
  | succ m =>
    induction m with
    | zero => rw [RawTransientClosure.copies_one,List.take_append_drop];exact pre
    | succ m ih =>
      rw [RawTransientClosure.copies,←List.append_assoc]
      have b : W.length≤(W.take (p-1)++
          RawTransientClosure.copies p (W.drop (p-1)) (m+1)).length := by
        rw [List.length_append,List.length_take,RawTransientClosure.copies_len,
          List.length_drop,Nat.mul_succ]
        omega
      apply ih.append (l.trans b)
      intro r mr
      obtain ⟨t,mt,rfl⟩ := List.mem_map.mp mr
      have pull (a : ℕ) (ma : a∈(mapRow (sh p ((W.drop (p-1)).length*(m+1))) t).1)
          (low : a≤k) : a<p ∧ a∈t.1 := by
        obtain ⟨x,mx,rfl⟩ := List.mem_map.mp ma
        rw [sh,List.length_drop,Nat.mul_succ] at low ⊢
        split_ifs at low ⊢
        · exact ⟨by omega,mx⟩
        omega
      rcases le_or_gt p k with sm|big
      · apply Lower.trans _ (h.last l)
        exact ⟨p,by simp,sm,fun mp=>(pull _ mp sm).1.false,fun a ma d e=>
          ((pull _ ma e).1.asymm d).elim⟩
      have gt : n<p := by
        by_contra! le
        exact safe ⟨W,_,rfl,le,big,.inl (by change 0<3;omega)⟩
      have sub : W.drop (p-1) <:+ W.drop n := by
        rw [show p-1=n+(p-1-n) by omega,←List.drop_drop]
        exact List.drop_suffix ..
      exact (pre t (sub.subset mt)).sub fun a ma e=>(pull a ma e).2

theorem BoundedFrom.step (h : BoundedFrom n k q P) (s : Six P) (l : n<P.length)
    (kn : k≤n) (safe : ¬ReadsGap n k P) (go : StepR rawStep Q P) : BoundedFrom n k q Q := by
  obtain ⟨v,c,_⟩ := s
  obtain ⟨m,g⟩ := go
  have size : 2<P.length := by
    have := v.base_len
    by_contra! no
    exact step_zero (by simp [Raw.case,show P.length=2 by omega]) g
  cases e : Raw.case P with
  | zero => exact (step_zero e g).elim
  | del => rw [step_del e g];exact h.pre (List.dropLast_prefix _)
  | successor => rw [step_succ e g];exact h.pre (List.dropLast_prefix _)
  | limit =>
    obtain ⟨Y,a,rfl,pa,le⟩ := limit_node v e
    rw [node_step v pa le] at g
    cases g
    rw [nodeRow,if_neg (by omega)] at h safe
    exact h.repeat kn safe (by simp at l;omega) pa le _
  | M =>
    rcases nil_or_last P with rfl|⟨Z,r,rfl⟩
    · simp at size
    have t := rowAt_last v
    have vz : Valid Z := by simpa using v.dropLast size
    have a : 3≤hd r := by
      rcases c r (by simp) (by rw [t.own]; have := vz.base_len; omega) with
        ⟨i,j,rfl⟩|⟨p,i,j,pa,rfl⟩|high
      · exact ((root_case vz.starts).1 e).elim
      · unfold Raw.case at e
        rw [kind_concat (by have := vz.base_len; omega)] at e
        simp at e
        split_ifs at e
      · exact high.1
    have co : copied (Z++[r])≠none := by
      intro no
      unfold Raw.case at e
      rw [if_neg size.ne',if_pos no] at e
      contradiction
    have fit := fits_of_copy v a co
    rw [step_M e (m_run v (clean_pre c (List.prefix_append ..)) a fit) g]
    exact h.copy (by simp at l;omega) kn safe t a fit


theorem BoundedTail.step (h : BoundedTail k q P) (s : Six P) (l : k<P.length)
    (go : StepR rawStep Q P) : BoundedTail k q Q := by
  exact BoundedFrom.step h s l le_rfl (by rintro ⟨_,_,_,a,b,_⟩;omega) go

theorem BoundedTail.below (h : BoundedTail K.length q P) (s : Six P)
    (pre : K<+:P) (a : A K) (d : Below P Q) (bad : ¬A Q) : BoundedTail K.length q Q := by
  induction d with
  | self => exact h
  | pre reach p b ih =>
    have u := Below.six s reach
    exact (ih (fun ok=>bad (acc_pre u.1 u.2.1 ok b p))).pre p
  | step reach go ih =>
    have n := fun ok : A _=>bad (ok.inv go)
    obtain ⟨u,_,l,_⟩ := Below.live s pre a reach n
    exact BoundedTail.step (ih n) u l go

#print axioms Lower.irrefl
#print axioms Lower.sub
#print axioms Lower.trans
#print axioms act_old
#print axioms BoundedFrom.pre
#print axioms BoundedFrom.append
#print axioms BoundedFrom.last
#print axioms BoundedFrom.copy
#print axioms BoundedFrom.repeat
#print axioms BoundedFrom.step
#print axioms BoundedTail.step
#print axioms BoundedTail.below
end LogicUnity.Lanes.AstraA8.Transform
