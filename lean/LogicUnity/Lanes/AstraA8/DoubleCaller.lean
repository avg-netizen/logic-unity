import LogicUnity.Lanes.AstraA8.Squares
import LogicUnity.Lanes.AstraA8.FiveFrontier

/-! Minimize the head under suffix duplication. A linked failure
then has to use both moving names of the six-entry step-two case. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {Z P H K T V W B : Pat} {r t q : R} {a b c p d e i j n : ℕ}

theorem Failure.moving (f : Failure W q) (cross : AllCrossings) :
    3≤hd q ∧ hd q<src q ∧ ¬Affine (W++[q]) := by
  have ok : ¬(hd q<3 ∨ Affine (W++[q])) := by
    intro kind
    obtain ⟨_,_,_,_,r,_,_,no⟩ := f.replica kind
    exact no (replicas_iff.mp cross _ _ _ _ _ r)
  push Not at ok
  refine ⟨ok.1,?_,ok.2⟩
  have u := rowAt_last f.six.1
  have le : hd q≤cutLo q := head_le_cut u.increasing u.step_fits
  rw [src,if_neg (not_lt.mpr ok.1)]
  refine lt_of_le_of_ne le ?_
  intro eq
  exact ok.2 ((affine_snoc f.six.1).mpr
    ⟨ok.1.trans le,fun _ _ z _=>by change z<hd q ∨ cutLo q≤z;omega⟩)

theorem in_caller (u : RowAt i q) (d : Dom q a) (h : hd q≤a) (l : a<cutLo q) :
    a∈q.1 := by
  obtain ⟨y,e⟩ := d l
  have bd := cuts u
  unfold apEntry at e
  erw [if_neg (show ¬cutHi q<a by omega),if_neg (not_lt.mpr h),if_pos l] at e
  by_contra no
  rw [if_neg no] at e
  contradiction

theorem two_moved (u : RowAt i q) (sz : q.1.length≤6)
    (da : Dom q a) (db : Dom q b) (h : hd q≤a) (ab : a<b) (l : b<cutLo q) :
    ∃ c d, q=([a,b,c,d,i,i+1],2) ∧ act q a=c ∧ act q b=d ∧
      ∀ z, Dom q z → a≤z → z<c → z=a ∨ z=b := by
  have six : q.1.length=6 := by
    by_contra ne
    have := Loose.single u (by omega) db l
    omega
  obtain ⟨s,k⟩ := q
  change s.length=6 at six
  obtain ⟨x,y,c,d,e,n,rfl⟩ : ∃ x y c d e n,s=[x,y,c,d,e,n] := by
    rcases s with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨n,_|⟨_,_⟩⟩⟩⟩⟩⟩⟩ <;> simp at six ⊢
  have eq : e=i := u.own
  have nx : n=i+1 := u.next
  subst e n
  have inc := u.increasing
  simp [Increasing,List.pairwise_cons] at inc
  have mb := in_caller u db (h.trans ab.le) l
  have ma := in_caller u da h (ab.trans l)
  simp at ma mb
  change x≤a at h
  have st : StepAllowed 6 k := u.step
  unfold StepAllowed at st
  rcases (show k=2 ∨ k=3 by omega) with rfl|rfl
  · change b<c at l
    have ea : x=a := by omega
    have eb : y=b := by omega
    subst x y
    refine ⟨c,d,rfl,?_,?_,?_⟩
    · simp [act,cutLo,apEntry,fromEnd,List.getD,show ¬d<a by omega,show a<c by omega]
    · simp [act,cutLo,apEntry,fromEnd,List.getD,show ¬d<b by omega,ab.not_gt,l,
        List.idxOf_cons_ne _ ab.ne]
    intro z dom lo up
    have m := in_caller u dom lo up
    simp at m
    omega
  change b<y at l
  omega

def SingleSlot (t : R) := (t.1.length=4 ∧ t.2=1) ∨ (t.1.length=6 ∧ t.2=3)

theorem single_donor (u : RowAt i t) (h : 3≤hd t) (lt : hd t<src t)
    (w : t.1.length≤6) (nice : Nice t)
    (gap : ∀ z∈t.1, hd t<z → z<src t → False) : SingleSlot t := by
  have ns : suitable t.1=false := by
    rcases nice with ⟨_,_,e⟩|⟨_,_,_,_,e⟩|v
    · rw [e] at h;contradiction
    · rw [e] at h;contradiction
    exact v.2
  rw [src,if_neg (not_lt.mpr h)] at lt gap
  have st := u.step
  unfold StepAllowed at st
  have len := u.step_fits
  have bound : t.1.length-(t.2+2)<t.1.length := by omega
  have idx : t.1.length-(t.2+2)=1 := by
    rw [hd,head_getD,cutLo,fromEnd,List.getD_eq_getElem _ _ (by omega),
      List.getD_eq_getElem _ _ bound] at lt gap
    by_contra ne
    have pos : 1<t.1.length-(t.2+2) := by
      by_contra! sm
      have e : t.1.length-(t.2+2)=0 := by omega
      simp [e] at lt
    exact gap _ (List.getElem_mem (l:=t.1) (n:=1) (by omega))
      (List.pairwise_iff_getElem.mp u.increasing _ _ _ _ (by omega))
      (List.pairwise_iff_getElem.mp u.increasing _ _ _ _ pos)
  have ne : t.1.length≠5 := by intro e;simp [suitable,e] at ns
  unfold SingleSlot
  omega

theorem Link.slot (l : Link (copyOp Z q) (spanRows Z q) t W r)
    (slot : SingleSlot t) : SingleSlot r := by
  have e := l.data.2.2.2
  obtain ⟨_,_,_,u,_,_,sig,_,_,_,_,_,_,rfl,_⟩ := l
  have step : u.2=t.2 := congrArg (fun s : Stamp=>s.2.1) sig
  unfold SingleSlot
  rw [e,show (mapRow (copyOp Z q).f u).2=t.2 from step]
  exact slot

theorem Failure.donor (f : Failure Z q) (cross : AllCrossings) :
    ∃ t W r, Link (copyOp Z q) (spanRows Z q) t W r ∧ Failure W r ∧
      hd t<src t ∧ src t<cutLo q ∧ (hd r<hd q ∨
        ∃ c d, q=([hd t,src t,c,d,Z.length+1,Z.length+2],2) ∧
          hd r=c ∧ src r=d ∧ SingleSlot t ∧ SingleSlot r) := by
  have hi := (f.moving cross).1
  obtain ⟨test,s,no⟩ := f.copy hi
  obtain ⟨t,W,r,l,g⟩ := failed_link test s no
  have u := rowAt_last f.six.1
  have le : hd q≤cutLo q := head_le_cut u.increasing u.step_fits
  have low : src t<cutLo q := by
    have e := l.2.1
    change src t≤(Z.take (cutLo q-1)).length at e
    rw [List.length_take] at e
    omega
  have ut := (row_mem f.pre (sub_span l.1)).choose_spec
  have se : src r=act q (src t) := l.data.2.1
  have he : hd r=act q (hd t) := l.data.2.2.1
  have lt : hd t<src t := by
    refine lt_of_le_of_ne (hd_src ut) ?_
    intro e
    exact (g.moving cross).2.1.ne (by rw [he,e,se])
  refine ⟨t,W,r,l,g,lt,low,or_iff_not_imp_left.mpr ?_⟩
  intro no
  have h : hd q≤hd t := by
    by_contra! sm
    rw [he,Loose.fix u sm] at no
    contradiction
  have dom : ∀ z∈t.1, Dom q z := test.supported _ l.1
  obtain ⟨c,d,eq,ha,sb,gap⟩ := two_moved u (f.six.2.2 _ (by simp))
    (dom _ (head_mem ut)) (dom _ (src_mem ut)) h lt low
  have lc : src t<c := by rw [eq] at low;exact low
  have slot : SingleSlot t := by
    refine single_donor ut (hi.trans h) lt (f.six.2.2 _ (List.mem_append_left _ (sub_span l.1)))
      (f.six.2.1 _ (List.mem_append_left _ (sub_span l.1)) ?_) ?_
    · have := src_lt ut
      omega
    intro z m x y
    have := gap z (dom _ m) x.le (y.trans lc)
    omega
  exact ⟨c,d,eq,he.trans ha,se.trans sb,slot,l.slot slot⟩

#print axioms Failure.moving
#print axioms in_caller
#print axioms two_moved
#print axioms single_donor
#print axioms Link.slot
#print axioms Failure.donor
end LogicUnity.Lanes.AstraA8.Transform
