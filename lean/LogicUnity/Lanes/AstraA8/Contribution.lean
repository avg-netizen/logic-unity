import LogicUnity.Lanes.AstraA8.Consecutive

namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

/-- Keep the actual requested job at this link. -/
theorem Failure.edge (v : Test o V) (l : Link o V t T r) (f : Failure T r) :
    ∃ a, AtRow a o T r ∧ ¬Red a ∧ (∀ U, Test a U → Six (a.out U)) := by
  rcases f.nice with ⟨i,j,rfl⟩|⟨b,i,j,lo,rfl⟩|⟨hi,_⟩
  · exact (no_base_exit (p:=2) le_rfl f.bad).elim
  · obtain ⟨k,X,_,go,tk,pre,fail⟩ := limit_split (S:=fun _=>True) lo f.pre f.six.1
      (clean_pre f.six.2.1 (List.prefix_append ..)) f.start f.fail
      (fun _ _ _ _=>trivial) (by intros;trivial) (by intros;trivial)
    refine ⟨_,⟨V,t,X,v,l,.rep (k:=k) (S:=fun _=>True) lo rfl,go,?_⟩,
      fun red=>fail (red _ tk),?_⟩
    · intro U g
      rw [show U=T.drop (b-1) from g.allowed];exact pre
    intro U g
    rw [show U=T.drop (b-1) from g.allowed]
    exact six_closed.pre (six_step f.six go) pre tk.target.starts
  obtain ⟨test,s,no⟩ := f.copy hi
  have go := (copy_test f.pre f.six.1 f.six.2.1 f.start hi
    (bad_fit f.six.1 f.pre f.start f.fail hi)).2
  refine ⟨_,⟨V,t,_,v,l,.copy hi,go,?_⟩,fun red=>no (red _ test),?_⟩
  · intro U g
    rw [show U=spanRows T r from g.allowed]
  intro U g
  rw [show U=spanRows T r from g.allowed];exact s

theorem Failure.active (f : Failure T r) (early : Earlier (src r)) :
    Active (copyOp T r) := by
  have h := (f.wide early).1
  obtain ⟨t,W,q,l,b,g⟩ := f.beyond early
  obtain ⟨a,e,_⟩ := g.edge (f.copy h).1 l
  have u := rowAt_last f.six.1
  have bd := cuts u
  have le : 3≤cutLo r := h.trans (head_le_cut u.increasing u.step_fits)
  refine ⟨a,W,q,e,?_⟩
  change (T.take (cutLo r-1)).length+1<src q
  rw [List.length_take];omega

/-- The piece from the transported block has a strictly smaller
source. The other piece is the entire prefix interval from c. -/
theorem Slip.active (bad : Slip c P) (early : Earlier c) :
    ∃ o V T r C, Slide c o ∧ Test o V ∧ P=o.H++V ∧ Failure T r ∧
      JumpRequest (copyOp T r) o ∧ src r=c ∧ o.K.length<cutHi r ∧
      spanRows T r=o.K.drop (c-1)++C.map (mapRow o.f) ∧
      A (o.H++C) ∧ TransGen (StepR rawStep) (o.H++C) P := by
  obtain ⟨o,V,s,v,rfl,d,n⟩ := bad
  obtain ⟨t,T,r,l,f⟩ := failed_link v d n
  obtain ⟨sr,b⟩ := s.next v l f early
  have ec : Earlier (src r) := by rwa [sr]
  have h := (f.wide ec).1
  have go := (copy_test f.pre f.six.1 f.six.2.1 f.start h
    (bad_fit f.six.1 f.pre f.start f.fail h)).2
  have req : Request (copyOp T r) o := by
    refine ⟨V,t,T,r,_,v,l,.copy h,go,?_⟩
    intro U g
    rw [show U=spanRows T r from g.allowed]
  obtain ⟨B,e,_,x,g,lt,_⟩ := l.strict v
  let C := B.take (cutHi r-o.K.length-1)
  have pre : o.H++C <+: o.H++B := by
    exact ⟨B.drop (cutHi r-o.K.length-1),by rw [List.append_assoc];simp [C]⟩
  have bh := v.left.trans (List.prefix_append o.H C)
  have a := acc_transGen_iff.mp ((acc_transGen_iff.mpr v.ranked).inv lt)
  refine ⟨o,V,T,r,C,s,v,rfl,f,⟨.single req,f.active ec⟩,sr,b,?_,acc_pre x g a bh pre,?_⟩
  · have low := s.1.trans v.ren.le
    have pos : 3≤cutLo r := h.trans (head_le_cut (rowAt_last f.six.1).increasing (rowAt_last f.six.1).step_fits)
    rw [src,if_neg (by omega)] at sr
    rw [e,spanRows,Op.out,sr,List.drop_append_of_le_length (by omega),List.take_append,
      List.take_of_length_le (by rw [List.length_drop];omega),List.length_drop,
      show cutHi r-c-(o.K.length-(c-1))=cutHi r-o.K.length-1 by omega,←List.map_take]
  rcases pre.length_le.eq_or_lt with eq|short
  · rwa [pre.eq_of_length eq]
  exact (earlier x g a bh pre short).trans lt

#print axioms Slip.active
end LogicUnity.Lanes.AstraA8.Transform
