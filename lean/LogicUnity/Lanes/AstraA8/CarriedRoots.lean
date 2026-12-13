import LogicUnity.Lanes.AstraA8.FloorFinish

/-! Any carried history supports arbitrarily many further roots.
This also pays a translated node pointing to the last root when the
receiving interval is a singleton. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e i j n : ℕ} {x y : Checked}


open LogicUnity.Lanes.AstraA (Named.bo Named.pair)
open LogicUnity.Lanes.AstraA7 (Floor.F Floor.bare Stages.startTape)
open LogicUnity.Lanes.AstraA7.Resumption (rt pt)
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform
open Two
open LogicUnity.Lanes.AstraA9 (w4 w5 w6 w7 frame double)
open RawRelativeClosure RawUnderExact
variable {h b k m : ℕ} {D U : Pat}

theorem carries_roots (hh : 3<h) (ad : V.length+1=h+1)
    (v : Valid U) (l : LongTail U) (a : Carries V h (h+1) U) (k : ℕ) :
    let X := U++RawTransientClosure.copies (U.length+1) [rt (U.length+1)] k
    Valid X ∧ LongTail X ∧ Carries V h (h+1) X := by
  have lo := v.base_len
  induction k with
  | zero => simpa only [RawTransientClosure.copies,List.append_nil] using And.intro v (And.intro l a)
  | succ k ih =>
    let X := U++RawTransientClosure.copies (U.length+1) [rt (U.length+1)] k
    have le : 2≤X.length := by simp [X];omega
    have e : mapRow (sh (U.length+1) ([rt (U.length+1)].length*k))
        (rt (U.length+1))=rt (X.length+1) := by
      simp [rt,mapRow,sh,X,RawTransientClosure.copies_len,show 2<U.length+1 by omega,
        show 1<U.length+1 by omega]
      omega
    simp only [RawTransientClosure.copies,←List.append_assoc,List.map_singleton,e]
    obtain ⟨vx,lx,ax⟩ := ih
    change Valid (X++[rt (X.length+1)]) ∧ LongTail (X++[rt (X.length+1)]) ∧
      Carries V h (h+1) (X++[rt (X.length+1)])
    refine ⟨valid_snoc vx ⟨by simp [rt,Increasing];omega,by simp [rt],rfl,rfl,
      by simp [StepAllowed,rt]⟩,?_,?_⟩
    · intro t m
      rw [List.drop_append_of_le_length le] at m
      rcases List.mem_append.mp m with m|m
      · exact lx _ m
      obtain rfl := List.mem_singleton.mp m
      simp [Long,rt]
    intro D c eq z rd u
    rw [image_snoc vx] at u ⊢
    exact root_output hh (by omega) ad eq z rd vx lx ax u

theorem carried_pointer (hh : 3<h) (ad : V.length+1=h+1)
    (v : Valid U) (l : LongTail U) (a : Carries V h (h+1) U)
    (rd : Ranked (V++[pt h (h+1)]))
    (u : Under Floor.F (Two.placed (U++[rt (U.length+1)]++[pt (U.length+1) (U.length+2)])
      V h (h+1))) :
    Ranked (Two.placed (U++[rt (U.length+1)]++[pt (U.length+1) (U.length+2)]) V h (h+1)) := by
  rw [show U.length+2=(U++[rt (U.length+1)]).length+1 by simp] at u ⊢
  have g := AstraA9.under_floor _ u
  have lo := v.base_len
  have w : Valid (U++[rt (U.length+1)]) :=
    valid_snoc v ⟨by simp [rt,Increasing];omega,by simp [rt],rfl,rfl,by simp [StepAllowed,rt]⟩
  have br := internal_read hh (by omega) ad w (by omega : 3≤U.length+1)
    (by simp) g.valid g.stable
  apply br.iff_rank.mpr
  intro m
  have path := under_trans u (under_call (br.call m))
  rw [spreadAt,Nat.add_sub_cancel,List.take_left,List.drop_left] at path ⊢
  exact (carries_roots hh ad v l a _).2.2 _ _ rfl ⟨[],by simp,by simp⟩ rd path

theorem PairStage.short_frame (s : PairStage P h j D c) (short : D.length≤1) :
    Ranked (frameAt (host P h++D) h c (j+1)) := by
  have eq := s.size
  have rd := s.receiver
  have u := s.lift.1
  have hi := s.high
  have ad := s.address
  have a := s.earlier j le_rfl
  have pre := List.prefix_append (frameAt (host P h++D) h c (j+1))
    (body (c+(3+2*j)) (c+(3+2*j)+1) (c+(3+2*j)+2) (Floor.bare (j+1)))
  have uf := floor_pre u pre (by simp [frameAt,frame])
  have d : D=[pt h (h+1)] := by
    obtain ⟨B,rfl,_⟩ := s.inside
    have e : B=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_append,List.length_singleton] at short;omega)
    simp [e]
  subst D
  subst c
  let U := Floor.bare (j+1)
  have v := (bare_under (j+1)).2.1
  have az : (host P h).length+1=h+1 := by simp [host,ad]
  have e : frameAt (host P h++[pt h (h+1)]) h (h+2) (j+1) =
      Two.placed (U++[rt (U.length+1)]++[pt (U.length+1) (U.length+2)]) (host P h) h (h+1) := by
    unfold frameAt frame runAt Two.placed
    rw [List.append_assoc U,image_add (by have := v.base_len;exact (show 1≤U.length by unfold U;omega))]
    rw [List.append_assoc _ [w5 _ _ _ _]]
    apply congrArg (fun B=>image (host P h++[pt h (h+1)]) (rename h (h+1) (h+2)) U++B)
    have n : U.length+1=5+2*j := (bare_call j).1
    rw [show U.length+2=5+2*j+1 by omega,n]
    simp [tr,w5,w6,mapRow,rename,rt,pt]
    split_ifs <;> omega
  erw [e] at uf ⊢
  exact carried_pointer hi az v (long_bare _) a rd uf

#print axioms carries_roots
#print axioms carried_pointer
#print axioms PairStage.short_frame
end LogicUnity.Lanes.AstraA8.Transform

