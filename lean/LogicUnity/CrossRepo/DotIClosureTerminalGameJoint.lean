import LogicUnity.CrossRepo.DotIClosureTerminalGameInputs

namespace LogicUnity.CrossRepo.DotIClosureTerminalGame
open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks ImageCoreCofinalLift
open ImageCoreJumpThresholdAndReachCut
open DotIClosureSignedSplice DotIClosureRelativeReach DotIClosureShiftNative
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {p q r B t : Ω} {W : List Ω} {l : ℕ}
variable {F : Finset Ω} {A : Set Ω} {g : Ω→Ω}

/-- One actual map on an entire support (possibly infinite), with
only forward facts required. It fixes the entire indicated prefix. -/
def JointPositive (B t : Ω) (A : Set Ω) (g : Ω→Ω) : Prop :=
  (∀ x∈A,∀ y∈A,x<y→g x<g y) ∧
  (∀ x∈A,x<B→g x=x) ∧
  (∀ zs k,(∀ z∈zs,z∈A)→Fact zs k→Fact (zs.map g) k) ∧
  ∀ x∈A,g x<t

/-- A positive copy into an earlier roof of just one failed finite
test, fixing the pin prefix, preserves that failure. This is
one-way reflection of a specific witness, not a global Local law. -/
theorem failed_test_copy (J:FailedTest q W l F) (gJ:JointPositive B t A g)
    (sub:∀ z∈F,z∈A) (lo:∀ z∈W,z<B) (ne:W≠[])
    (tr:t≤r) (rq:r≤q) : ¬Refl (BelowR Fact r) W r l := by
  classical
  intro R
  have low:∀ z∈F.image g,z<r:=by
    intro z hz;obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hz
    exact (gJ.2.2.2 _ (sub _ hx)).trans_le tr
  obtain ⟨h,M,fix,pins,RF⟩:=R (F.image g) low
  have img (z) (hz:z∈F):g z∈F.image g:=Finset.mem_image_of_mem _ hz
  apply J.2 (h∘g)
  refine ⟨fun x hx y hy xy=>M _ (img _ hx) _ (img _ hy) (gJ.1 _ (sub _ hx) _ (sub _ hy) xy),?_,?_,?_⟩
  · intro x hx lowx
    have xB:x<B:=(lowx _ (List.getLast_mem ne)).trans (lo _ (List.getLast_mem ne))
    have eq:=gJ.2.1 _ (sub _ hx) xB
    exact (fix _ (img _ hx) (fun z hz=>eq.symm ▸ lowx _ hz)).trans eq
  · intro i a b Ha Hb hb
    have eq:=gJ.2.1 _ (sub _ hb) (lo _ (List.mem_of_getElem? Hb))
    have mb:b∈F.image g:=eq ▸ img _ hb
    change h (g b)=a
    rw [eq]
    exact pins _ _ _ Ha Hb mb
  · intro zs k V incl
    have P:Fact (zs.map g) k:=gJ.2.2.1 _ _ (fun z hz=>sub _ (incl _ hz)) V.1
    have P':BelowR Fact r (zs.map g) k:=⟨P,fun z hz=>low _ (by
      obtain ⟨x,hx,rfl⟩:=List.mem_map.mp (List.mem_of_getLast? hz)
      exact img _ (incl _ hx))⟩
    have T:=RF _ _ P' (by
      intro z hz;obtain ⟨x,hx,rfl⟩:=List.mem_map.mp hz;exact img _ (incl _ hx))
    rw [List.map_map] at T
    exact ⟨T.1,fun z hz=>(T.2 _ hz).trans_le rq⟩

/-- There are only countably many bounded rows if the whole
component is countable, independent of the roof or game rank. -/
theorem bounded_states_countable (small:(Set.Iio B).Countable) :
    {e : RowState Ω | BoundedRow p B e.1 e.2}.Countable := by
  classical
  let I:=Set.Iio B
  haveI : Countable I:=small.to_subtype
  let f : List I × ℕ→RowState Ω:=fun z=>(z.1.map Subtype.val,z.2)
  refine (Set.countable_range f).mono ?_
  intro e E
  have lift (W:List Ω) (lo:∀ z∈W,z<B):∃ V:List I,V.map Subtype.val=W := by
    induction W with
    | nil=>exact ⟨[],rfl⟩
    | cons x W ih=>
      obtain ⟨V,eq⟩:=ih (fun z hz=>lo _ (List.mem_cons.mpr (.inr hz)))
      exact ⟨⟨x,lo _ List.mem_cons_self⟩::V,by simp [eq]⟩
  obtain ⟨V,L⟩:=lift e.1 E.2.2
  refine ⟨(V,e.2),?_⟩
  change (V.map Subtype.val,e.2)=e
  rw [L]

/-- The actual countable compactness obstruction: from a fixed
certificate of a terminal limit failure, select a SINGLE countable
support (component plus one failed test per relevant Basic leaf).
It cannot be positively copied into ANY earlier roof while fixing
the component. If such a joint positive reflection principle were
available, it would settle bounded-head cofinal terminal continuity.
The theorem does not assert that principle. -/
theorem terminal_joint_obstruction (N:¬PosCoreI p) (Bq:reachBound reg p<q)
    (small:(Set.Iio (reachBound reg p)).Countable)
    (H:BoundedRow p (reachBound reg p) W l)
    (T:GameBad (reachBound reg p) q W l)
    (C:∀ t<q,∃ y,t<y ∧ y<q ∧ Fact (W++[y]) l) :
    ∃ A:Set Ω,A.Countable ∧ Set.Iio (reachBound reg p)⊆A ∧ A⊆Set.Iio q ∧
      ∀ t<q,∀ g,¬JointPositive (reachBound reg p) t A g := by
  classical
  let B:=reachBound reg p
  have lc:T.leaves.Countable:=(bounded_states_countable (p:=p) small).mono
    (fun e E=>(leaves_spec H T e E).1)
  haveI : Countable T.leaves:=lc.to_subtype
  have get (e:T.leaves):∃ F:Finset Ω,(∀ z∈F,z<q) ∧
    ((∀ y,B≤y→y<q→¬Basic (BelowR Fact y) y (e.1.1++[y]) e.1.2) ∨
      FailedTest q e.1.1 e.1.2 F ∨
      (e.1.2=3 ∧ e.1.1.length=5 ∧ FailedTest q (e.1.1.drop 3) 1 F)) := by
    obtain ⟨E,No⟩:=leaves_spec H T e.1 e.2
    by_cases pos:∃ y,B≤y ∧ y<q ∧ Basic (BelowR Fact y) y (e.1.1++[y]) e.1.2
    · obtain ⟨y,By,yq,J⟩:=pos
      obtain ⟨F,R,_,_,_,_⟩:=basic_drop_input yq.le
        (fun z hz=>(E.2.2 z hz).trans_le By) J No
      exact ⟨F,R.elim And.left (fun K=>K.2.2.1),.inr R⟩
    exact ⟨∅,by simp,.inl (fun y By yq J=>pos ⟨y,By,yq,J⟩)⟩
  choose F tests using get
  let A:Set Ω:=Set.Iio B∪ ⋃ e:T.leaves, (↑(F e):Set Ω)
  have As:A⊆Set.Iio q:=by
    intro z Z
    rcases Z with Z|Z
    · exact Z.trans Bq
    obtain ⟨e,E⟩:=Set.mem_iUnion.mp Z
    exact (tests e).1 _ E
  refine ⟨A,small.union (Set.countable_iUnion (fun e=>(F e).finite_toSet.countable)),Set.subset_union_left,As,?_⟩
  intro t tq g G
  obtain ⟨y,ty,yq,V⟩:=C _ (max_lt tq Bq)
  have Ty:t≤y:=(le_max_left _ _).trans ty.le
  have By:B<y:=(le_max_right _ _).trans_lt ty
  have all:∀ e∈T.leaves,¬Basic (BelowR Fact y) y (e.1++[y]) e.2 := by
    intro e E J
    let i:T.leaves:=⟨e,E⟩
    have sub:∀ z∈F i,z∈A:=fun z hz=>.inr (Set.mem_iUnion.mpr ⟨i,hz⟩)
    have HB:=(leaves_spec H T e E).1
    rcases (tests i).2 with K|K|K
    · exact K _ By.le yq J
    · exact failed_test_copy K G sub HB.2.2 (by
        intro eq;rw [eq] at HB;simp [BoundedRow] at HB) Ty yq.le (by simpa using J.2.1)
    · obtain ⟨eq,len,R⟩:=K
      change e.2=3 at eq
      change e.1.length=5 at len
      have L:=J.2.2 eq (by simp [len])
      rw [List.drop_append_of_le_length (by omega),List.dropLast_concat] at L
      exact failed_test_copy R G sub (fun z hz=>HB.2.2 _ (List.mem_of_mem_drop hz))
        (by intro em;change e.1.drop 3=[] at em;have E:=congrArg List.length em;simp [len] at E) Ty yq.le L.2
  obtain ⟨U,_⟩:=leaves_transfer T all
  obtain ⟨Q,_⟩:=restore_tree reg N By.le H U
  exact Q.sound.sound V

#print axioms failed_test_copy
#print axioms bounded_states_countable
#print axioms terminal_joint_obstruction
end LogicUnity.CrossRepo.DotIClosureTerminalGame
