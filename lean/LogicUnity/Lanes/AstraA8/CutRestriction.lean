import LogicUnity.Lanes.AstraA8.SeparatedCuts

/-! Restriction at the old argument. A failed restriction pays for the
actual linked prefix by a strict test below the old input. Otherwise
the additional argument can be tested in isolation, with the entire
successful image retained. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {x y : Checked} {o : Op} {B D W : Pat} {t q : R}

theorem Spaced.origin (e : Spaced y x) (l : Link y.op y.arg t W q) :
    ∃ r∈x.arg, src r≤x.op.H.length ∧ src r=src t ∧ hd r=hd t ∧ stamp r=stamp t ∧
      src q=y.op.f (src r) ∧ hd q=y.op.f (hd r) := by
  have p : (src t,hd t,stamp t)∈x.profile := by
    rw [e.2.1]
    exact mem_profile.mpr ⟨t,l.1,l.2.1,rfl,rfl,rfl⟩
  obtain ⟨r,m,b,s,h,g⟩ := mem_profile.mp p
  exact ⟨r,m,b,s,h,g,by rw [s];exact l.data.2.1,by rw [h];exact l.data.2.2.1⟩

theorem Stationary.insert (e : Stationary y x) :
    Insert (x.op.K.length+1) x.output (y.op.K.length-x.op.K.length) (y.op.out x.arg) := by
  have f := e.1.1
  have h := f.2.2.2.1
  have k := f.1.2.2.2.1
  have le := k.length_le
  refine ⟨?_,?_,?_⟩
  · rw [Checked.output,Op.out,Nat.add_sub_cancel,List.take_left]
    exact k.trans (List.prefix_append ..)
  · rw [x.out_len,Op.out,List.length_append,List.length_map];omega
  rw [Checked.output,Op.out,Op.out,Nat.add_sub_cancel,
    show x.op.K.length+1+(y.op.K.length-x.op.K.length)-1=y.op.K.length by omega,
    List.drop_left,List.drop_left,List.map_map]
  apply List.map_congr_left
  intro r mr
  simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro i mi
  simp only [Function.comp_apply,sh]
  by_cases l : i≤x.op.H.length
  · have b := x.test.ren.low (x.test.supported r mr i mi) l
    rw [if_pos (by omega),e.2 i l]
  have a := x.test.ren.le
  rw [x.test.ren.shift i (by omega),y.test.ren.shift i (by rw [←h];omega),←h,
    if_neg (by omega)]
  omega

def restrictOp (o : Op) : Op := {o with accept:=fun _=>True}

theorem test_restrict (v : Test o (B++D)) (s : Six (o.out (B++D))) :
    Test (restrictOp o) B ∧ Six (o.out B) := by
  have u := v.valid
  have c := v.clean
  have a := v.ranked
  rw [←List.append_assoc] at u c a
  have b := v.left.trans (List.prefix_append _ B)
  have sb : Six (o.out B) := six_closed.pre s
    ⟨D.map (mapRow o.f),by simp [Op.out]⟩ (v.right.trans (List.prefix_append ..))
  exact ⟨⟨v.ren,v.left,v.right,v.start,trivial,fun _ m=>v.supported _
    (List.mem_append_left _ m),u.prefix b (List.prefix_append ..),clean_pre c (List.prefix_append ..),
    acc_pre u c a b (List.prefix_append ..),sb.1,sb.2.1⟩,sb⟩

theorem restrict_link (v : Test o (B++D)) (l : Link (restrictOp o) B t W q) :
    Link o (B++D) t W q := by
  obtain ⟨m,e,C,u,a,b,c,d,r,w,g,z,h,i,j,k,p,s,f,down,ok⟩ := l
  have sub : o.H++B<+:o.H++(B++D) := ⟨D,List.append_assoc ..⟩
  have path := (below_rank v.valid v.clean v.ranked
    (.pre .self sub (v.left.trans (List.prefix_append ..)))).2.2.2
  refine ⟨List.mem_append_left _ m,e,C,u,a,b,c,d,
    ReflTransGen.trans r path,w,g,z,h,i,j,k,p,s,f,?_,ok⟩
  have pre : Below (o.out (B++D)) ((restrictOp o).out B) :=
    .pre .self ⟨D.map (mapRow o.f),by simp [restrictOp,Op.out]⟩
      (v.right.trans (List.prefix_append ..))
  have aux {P Q U : Pat} (t : Below P Q) (u : Below Q U) : Below P U := by
    induction u with
    | self => exact t
    | pre _ p b ih => exact .pre ih p b
    | step _ e ih => exact .step ih e
  exact aux pre down

def afterOp (o : Op) (B : Pat) : Op :=
  ⟨o.H++B,o.out B,o.S,o.f,fun _=>True⟩

theorem test_after (v : Test o (B++D)) (a : A (o.out B)) :
    Test (afterOp o B) D ∧ (afterOp o B).out D=o.out (B++D) := by
  have e : (afterOp o B).out D=o.out (B++D) := by simp [afterOp,Op.out]
  have f := v.ren
  have b := f.baseLen
  have l := f.le
  refine ⟨⟨?_,v.left.trans (List.prefix_append ..),v.right.trans (List.prefix_append ..),a,
    trivial,fun _ m=>v.supported _ (List.mem_append_right _ m),
    by simpa only [afterOp,List.append_assoc] using v.valid,
    by simpa only [afterOp,List.append_assoc] using v.clean,
    by simpa only [afterOp,List.append_assoc] using v.ranked,
    e.symm ▸ v.target,e.symm ▸ v.pure⟩,e⟩
  simp only [afterOp,Op.out,List.length_append,List.length_map]
  exact ⟨by omega,by omega,f.small,f.fix,fun _ h=>f.high _ (by omega),
    fun _ h=>by rw [f.shift _ (by omega)];omega,f.lt⟩

theorem FixedCut.restrict (e : FixedCut y x) (bad : ¬A y.output) :
    (¬A (y.op.out x.arg) ∧
      ∃ t∈x.arg, ∃ W q V, Link y.op y.arg t W q ∧ Failure W q ∧
        W=y.op.K++V ∧ Piece x.input y.op.K.length V ∧
        ∃ a, Trial x.input y.op.K V a) ∨
    (A (y.op.out x.arg) ∧
      ∃ D, y.arg=x.arg++D ∧ D≠[] ∧
        let a := afterOp y.op x.arg
        Test a D ∧ a.H=x.input ∧ a.out D=y.output ∧
        ∃ t∈D, ∃ W q, Link a D t W q ∧ Failure W q ∧ y.op.out x.arg<+:W) := by
  obtain ⟨D,eq⟩ := e.2.2.2.2
  have h := e.2.2.2.1
  have v := y.test
  have s := y.six
  unfold Checked.output at bad
  rw [←eq] at v s bad
  by_cases ok : A (y.op.out x.arg)
  · right
    obtain ⟨w,g⟩ := test_after v ok
    obtain ⟨t,W,q,l,f⟩ := failed_link w (by rwa [g]) (by rwa [g])
    exact ⟨ok,D,eq.symm,fun ne=>bad (by rwa [ne,List.append_nil]),
      w,by simp only [afterOp,Checked.input,h],g.trans (congrArg y.op.out eq),t,l.1,W,q,l,f,l.data.1⟩
  left
  obtain ⟨w,u⟩ := test_restrict v s
  obtain ⟨t,W,q,l,f⟩ := failed_link w u ok
  obtain ⟨V,p,k⟩ := l.piece w
  have piece : Piece x.input y.op.K.length V := by rw [Checked.input,h];exact k
  have sw := six_closed.pre f.six (List.prefix_append ..) f.pre.starts
  change W=y.op.K++V at p
  rw [p] at sw
  exact ⟨ok,t,l.1,W,q,V,by rw [←eq];exact restrict_link v l,f,p,piece,
    piece.trial sw y.test.start⟩


theorem MovingName.supplier {i : ℕ} (e : MovingName i y x)
    (l : Link y.op y.arg t W q) :
    (src q=x.op.f (src t) ∧ hd q=x.op.f (hd t)) ∨
    (src t=i ∧ x.output.length<src q ∧
      (hd q=x.op.f (hd t) ∨ hd t=src t)) := by
  obtain ⟨r,m,ext,s,h,_,a,b⟩ := e.1.origin l
  have u := (row_mem x.test.valid (List.mem_append_right _ m)).choose_spec
  have hi := hd_src u
  obtain ⟨_,_,lt,f⟩ := e.2
  by_cases eq : src r=i
  · right
    refine ⟨s.symm.trans eq,by rwa [a,eq],?_⟩
    rcases hi.eq_or_lt with tie|sub
    · exact .inr (h.symm.trans (tie.trans s))
    exact .inl (by rw [b,←h,f _ (hi.trans ext) (by omega)])
  have ne : hd r≠i := by
    intro g
    have cap := x.test.ren.low (x.test.supported _ m _ (src_mem u)) ext
    have same := f _ ext eq
    have v := (row_mem y.test.valid (List.mem_append_right _ l.1)).choose_spec
    have d := y.test.ren.lt (y.test.supported _ l.1 _ (head_mem v))
      (y.test.supported _ l.1 _ (src_mem v)) (by omega)
    rw [←s,←h,g] at d
    rw [x.out_len] at lt
    omega
  left
  rw [a,b,←s,←h,f _ ext eq,f _ (hi.trans ext) ne]
  exact ⟨rfl,rfl⟩

/-- With K and f held fixed, minimize the failed restriction.
Only the old terminal itself can prevent strict input descent. -/
theorem FixedCut.project (e : FixedCut y x) (bad : ¬A (y.op.out x.arg)) :
    (∃ B t, x.arg=B++[t] ∧ Link y.op y.arg t (y.op.out B) (mapRow y.op.f t) ∧
      Failure (y.op.out B) (mapRow y.op.f t)) ∨
    ∃ B t, Test (restrictOp y.op) (B++[t]) ∧
      TransGen (StepR rawStep) (y.op.H++(B++[t])) x.input ∧
      Origin x.arg t ∧ src t≤x.op.H.length ∧
      Failure (y.op.out B) (mapRow y.op.f t) := by
  obtain ⟨D,eq⟩ := e.2.2.2.2
  have h := e.2.2.2.1
  have v := y.test
  have s := y.six
  rw [←eq] at v s
  obtain ⟨w,u⟩ := test_restrict v s
  let o := restrictOp y.op
  let E := fun p b g=>(p,b,g)∈x.profile
  let F := fun X=>∃ C, X=o.H++C ∧ Test o C ∧ Mark o.H.length o.S E C ∧
    Six (o.out C) ∧ ¬A (o.out C)
  have start : F x.input := by
    refine ⟨x.arg,by rw [Checked.input,h];rfl,w,⟨w.supported,?_⟩,u,bad⟩
    intro t m l
    exact mem_profile.mpr ⟨t,m,by rw [h];exact l,rfl,rfl,rfl⟩
  have pick : ∀ X, Acc (TransGen (StepR rawStep)) X → F X →
      ∃ Y, ReflTransGen (StepR rawStep) Y X ∧ F Y ∧
        ∀ Z, TransGen (StepR rawStep) Z Y → ¬F Z := by
    intro X ac
    induction ac with
    | intro X _ ih =>
      intro b
      by_cases m : ∀ Z, TransGen (StepR rawStep) Z X → ¬F Z
      · exact ⟨X,.refl,b,m⟩
      push Not at m
      obtain ⟨Z,d,f⟩ := m
      obtain ⟨Y,r,g,k⟩ := ih Z d f
      exact ⟨Y,r.trans d.to_reflTransGen,g,k⟩
  obtain ⟨_,path,⟨C,rfl,test,mark,full,no⟩,minimal⟩ :=
    pick _ (acc_transGen_iff.mpr x.test.ranked) start
  obtain ⟨B,t,rfl,l,f⟩ := direct test full no mark (by
    intro V d valid clean m six
    have a := acc_transGen_iff.mp ((acc_transGen_iff.mpr test.ranked).inv d)
    by_contra n
    exact minimal _ d ⟨V,rfl,⟨test.ren,test.left,test.right,test.start,trivial,m.1,
      valid,clean,a,six.1,six.2.1⟩,m,six,n⟩)
  rcases reflTransGen_iff_eq_or_transGen.mp path with same|down
  · symm at same
    change y.op.H++(B++[t])=x.op.H++x.arg at same
    rw [h,List.append_cancel_left_eq] at same
    left
    refine ⟨B,t,same.symm,?_,f⟩
    rw [←eq,←same]
    rw [←same] at v
    exact restrict_link v l
  have ext := l.2.1
  obtain ⟨r,m,_,a,b,c⟩ := mem_profile.mp (show (src t,hd t,stamp t)∈x.profile from
    mark.2 t l.1 ext)
  exact .inr ⟨B,t,test,down,⟨r,m,a,b,c⟩,by rw [h];exact ext,f⟩

#print axioms MovingName.supplier
#print axioms FixedCut.project
#print axioms Spaced.origin
#print axioms Stationary.insert
#print axioms test_restrict
#print axioms restrict_link
#print axioms test_after
#print axioms FixedCut.restrict
end LogicUnity.Lanes.AstraA8.Transform
