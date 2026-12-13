import LogicUnity.Lanes.AstraA8.DoubleCaller

/-! Both required donors live in the original history, one in the
copied interval and one after it. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {Z P H K T V W B : Pat} {r t q : R} {a b c p d e i j n : ℕ}

variable {y v : R}

theorem Link.old_head (f : Failure Z q)
    (l : Link (copyOp Z q) (spanRows Z q) t W r)
    (m : y∈W.drop i) (lo : hd q≤hd y) (up : hd y<cutLo q) :
    y∈Z.drop i := by
  obtain ⟨_,_,B,_,_,_,_,s,_,_,_,_,rfl,_,_,_,vw,_⟩ := l
  change y∈(Z++B.map (mapRow (act q))).drop i at m
  have my := (row_mem vw (List.mem_of_mem_drop m)).choose_spec
  rw [List.drop_append] at m
  refine (List.mem_append.mp m).resolve_right ?_
  intro h
  obtain ⟨x,mx,e⟩ := List.mem_map.mp (List.mem_of_mem_drop h)
  have mem := head_mem my
  rw [←e] at mem
  obtain ⟨z,mz,ez⟩ := List.mem_map.mp mem
  rw [e] at ez
  have dom : Dom q z := s x (List.mem_append_left _ mx) _ mz
  have := external (rowAt_last f.six.1) up dom ez.le
  omega

theorem Failure.untied (g : Failure W r) (cross : AllCrossings)
    (l : Link (copyOp W r) (spanRows W r) y P v) (b : Failure P v)
    (low : src y<cutLo r) : src v≠cutLo r := by
  intro tie
  have hr := (g.moving cross).1
  obtain ⟨hv,lt,_⟩ := b.moving cross
  have se : src v=act r (src y) := l.data.2.1
  have eq : cutLo v=cutLo r := by rwa [src,if_neg (not_lt.mpr hv)] at tie
  have fit := bad_fit b.six.1 b.pre b.start b.fail hv
  obtain ⟨m,_,B,z,_,_,_,sup,_,_,_,_,rfl,rfl,_⟩ := l
  have stuck := stopped_any g.six.1 hr g.pre m low (se.symm.trans tie) sup b.six.1 eq fit
  exact lt.ne (stuck.trans tie.symm)

def FirstFailure (Z : Pat) (q : R) :=
  Failure Z q ∧ ∀ P v, Failure P v → hd q≤hd v ∧ (hd q=hd v → src q≤src v)

theorem FirstFailure.second (first : FirstFailure Z q) (cross : AllCrossings)
    (l : Link (copyOp Z q) (spanRows Z q) t W r) (g : Failure W r)
    (he : hd r=cutLo q) (slot : SingleSlot r) :
    ∃ y∈Z.drop (src r-1), hd q≤hd y ∧ hd y<cutLo q ∧ hd y<src y ∧
      ((src y<cutLo q ∧ hd q<hd y) ∨ (src y=cutLo q ∧ r.1.length=6)) := by
  obtain ⟨y,P,v,m,b,lt,low,alt⟩ := g.donor cross
  have drop : hd v<hd r := by
    apply alt.resolve_right
    rintro ⟨c,d,e,_⟩
    rw [e] at slot
    simp [SingleSlot] at slot
  have u := rowAt_last g.six.1
  have vr := (g.moving cross).1
  have cut : src r=cutLo r := if_neg (not_lt.mpr vr)
  have dy := (bad_fit g.six.1 g.pre g.start g.fail vr).dom _ m.1
  have uy := (row_mem g.pre (sub_span m.1)).choose_spec
  have hh : hd v=act r (hd y) := m.data.2.2.1
  have ss : src v=act r (src y) := m.data.2.1
  have le : hd r≤cutLo r := head_le_cut u.increasing u.step_fits
  obtain ⟨fix,small⟩ := external u (drop.trans_le le) (dy _ (head_mem uy)) hh.ge
  have min := first.2 P v b
  have old : y∈W.drop (src r-1) := by
    rw [cut]
    exact List.mem_of_mem_take m.1
  refine ⟨y,l.old_head first.1 old (by omega) (by omega),by omega,by omega,lt,?_⟩
  rcases lt_or_ge (src y) (hd r) with less|hi
  · have fs := Loose.fix u less
    left
    have hq := (first.1.moving cross).1
    have eq : src q=cutLo q := if_neg (not_lt.mpr hq)
    exact ⟨by omega,by omega⟩
  have dom := dy _ (src_mem uy)
  have eq : src y=hd r := by
    rcases slot with slot|slot
    · exact le_antisymm (Loose.single u (by omega) dom low) hi
    have mem := in_caller u dom hi low
    obtain ⟨j,hj,e⟩ := List.getElem_of_mem mem
    rw [cutLo,fromEnd,List.getD_eq_getElem _ _ (by omega),←e] at low
    by_cases z : j=0
    · subst j
      rw [hd,head_getD,List.getD_eq_getElem _ _ (by omega),←e]
    have index : r.1.length-(r.2+2)=1 := by omega
    by_cases one : j=1
    · subst j
      simp [index] at low
    exact False.elim ((List.pairwise_iff_getElem.mp u.increasing _ j (by omega) hj
      (by omega : r.1.length-(r.2+2)<j)).asymm low)
  refine .inr ⟨eq.trans he,?_⟩
  rcases slot with slot|slot
  · have cap := Five.short_image u slot.1.le dom low
    have base := act_band u dom hi
    exact False.elim (g.untied cross m b low (by omega))
  exact slot.1

def TwoDonors :=
  ∀ (Z : Pat) (a b c d n : ℕ),
    let q : R := ([a,b,c,d,n,n+1],2)
    Six (Z++[q]) → Ranked Z → 3≤a → Raw.case (Z++[q])=.M →
    ∀ t∈spanRows Z q, hd t=a → src t=b → SingleSlot t →
    ∀ y∈Z.drop (d-1), a≤hd y → hd y<c → hd y<src y →
      ((src y<c ∧ a<hd y) ∨ (src y=c ∧ t.1.length=6)) → Ranked (Z++[q])

theorem FirstFailure.excluded (first : FirstFailure Z q) (cross : AllCrossings)
    (h : TwoDonors) : False := by
  have f := first.1
  obtain ⟨t,W,r,l,g,_,_,alt⟩ := f.donor cross
  obtain ⟨c,d,e,hr,sr,st,sv⟩ := alt.resolve_left (not_lt.mpr (first.2 _ _ g).1)
  have cut : cutLo q=c := by rw [e];rfl
  have head : hd q=hd t := by rw [e];rfl
  obtain ⟨y,m,lo,up,lt,z⟩ := first.second cross l g (hr.trans cut.symm) sv
  rw [sr] at m
  rw [cut,head,l.data.2.2.2] at z
  have hi := (f.moving cross).1
  have cm := high_case f.six.1 hi (bad_fit f.six.1 f.pre f.start f.fail hi)
  apply f.fail
  apply (ranked_iff_acc f.six.1).mp
  have mt := l.1
  have s := f.six
  rw [e] at s cm mt ⊢
  exact h Z _ _ c d _ s ((ranked_iff_acc f.pre).mpr f.start) (head ▸ hi) cm t mt rfl rfl
    st y m (head ▸ lo) (cut ▸ up) lt z

theorem first_failure (f : Failure Z q) : ∃ W r, FirstFailure W r := by
  classical
  have h : ∃ a, ∃ W r, Failure W r ∧ hd r=a := ⟨_,_,_,f,rfl⟩
  obtain ⟨U,u,b,e⟩ := Nat.find_spec h
  have s : ∃ c, ∃ W r, Failure W r ∧ hd r=Nat.find h ∧ src r=c := ⟨_,U,u,b,e,rfl⟩
  obtain ⟨W,r,g,eq,l⟩ := Nat.find_spec s
  refine ⟨W,r,g,fun P v k=>?_⟩
  rw [eq,l]
  exact ⟨Nat.find_min' h ⟨P,v,k,rfl⟩,fun y=>Nat.find_min' s ⟨P,v,k,y.symm,rfl⟩⟩

theorem eleventh_iff : LateClosure Six ↔ Squares ∧ TwoDonors := by
  rw [←squares_iff]
  constructor
  · intro h
    exact ⟨all_crossings_of_late h,fun _ _ _ _ _ _ s _ _ _ _ _ _ _ _ _ _ _ _ _ _=>
      (clean_iff_lateClosure six_closed).mpr h _ s.1 s.2.1 s⟩
  rintro ⟨cross,h⟩ Z q v w _ s _ _ _ a
  apply (ranked_iff_acc w).mpr
  by_contra no
  obtain ⟨_,_,f⟩ := first_failure (Z:=Z) (q:=q) ⟨v,s,(ranked_iff_acc v).mp a,no⟩
  exact f.excluded cross h

theorem remote_iff_donors (cross : AllCrossings) :
    WellFounded RemoteCopy ↔ TwoDonors := by
  exact ⟨fun w=>(eleventh_iff.mp (tenth_iff.mpr ⟨cross,w⟩)).2,
    fun d=>(tenth_iff.mp (eleventh_iff.mpr ⟨squares_iff.mp cross,d⟩)).2⟩

#print axioms Link.old_head
#print axioms Failure.untied
#print axioms FirstFailure.second
#print axioms FirstFailure.excluded
#print axioms first_failure
#print axioms eleventh_iff
#print axioms remote_iff_donors
end LogicUnity.Lanes.AstraA8.Transform
