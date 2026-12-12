import LogicUnity.Lanes.AstraA8.Frontier
import LogicUnity.CrossRepo.RawShortEncoding
import LogicUnity.Lanes.AstraA7.Band

/-! Base-inclusive copies and a projection to short rows for adjacent triples. -/
namespace LogicUnity.Lanes.AstraA8.Five
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {P Z Q B V : Pat} {r t : R} {a c h i n : ℕ}

theorem copied_form {Z : Pat} (v : Valid (Z++[r])) (vz : Valid Z) (h : 1≤cutLo r) :
    copied (Z++[r])=(optMap (remap r) (spanRows Z r)).map (Z++·) := by
  have t := rowAt_last v
  have big := vz.base_len
  have b := cuts t
  have fit := t.step_fits
  obtain ⟨a,l⟩ := r
  rw [copied_concat (by omega)]
  change (if a.length<l+2 ∨ cutLo (a,l)<1 then none else
    (optMap (remap (a,l)) (spanRows (Z++[(a,l)]) (a,l))).map ((Z++[(a,l)]).dropLast++·))=_
  change l+2≤a.length at fit
  rw [if_neg (by omega),span_snoc (by omega) b.1 b.2,List.dropLast_concat]

theorem fits_of_copy {Z : Pat} (v : Valid (Z++[r])) (vz : Valid Z) (h : 1≤cutLo r)
    (e : copied (Z++[r])≠none) : Fits r (spanRows Z r) := by
  rw [copied_form v vz h] at e
  cases a : optMap (remap r) (spanRows Z r) with
  | none => simp [a] at e
  | some W =>
    intro t ht
    obtain ⟨u,hu⟩ := opt_forall a t ht
    obtain ⟨z,hz,_⟩ := Option.map_eq_some_iff.mp hu
    unfold ap at hz
    split at hz
    · contradiction
    exact opt_forall hz

theorem copied_of_fits {Z : Pat} (v : Valid (Z++[r])) (vz : Valid Z) (h : 1≤cutLo r)
    (a : Fits r (spanRows Z r)) :
    copied (Z++[r])=some (Z++(spanRows Z r).map (mapRow (act r))) := by
  rw [copied_form v vz h]
  have t := rowAt_last v
  have big := vz.base_len
  have fit := t.step_fits
  have e : optMap (remap r) (spanRows Z r)=some ((spanRows Z r).map (mapRow (act r))) := by
    apply optMap_eq_map
    intro q hq
    unfold remap ap
    erw [if_neg (show ¬(r.1.length<r.2+2 ∨ cutLo r=0) by omega)]
    rw [optMap_eq_map (g:=act r) (by
      intro x hx
      obtain ⟨y,hy⟩ := a q hq x hx
      rwa [act_eq t hy])]
    rfl
  rw [e]; rfl


theorem pos_cut (vz : Valid Z) (cp : copied (Z++[r])≠none) : 1≤cutLo r := by
  have := vz.base_len
  obtain ⟨s,l⟩ := r
  rw [copied_concat (by omega)] at cp
  unfold copiedWith at cp
  split at cp
  · contradiction
  · rename_i e
    exact le_of_not_gt (fun u=>e (.inr u))

theorem short_step (v : RowAt i r) (s : r.1.length≤4) : r.2=1 := by
  have st := v.step
  have := v.nontrivial
  unfold StepAllowed at st
  omega

theorem short_hi (v : RowAt i r) (s : r.1.length≤4) : cutHi r=i := by
  rw [cutHi,short_step v s]; exact v.own

theorem short_span (v : Valid (Z++[r])) (s : r.1.length≤4) (p : 1≤cutLo r) :
    spanRows Z r=Z.drop (cutLo r-1) := by
  rw [spanRows,short_hi (rowAt_last v) s,List.take_of_length_le (by rw [List.length_drop];omega)]

theorem addr (v : Valid P) (m : r∈P) :
    1≤fromEnd r.1 2 ∧ fromEnd r.1 2≤P.length ∧
    P.getD (fromEnd r.1 2-1) ([],0)=r := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
  rw [(v.rows _ hj).own,Nat.add_sub_cancel,List.getD_eq_getElem _ _ hj]
  exact ⟨by omega,by omega,rfl⟩

theorem in_drop (v : Valid P) (m : r∈P) (lo : a≤fromEnd r.1 2) :
    r∈P.drop (a-1) := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
  rw [(v.rows _ hj).own] at lo
  have e := List.getElem_mem (l:=P.drop (a-1)) (n:=j-(a-1)) (by rw [List.length_drop];omega)
  simpa only [List.getElem_drop,show a-1+(j-(a-1))=j by omega] using e

theorem drop_addr (v : Valid P) (m : r∈P.drop (a-1)) : a≤fromEnd r.1 2 := by
  obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
  rw [List.getElem_drop,(v.rows _ _).own]; omega

def tri (h c : ℕ) : R := ([h,c,c+1],1)
def mid (h c : ℕ) : R := ([h,c,c+1,c+2],1)
def last5 (h c : ℕ) : R := ([h,c,c+1,c+2,c+3],2)

/-- Every long row has two prescribed neighbours. No short source
can split this triple. Short heads have no such restriction. -/
def Packed (P : Pat) :=
  ∀ r∈P, 4<r.1.length → ∃ h c, r=last5 h c ∧ tri h c∈P ∧ mid h c∈P ∧
    ∀ t∈P,t.1.length≤4 → cutLo t≤c ∨ c+2<cutLo t

theorem Packed.pre (g : Packed (Z++[t])) (_v : Valid (Z++[t])) (vz : Valid Z) : Packed Z := by
  intro r m l
  obtain ⟨h,c,rfl,u,w,e⟩ := g r (by simp [m]) l
  have bound : c+2≤Z.length := (addr (P:=Z)
    vz m).2.1
  have own := (rowAt_last _v).own
  simp only [List.mem_append,List.mem_singleton] at u w
  refine ⟨h,c,rfl,u.resolve_right ?_,w.resolve_right ?_,fun q mq=>e q (by simp [mq])⟩
  · rintro rfl; change c=_ at own; omega
  · rintro rfl; change c+1=_ at own; omega

def proj (r : R) : R := if r.1.length≤4 then r else (r.1.drop 2,1)

theorem proj_map (f : ℕ→ℕ) (r : R) : proj (mapRow f r)=mapRow f (proj r) := by
  simp only [proj,mapRow,List.length_map]
  split <;> simp [List.map_drop]

theorem project (v : Valid P) (g : Packed P) :
    Valid (P.map proj) ∧ ∀ t∈P.map proj, t.1.length≤4 := by
  constructor
  · refine ⟨?_,?_⟩
    · obtain ⟨W,e⟩ := v.starts
      rw [←e,List.map_append]
      exact List.prefix_append ..
    intro j hj
    rw [List.getElem_map]
    have b : j<P.length := by simpa using hj
    have m := List.getElem_mem b
    have atj := v.rows j b
    generalize P[j]=t at *
    by_cases sm : t.1.length≤4
    · rwa [proj,if_pos sm]
    obtain ⟨h,c,rfl,_⟩ := g t m (by omega)
    have own : c+2=j+1 := atj.own
    rw [←own]
    exact RawShortEncoding.rowOf_rowAt (l:=.tri (c+1)) (Nat.lt_succ_self _)
  intro t mt
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp mt
  by_cases sm : r.1.length≤4
  · rwa [proj,if_pos sm]
  obtain ⟨h,c,rfl,_⟩ := g r m (by omega)
  exact show 3≤4 by decide

theorem Packed.stable (g : Packed P) (v : Valid P) : Stable P := by
  intro D r m su
  obtain ⟨i,u⟩ := row_mem v m
  obtain ⟨h,c,rfl,_⟩ := g r m (by have := suitable_size u su;omega)
  apply triv_of_predecessor (r:=last5 h c) (Nat.lt_succ_self c)
  change predecessor (P++D) (c+1)≤c
  have b : c+2≤P.length := (addr v m).2.1
  have := predecessor_lt v (Nat.succ_pos c) (by omega)
  unfold predecessor at *
  rw [List.getD_eq_getElem _ _ (by simp;omega),List.getElem_append_left (by omega)]
  rw [List.getD_eq_getElem _ _ (by omega)] at this
  exact Nat.le_of_lt_succ this

theorem short_image (v : RowAt i r) (s : r.1.length≤4)
    (d : Dom r a) (l : a<cutLo r) : act r a≤cutLo r := by
  obtain ⟨y,e⟩ := d l
  rw [act_eq v e]
  have w := RawShortEncoding.rowOf_letterOf v s
  generalize RawShortEncoding.letterOf r=x at w
  subst r
  cases x with
  | tri b =>
    change a<b at l
    change y≤b
    have : b < i := (cuts v).1
    simp [RawShortEncoding.rowOf,apEntry,fromEnd,List.getD,l,show ¬i<a by omega] at e
    omega
  | quad b p =>
    change a<p at l
    change y≤p
    have : p < i := (cuts v).1
    by_cases ab : a<b
    · simp [RawShortEncoding.rowOf,apEntry,fromEnd,List.getD,ab,show ¬i<a by omega] at e
      omega
    simp [RawShortEncoding.rowOf,apEntry,fromEnd,List.getD,l,ab,show ¬i<a by omega] at e
    have : a=b := by omega
    subst a; simpa using e.2.ge

theorem map_cut (v : RowAt i t) (f : ℕ→ℕ) : cutLo (mapRow f t)=f (cutLo t) := by
  have := v.step_fits
  simp only [mapRow,cutLo,fromEnd,List.length_map]
  rw [List.getD_eq_getElem _ _ (by simp;omega),List.getElem_map,List.getD_eq_getElem _ _ (by omega)]

set_option maxHeartbeats 800000 in
theorem Packed.suffix (g : Packed (Z++[r])) (v : Valid (Z++[r])) (vz : Valid Z)
    (s : r.1.length≤4) (fit : Fits r (Z.drop (cutLo r-1))) :
    Packed (Z++(Z.drop (cutLo r-1)).map (mapRow (act r))) := by
  have gz := g.pre v vz
  have w := rowAt_last v
  have b := cuts w
  let δ := Z.length+1-cutLo r
  have shf (x : ℕ) (l : cutLo r≤x) : act r x=x+δ := by rw [act,if_neg (by omega),w.own]
  have splitCut {h c} (m : last5 h c∈Z) : cutLo r≤c ∨ c+2<cutLo r := by
    obtain ⟨j,k,e,_,_,safe⟩ := g _ (List.mem_append_left [r] m) (show 4<5 by decide)
    have eq : c=k := congrArg cutLo e
    subst k; exact safe r (by simp) s
  have images {q} (m : q∈Z.drop (cutLo r-1)) :
      (mapRow (act r) q).1.length≤4 →
      cutLo (mapRow (act r) q)≤cutLo r ∨ cutLo (mapRow (act r) q)=cutLo q+δ := by
    intro _
    obtain ⟨j,u⟩ := row_mem vz (List.mem_of_mem_drop m)
    rw [map_cut u]
    by_cases l : cutLo q<cutLo r
    · exact .inl (short_image w s (fit.dom _ m _ (end_mem (by omega) u.step_fits)) l)
    exact .inr (shf _ (by omega))
  intro q mq long
  rcases List.mem_append.mp mq with old|new
  · obtain ⟨h,c,rfl,u,z,safe⟩ := gz q old long
    have bd : c+2≤Z.length := (addr vz old).2.1
    refine ⟨h,c,rfl,List.mem_append_left _ u,List.mem_append_left _ z,?_⟩
    intro t mt st
    rcases List.mem_append.mp mt with m|m
    · exact safe t m st
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    have sy : y.1.length≤4 := by simpa [mapRow] using st
    have alt := safe y (List.mem_of_mem_drop my) sy
    have d := splitCut old
    obtain ⟨j,u'⟩ := row_mem vz (List.mem_of_mem_drop my)
    rw [map_cut u']
    by_cases l : cutLo y<cutLo r
    · have sm := short_image (a:=cutLo y) w s (fit.dom _ my _ (end_mem (by omega) u'.step_fits)) l
      by_cases lo : act r (cutLo y)<cutLo r
      · have e := external (x:=cutLo y) w (b:=act r (cutLo y)) lo
          (fit.dom _ my _ (end_mem (by omega) u'.step_fits)) le_rfl
        omega
      omega
    rw [shf _ (by omega)]; unfold δ; omega
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp new
  have l : 4<y.1.length := by simpa [mapRow] using long
  obtain ⟨h,c,rfl,u,z,safe⟩ := gz y (List.mem_of_mem_drop my) l
  have bd : cutLo r≤c+2 := drop_addr vz my
  have lo : cutLo r≤c := (splitCut (List.mem_of_mem_drop my)).resolve_right (by omega)
  have mt := List.mem_map_of_mem (f:=mapRow (act r)) (in_drop vz u lo)
  have mm := List.mem_map_of_mem (f:=mapRow (act r)) (in_drop vz z (show cutLo r≤c+1 by omega))
  have e (k : ℕ) : act r (c+k)=c+δ+k := by rw [shf _ (by omega)];omega
  refine ⟨act r h,c+δ,?_,List.mem_append_right _ ?_,List.mem_append_right _ ?_,?_⟩
  · simp only [mapRow,last5,List.map_cons,List.map_nil,e,shf c lo]
  · simpa only [mapRow,tri,List.map_cons,List.map_nil,e,shf c lo] using mt
  · simpa only [mapRow,mid,List.map_cons,List.map_nil,e,shf c lo] using mm
  intro t m st
  rcases List.mem_append.mp m with m|m
  · obtain ⟨j,u'⟩ := row_mem vz m
    have bound := (addr vz m).2.1
    rw [u'.own] at bound
    have := cuts u'
    unfold δ; omega
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp m
  have sx : x.1.length≤4 := by simpa [mapRow] using st
  have := safe x (List.mem_of_mem_drop mx) sx
  have := images mx st
  omega

theorem Packed.finish (g : Packed (Z++[last5 h c])) (v : Valid (Z++[last5 h c])) (vz : Valid Z) :
    Packed (Z++[tri (c+1) (c+2)]) := by
  have gz := g.pre v vz
  have e : c+2=Z.length+1 := (rowAt_last v).own
  obtain ⟨x,y,eq,_,m,_⟩ := g _ (List.mem_append_right _ (List.mem_singleton_self _))
    (show 4<5 by decide)
  have : c=y := congrArg cutLo eq
  subst y
  intro t mt l
  have m' : t∈Z := by
    rcases List.mem_append.mp mt with u|u
    · exact u
    simp at u; rw [u] at l; exact absurd l (show ¬4<3 by decide)
  obtain ⟨u,p,rfl,a,b,s⟩ := gz _ m' l
  refine ⟨u,p,rfl,List.mem_append_left _ a,List.mem_append_left _ b,?_⟩
  intro q mq sq
  rcases List.mem_append.mp mq with k|k
  · exact s q k sq
  simp at k; subst q
  have bnd : p+2≤Z.length := (addr vz m').2.1
  have ne : p+2≠c+1 := by
    intro same
    have u := (addr v (List.mem_append_left _ m')).2.2
    have w := (addr v m).2.2
    change (Z++_).getD (p+2-1) _=_ at u
    rw [same] at u
    have bad := w.symm.trans u
    simp [mid,last5] at bad
  exact .inr (show p+2<c+1 by omega)

theorem Packed.five_copy (g : Packed (Z++[last5 h c])) (v : Valid (Z++[last5 h c]))
    (vz : Valid Z) :
    copied (Z++[last5 h c])=some (Z++[tri (c+1) (c+2)]) := by
  obtain ⟨x,y,eq,m,_,_⟩ := g _ (List.mem_append_right _ (List.mem_singleton_self _))
    (show 4<5 by decide)
  have : c=y := congrArg cutLo eq
  have : h=x := congrArg hd eq
  subst y x
  have cp : 1≤c := (addr v m).1
  have hc : h<c := (List.pairwise_cons.mp (rowAt_last v).increasing).1 c (by simp)
  have own : c+2=Z.length+1 := (rowAt_last v).own
  have row := (addr v m).2.2
  change (Z++_).getD (c-1) _=_ at row
  rw [List.getD_eq_getElem _ _ (by simp;omega),List.getElem_append_left (by omega)] at row
  rw [copied_form v vz cp]
  have sp : spanRows Z (last5 h c)=[tri h c] := by
    change (Z.drop (c-1)).take (c+1-c)=_
    rw [Nat.add_sub_cancel_left,List.take_one, List.head?_drop,List.getElem?_eq_getElem (by omega),row]
    rfl
  rw [sp]
  have hh : apEntry (last5 h c).1 2 h=some (c+1) := by
    simp [last5,apEntry,fromEnd,List.getD,hc,show ¬c+1<h by omega]
  have ea : apEntry (last5 h c).1 2 c=some (c+2) := by
    simp [last5,apEntry,fromEnd,List.getD,show ¬c<h by omega]
  have eb : apEntry (last5 h c).1 2 (c+1)=some (c+3) := by
    simp [last5,apEntry,fromEnd,List.getD,show ¬c+1<h by omega]
    omega
  simp only [tri,remap,ap,show (last5 h c).1.length=5 from rfl,show (last5 h c).2=2 from rfl,
    show fromEnd (last5 h c).1 (2+2)=c from rfl,if_neg (show ¬(5<2+2 ∨ c=0) by omega),
    optMap,hh,ea,eb]
  rfl

theorem stable_M (_v : Valid Q) (st : Stable Q) (cp : copied P=some Q) : M P=some Q :=
  M_of_triv cp (by simpa only [List.append_nil] using st [])

theorem short_case (vz : Valid Z) (sm : r.1.length≤4)
    (cp : copied (Z++[r])≠none) : Raw.case (Z++[r])=.M := by
  have := vz.base_len
  obtain ⟨s,l⟩ := r
  unfold Raw.case
  rw [if_neg (by simp;omega),if_neg cp,kind_concat (by omega)]
  change s.length≤4 at sm
  split_ifs <;> simp_all

theorem short_sim (g : Packed (Z++[r])) (v : Valid (Z++[r])) (vz : Valid Z)
    (sm : r.1.length≤4) (cp : copied (Z++[r])=some Q) :
    Packed Q ∧ rawStep ((Z++[r]).map proj) 0=some (Q.map proj) := by
  have ne := Option.ne_none_iff_exists'.mpr ⟨Q,cp⟩
  have p := pos_cut vz ne
  have d := fits_of_copy v vz p ne
  have e := copied_of_fits v vz p d
  rw [short_span v sm p] at d e
  have eq := Option.some.inj (cp.symm.trans e)
  subst Q
  have ok := g.suffix v vz sm d
  refine ⟨ok,?_⟩
  have vp := (project v g).1
  rw [List.map_append,List.map_singleton,show proj r=r by rw [proj,if_pos sm]] at vp ⊢
  have vpz := (project vz (g.pre v vz)).1
  have f : Fits r (spanRows (Z.map proj) r) := by
    rw [short_span vp sm p,←List.map_drop]
    intro t m x hx
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp m
    apply d q mq
    unfold proj at hx
    split at hx
    · exact hx
    · exact List.mem_of_mem_drop hx
  have copy := copied_of_fits vp vpz p f
  rw [short_span vp sm p,←List.map_drop] at copy
  have c := short_case vpz sm (by rw [copy];simp)
  have st := (project (copied_valid v cp) ok).2
  rw [List.map_append,List.map_map] at st ⊢
  rw [List.map_map,show mapRow (act r) ∘ proj=proj ∘ mapRow (act r) from
    funext fun t=>(proj_map _ t).symm] at copy
  have mc := M_of_triv copy (fun t mt su=>by
    have := (suitable_size (row_mem (copied_valid vp copy) mt).choose_spec su)
    have := st _ mt;omega)
  simp [rawStep,c,mc]

def Dry (P : Pat) := ∀ Q, RawLiteralReach.Reaches P Q → Raw.case Q=.M → M Q=copied Q

def count (P : Pat) := (P.filter (fun r=>decide (4<r.1.length))).length

theorem pre_strict (v : Valid (Z++[r])) (vz : Valid Z) (g : Packed (Z++[r])) :
    TransGen (StepR rawStep) (Z.map proj) ((Z++[r]).map proj) := by
  obtain ⟨w,s⟩ := project v g
  have st : Stable ((Z++[r]).map proj) :=
    Packed.stable (fun t m l=>absurd l (not_lt.mpr (s t m))) w
  have big := vz.base_len
  have e := complete_proper_prefix_strict w st (RawShortEncoding.short_patterns_ranked _ w s)
    (show 2≤(Z.map proj).length by simpa) (by simp)
  simpa only [List.map_append,List.take_left] using e

theorem pack_call (v : Valid P) (g : Packed P) :
    (Raw.case P=.M → M P=copied P) ∧
    ∀ Q, StepR rawStep Q P → Packed Q ∧
      (TransGen (StepR rawStep) (Q.map proj) (P.map proj) ∨
       Q.map proj=P.map proj ∧ count Q<count P) := by
  by_cases small : P.length=2
  · have e : Raw.case P=.zero := by simp [Raw.case,small]
    exact ⟨by simp [e],fun _ ⟨_,u⟩=>(step_zero e u).elim⟩
  have big : 2<P.length := by have := v.base_len;omega
  rcases nil_or_last P with rfl|⟨Z,t,rfl⟩
  · simp at big
  have vz : Valid Z := by simpa using v.dropLast big
  have gz := g.pre v vz
  have width : t.1.length≤5 := by
    by_cases sm : t.1.length≤4
    · omega
    obtain ⟨h,c,rfl,_⟩ := g t (by simp) (by omega)
    exact le_rfl
  have no : Raw.case (Z++[t])≠.limit := by
    have := vz.base_len
    obtain ⟨s,l⟩ := t
    change s.length≤5 at width
    unfold Raw.case
    rw [kind_concat (by omega)]
    split_ifs <;> simp_all
  have drop := And.intro gz (Or.inl (b:=Z.map proj=(Z++[t]).map proj ∧ count Z<count (Z++[t]))
    (pre_strict v vz g))
  cases k : Raw.case (Z++[t]) with
  | zero => exact ⟨by simp,fun _ ⟨_,e⟩=>(step_zero k e).elim⟩
  | limit => contradiction
  | del =>
    refine ⟨by simp,?_⟩
    rintro Q ⟨_,e⟩; rw [step_del k e,List.dropLast_concat]; exact drop
  | successor =>
    refine ⟨by simp,?_⟩
    rintro Q ⟨_,e⟩; rw [step_succ k e,List.dropLast_concat]; exact drop
  | M =>
    have ne : copied (Z++[t])≠none := by intro u; unfold Raw.case at k; rw [if_neg small,if_pos u] at k; contradiction
    obtain ⟨Y,cp⟩ := Option.ne_none_iff_exists'.mp ne
    have aux : Packed Y ∧ (TransGen (StepR rawStep) (Y.map proj) ((Z++[t]).map proj) ∨
        Y.map proj=(Z++[t]).map proj ∧ count Y<count (Z++[t])) := by
      by_cases sm : t.1.length≤4
      · obtain ⟨ok,e⟩ := short_sim g v vz sm cp
        exact ⟨ok,.inl (.single ⟨0,e⟩)⟩
      obtain ⟨h,c,rfl,_⟩ := g t (by simp) (by omega)
      rw [g.five_copy v vz] at cp
      cases cp
      exact ⟨g.finish v vz,.inr ⟨by rw [List.map_append,List.map_append];rfl,
        by simp [count,last5,tri]⟩⟩
    have vy := copied_valid v cp
    have m := stable_M vy (aux.1.stable vy) cp
    refine ⟨fun _=>m.trans cp.symm,?_⟩
    rintro Q ⟨_,e⟩; rwa [step_M k m e]

theorem packed_ranked (v : Valid P) (g : Packed P) : Ranked P := by
  obtain ⟨w,s⟩ := project v g
  have a := (ranked_iff_acc w).mp (RawShortEncoding.short_patterns_ranked _ w s)
  suffices ∀ Y, Acc (TransGen (StepR rawStep)) Y → ∀ X, X.map proj=Y → Valid X → Packed X → A X
    from (ranked_iff_acc v).mpr (this _ (acc_transGen_iff.mpr a) P rfl v g)
  intro Y ay
  induction ay with
  | intro Y _ ih =>
    suffices ∀ k, ∀ X : Pat,count X=k → X.map proj=Y → Valid X → Packed X → A X
      from fun X=>this _ X rfl
    intro k
    induction k using Nat.strong_induction_on with
    | h k smaller =>
      intro X len eq vx gx
      refine Acc.intro _ ?_
      intro Q go
      obtain ⟨gq,alt⟩ := (pack_call vx gx).2 Q go
      have vq := raw_call_valid vx go.choose_spec
      rcases alt with lt|⟨same,l⟩
      · exact ih _ (by rwa [←eq]) Q rfl vq gq
      exact smaller _ (l.trans_eq len) Q rfl (same.trans eq) vq gq

theorem packed_dry (v : Valid P) (g : Packed P) : Dry P := by
  intro Q path
  suffices Valid Q ∧ Packed Q from (pack_call this.1 this.2).1
  induction path with
  | refl => exact ⟨v,g⟩
  | tail _ step ih => exact ih (raw_call_valid v step.choose_spec) ((pack_call v g).2 _ step).1

#print axioms packed_ranked
#print axioms packed_dry
end LogicUnity.Lanes.AstraA8.Five
