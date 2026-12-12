import LogicUnity.Lanes.AstraA8.Supplier

namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

/-- Retain the entire marked prefix in Insert.peak. The previous conclusion
retained only the mark on the terminal. -/
def Traced (o : Op) (V B : Pat) (t : R) (W : Pat) :=
  ∃ C, B=C++[t] ∧ W=o.out C ∧ ∀ y∈C, src y≤o.H.length → Origin V y

theorem marked_peak (v : Test o V) (s : Six (o.out V)) (bad : ¬A (o.out V))
    (pos : 3≤p) (le : p≤o.K.length) (flex : Flex p o.K) :
    ∃ d K B t W q, Insert p o.K d K ∧ Test (relocate o p d K) B ∧
      RawLiteralReach.Reaches (o.H++V) (o.H++B) ∧
      Link (relocate o p d K) B t W q ∧ Failure W q ∧ Origin V t ∧ Flex (p+d) W ∧
        Traced (relocate o p d K) V B t W := by
  let E := fun x b sig=>∃ y∈V,src y=x ∧ hd y=b ∧ stamp y=sig
  let F (X : Pat) := ∃ d K B, Insert p o.K d K ∧ Test (relocate o p d K) B ∧
    X=o.H++B ∧ RawLiteralReach.Reaches (o.H++V) X ∧
    Mark o.H.length o.S E B ∧ Six ((relocate o p d K).out B) ∧ ¬A ((relocate o p d K).out B)
  have init : F (o.H++V) := by
    have eq : (relocate o p 0 o.K).out V=o.out V := by
      have z : sh p 0=id := by funext x; simp [sh]
      simp [Op.out,relocate,z]
    have sk := six_closed.pre s (List.prefix_append ..) v.right
    exact ⟨0,_,V,.zero ..,relocate_test v pos le (.zero ..) sk v.start v.supported v.valid
      v.clean v.ranked (by rwa [eq]),rfl,.refl _,
      ⟨v.supported,fun t m _=>⟨t,m,rfl,rfl,rfl⟩⟩,by rwa [eq],by rwa [eq]⟩
  suffices ∃ X, F X ∧ ∀ Y, TransGen (StepR rawStep) Y X → ¬F Y by
    obtain ⟨_,⟨d,K,B,i,test,rfl,path,mark,out,no⟩,minimal⟩ := this
    have sk := six_closed.pre out (List.prefix_append ..) test.right
    obtain ⟨C,t,rfl,l,f⟩ := direct test out no (E:=E) mark (by
      intro U lt x g m s
      by_contra n
      have a := acc_transGen_iff.mp ((acc_transGen_iff.mpr test.ranked).inv lt)
      exact minimal _ lt ⟨d,K,U,i,relocate_test v pos le i sk test.start m.1 x g a s,
        rfl,path.trans lt.to_reflTransGen,m,s,n⟩)
    refine ⟨d,K,C++[t],t,_,_,i,test,path,l,f,mark.2 _ l.1 l.2.1,?_,
      C,rfl,rfl,fun _ m h=>mark.2 _ (List.mem_append_left _ m) h⟩
    have m : Mark o.H.length o.S E C := mark.sub (List.subset_append_left ..)
    have x := test.valid
    have g := test.clean
    have a := test.ranked
    rw [←List.append_assoc] at x g a
    have sub := test.left.trans (List.prefix_append _ C)
    have lt := earlier x g a sub (List.prefix_append ..) (by simp)
    rw [List.append_assoc] at lt
    have xc := x.prefix sub (List.prefix_append ..)
    have gc := clean_pre g (List.prefix_append _ [t])
    intro e Y j sy ay
    by_contra fail
    let L := Y.take (K.length+e)
    have len : Y.length=K.length+C.length+e := by
      simpa [relocate,Op.out] using j.len
    have ll : L.length=K.length+e := by rw [List.length_take];omega
    have kd := i.len
    have jk : Insert (p+d) K e L := by
      have b := j.pre
      change (K++_).take _ <+: Y at b
      rw [List.take_append_of_le_length (by omega)] at b
      refine ⟨List.prefix_of_prefix_length_le b (List.take_prefix ..)
        (by rw [List.length_take];omega),ll,?_⟩
      have y := j.tailEq
      change _=(List.drop _ (K++_)).map _ at y
      rw [List.drop_append_of_le_length (by omega),List.map_append] at y
      unfold L
      rw [List.drop_take,y,List.take_append_of_le_length
        (by simp only [List.length_map,List.length_drop];omega)]
      exact List.take_of_length_le (by simp only [List.length_map,List.length_drop];omega)
    have i' := i.trans jk pos le
    have bl : base<+:L := List.prefix_of_prefix_length_le sy.1.starts (List.take_prefix ..)
      (by change 2≤L.length;omega)
    have sl := six_closed.pre sy (List.take_prefix ..) bl
    have al := flex _ _ i' sl (by
      unfold L;rw [List.take_take,min_eq_left (by omega),←Nat.add_assoc]; exact ay)
    have eq : (relocate o p (d+e) L).out C=Y := by
      have y := j.tailEq
      change _=(List.drop _ (K++C.map _)).map _ at y
      rw [List.drop_append_of_le_length (by omega),List.map_append] at y
      have tail := congrArg (List.drop (K.length-(p+d-1))) y
      simp only [List.drop_drop] at tail
      rw [show p+d+e-1+(K.length-(p+d-1))=K.length+e by omega,
        show K.length-(p+d-1)=((K.drop (p+d-1)).map (mapRow (sh (p+d) e))).length by
          simp,List.drop_left] at tail
      change L++_=Y
      conv_rhs => rw [←List.take_append_drop (K.length+e) Y,tail]
      congr 1
      rw [List.map_map]
      apply List.map_congr_left
      intro r _
      simp only [relocate,Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
      apply List.map_congr_left
      intro a _
      simp only [Function.comp_apply,sh]
      split_ifs <;> omega
    have aa := acc_transGen_iff.mp ((acc_transGen_iff.mpr test.ranked).inv lt)
    exact minimal _ lt ⟨_,_,C,i',relocate_test v pos le i' sl al m.1 xc gc aa (by rwa [eq]),
      rfl,path.trans lt.to_reflTransGen,m,by rwa [eq],by rwa [eq]⟩
  have aux : ∀ X, Acc (TransGen (StepR rawStep)) X → F X →
      ∃ Y, F Y ∧ ∀ Z, TransGen (StepR rawStep) Z Y → ¬F Z := by
    intro X h
    induction h with
    | intro X _ ih =>
      intro f
      by_cases m : ∀ Y, TransGen (StepR rawStep) Y X → ¬F Y
      · exact ⟨X,f,m⟩
      push Not at m
      obtain ⟨Y,l,g⟩ := m
      exact ih _ l g
  exact aux _ (acc_transGen_iff.mpr v.ranked) init

/-- Strengthening of Second.WidePeak with source marks for every external row. -/
def TracedPeak (T : Pat) (r : R) (p : ℕ) :=
  ∃ d K B t W q, Insert p T d K ∧
    let o := relocate (copyOp T r) p d K
    Test o B ∧ RawLiteralReach.Reaches ((copyOp T r).H++spanRows T r) (o.H++B) ∧
    Link o B t W q ∧ src q=p+d ∧ 3≤hd q ∧ q.1.length=6 ∧ Supplier T r p t ∧ Flex (p+d) W ∧
    Failure W q ∧ Traced o (spanRows T r) B t W

theorem Failure.traced (f : Failure T r) (early : Earlier (src r))
    (late : OnlyLate r p) (l : cutHi r≤p) (le : p≤T.length)
    (g : Flex p T) : TracedPeak T r p := by
  obtain ⟨hi,sm,len⟩ := f.wide early
  have sr : src r=cutLo r := if_neg (by omega)
  rw [sr] at early sm
  have u := rowAt_last f.six.1
  have b := cuts u
  obtain ⟨v,s,no⟩ := f.copy hi
  obtain ⟨d,K,B,t,W,q,i,test,path,link,fail,origin,flex,marks⟩ := marked_peak v s no (by omega : 3≤p) le g
  have lk : K.length=T.length+d := i.len
  obtain ⟨pre,se,_,_⟩ := link.data
  change K<+:W at pre
  have gap (x : ℕ) (m : x∈q.1) :
      x<hd r ∨ x=cutLo r ∨ x=p+d ∨ K.length<x := by
    obtain ⟨z,dz,rfl⟩ := link.image m
    change Dom r z at dz
    generalize hx : (relocate (copyOp T r) p d K).f z=x
    change sh p d (act r z)=x at hx
    by_cases low : z<cutLo r
    · rcases lt_trichotomy (act r z) (cutLo r) with h|h|h
      · obtain ⟨fix,lt⟩ := external u h dz le_rfl
        rw [sh,if_pos (by omega)] at hx;omega
      · rw [sh,if_pos (by omega)] at hx;omega
      rw [late z dz low h,sh,if_neg (by omega)] at hx;omega
    rw [(act_ren u hi).shift _ (by omega),sh,if_neg (by omega)] at hx;omega
  have uq := rowAt_last fail.six.1
  have pos : cutLo r≤src q := by
    by_contra! low;exact early _ low _ fail.bad
  have ut := (row_mem test.valid (List.mem_append_right _ link.1)).choose_spec
  have sd := test.supported _ link.1 _ (src_mem ut)
  have cap := test.ren.low sd link.2.1
  rw [←se] at cap
  change src q≤K.length at cap
  have opts := gap _ (src_mem uq)
  have jump : src q=p+d := by
    by_contra! ne
    have tie : src q=cutLo r := by omega
    obtain ⟨hq,small,_⟩ := fail.wide (by rwa [tie])
    rw [tie] at small
    have hh := gap _ (head_mem uq)
    rw [src,if_neg (by omega)] at tie
    have bq := cuts uq
    have gt := gap (cutHi q) (end_mem (by omega) (by have := uq.step_fits;omega))
    have z : act r (src t)=cutLo r := by
      change src q=sh p d (act r (src t)) at se
      unfold sh at se;split at se <;> omega
    have low : src t<cutLo r := by
      have e := link.2.1
      change src t≤(T.take (cutLo r-1)).length at e
      rw [List.length_take] at e;omega
    have h : hd r≤src t := by
      by_contra! h
      have fix := act_eq u (x:=src t) (y:=src t) (by
        unfold apEntry;erw [if_neg (show ¬cutHi r<src t by omega),if_pos h])
      omega
    obtain ⟨y,m,eq,_,_⟩ := origin
    have my := src_mem (row_mem f.pre (sub_span m)).choose_spec
    rw [eq] at my
    have sub : spanRows T r <+: W.drop (cutLo q-1) := by
      obtain ⟨L,e⟩ := i.pre.trans pre
      rw [←e,tie,List.drop_append,List.drop_take,spanRows]
      exact (List.prefix_of_prefix_length_le (List.take_prefix ..) (List.take_prefix ..)
        (by simp only [List.length_take];omega)).trans (List.prefix_append ..)
    have up := span_cap f.pre (by omega) m
    exact fail.blocked hq (sub.subset m) (by omega) my (by omega) (by omega)
      (fun m=>by have := gap _ m;omega)
  have kind : ¬(hd q=p+d ∨ hd q<3) := fun e=>flex.simple (by omega) jump e fail
  have hq : 3≤hd q := by omega
  have hh := gap _ (head_mem uq)
  have hs := hd_src uq
  have bound := fail.six.2.2 q (by simp)
  have size : q.1.length=6 := by
    by_contra ne
    have four : q.1.length=4 := by
      have mn := uq.nontrivial
      by_cases tri : q.1.length=3
      · have a := Five.short_step uq (by omega)
        rw [src,if_neg (by omega),cutLo,a,fromEnd,tri] at jump
        have : hd q=p+d := by rwa [hd,head_getD]
        omega
      by_contra! nf
      rcases fail.nice with ⟨_,_,e⟩|⟨_,_,_,_,e⟩|⟨_,ns⟩
      · rw [e] at hq;contradiction
      · rw [e] at hq;contradiction
      simp [suitable,show q.1.length=5 by omega] at ns
    by_cases eq : hd q=cutLo r
    · exact flex.pair (by omega) (by omega) early jump eq four fail
    have clear := pair_clear fail.six.1 fail.pre fail.start fail.fail hq four
    have e := jump
    rw [src,if_neg (by omega)] at e
    rw [e] at clear
    apply fail.fail
    exact relay (Z:=W) six_closed (show hd q<p+d by omega) (fun _ lt=>early _ (by omega)) _
      W q (List.prefix_refl _) clear fail.pre fail.six.1 fail.six.2.1 fail.six fail.start
      jump rfl (fun y my sy=>early _ (by
        have := clear y my _ (src_mem (row_mem fail.pre (List.mem_of_mem_drop my)).choose_spec)
        omega) _) (.inl ⟨rfl,four.le⟩)
  refine ⟨d,K,B,t,W,q,i,test,path,link,jump,hq,size,⟨origin,?_,?_,?_,?_⟩,flex,fail,marks⟩
  · by_contra! sm
    have e := link.data.2.2.1
    rw [test.ren.fix _ (by omega)] at e;omega
  · exact link.data.2.2.2.symm.trans size
  · have e := link.2.1
    change src t≤(T.take (cutLo r-1)).length at e
    rw [List.length_take] at e;omega
  · change src q=sh p d (act r (src t)) at se
    unfold sh at se;split at se <;> omega


#print axioms marked_peak
#print axioms Failure.traced
end LogicUnity.Lanes.AstraA8.Transform
