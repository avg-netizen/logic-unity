import LogicUnity.Lanes.AstraA8.Flexible

namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient

variable {P Q H K T V W B : Pat} {r t q : R} {c p d e : ℕ} {o : Op}

def Supplier (T : Pat) (r : R) (p : ℕ) (t : R) :=
  Origin (spanRows T r) t ∧ 3≤hd t ∧ t.1.length=6 ∧ src t<cutLo r ∧ act r (src t)=p

def WidePeak (T : Pat) (r : R) (p : ℕ) :=
  ∃ d K B t W q, Insert p T d K ∧
    let o := relocate (copyOp T r) p d K
    Test o B ∧ RawLiteralReach.Reaches ((copyOp T r).H++spanRows T r) (o.H++B) ∧
    Link o B t W q ∧ src q=p+d ∧ 3≤hd q ∧ q.1.length=6 ∧ Supplier T r p t ∧ Flex (p+d) W ∧
    Failure W q

theorem Failure.at_flex (f : Failure T r) (early : Earlier (src r))
    (late : OnlyLate r p) (l : cutHi r≤p) (le : p≤T.length)
    (g : Flex p T) : WidePeak T r p := by
  obtain ⟨hi,sm,len⟩ := f.wide early
  have sr : src r=cutLo r := if_neg (by omega)
  rw [sr] at early sm
  have u := rowAt_last f.six.1
  have b := cuts u
  obtain ⟨v,s,no⟩ := f.copy hi
  obtain ⟨d,K,B,t,W,q,i,test,path,link,fail,origin,flex⟩ := peak v s no (by omega : 3≤p) le g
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
    have up : fromEnd y.1 2<cutHi r := by
      obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem m
      obtain ⟨h,e⟩ := span_get j hj
      rw [e,(f.pre.rows _ h).own]
      unfold spanRows at hj;rw [List.length_take] at hj;omega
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
  refine ⟨d,K,B,t,W,q,i,test,path,link,jump,hq,size,⟨origin,?_,?_,?_,?_⟩,flex,fail⟩
  · by_contra! sm
    have e := link.data.2.2.1
    rw [test.ren.fix _ (by omega)] at e;omega
  · exact link.data.2.2.2.symm.trans size
  · have e := link.2.1
    change src t≤(T.take (cutLo r-1)).length at e
    rw [List.length_take] at e;omega
  · change src q=sh p d (act r (src t)) at se
    unfold sh at se;split at se <;> omega

#print axioms Failure.at_flex
end LogicUnity.Lanes.AstraA8.Transform
