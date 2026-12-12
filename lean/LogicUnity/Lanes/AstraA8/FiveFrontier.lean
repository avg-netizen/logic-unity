import LogicUnity.Lanes.AstraA8.Loose

/-! Minimize the *head*, with the sole parameter of a triple
counting as its head. An obstruction needs a five copying a triple. -/
namespace LogicUnity.Lanes.AstraA8.Loose
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {P Z Q B V : Pat} {r t : R} {a c h i n : ℕ}

def Bad (P : Pat) (p b : ℕ) :=
  ∃ Z r, Reach P (Z++[r]) ∧ Good (Z++[r]) ∧ Ok Z ∧ ¬Ok (Z++[r]) ∧ cutLo r=p ∧ hd r=b

theorem bad_exists (g : Good P) (no : ¬Ok P) : ∃ p b, Bad P p b := by
  suffices ∀ W, Reach P W → Good W → ¬Ok W → ∃ p b,Bad P p b from this P .refl g no
  intro W
  induction W using List.reverseRecOn with
  | nil =>
    intro _ _ bad
    apply (bad _).elim
    refine Acc.intro _ ?_
    rintro _ ⟨Z,r,e,_⟩;simp at e
  | append_singleton Z r ih =>
    intro path w bad
    by_cases a : Ok Z
    · exact ⟨_,_,Z,r,path,w,a,bad,rfl,rfl⟩
    exact ih (.head pop path) (w.pre (List.prefix_append ..)) a

theorem Link.bad (l : Link Z r t) (path : Reach P (Z++[r]))
    (pos : 1≤cutLo r) (fit : Fits r (spanRows Z r)) :
    Bad P (act r (cutLo t)) (act r (hd t)) := by
  obtain ⟨B,u,_,_,_,_,_,_,_,se,he,d,g,a,f⟩ := l
  have e : Move (Z++body Z r) (Z++[r]) := ⟨_,_,rfl,.inr ⟨pos,fit,rfl⟩⟩
  exact ⟨_,_,d.trans (.head e path),g,a,f,se,he⟩

theorem hle (u : RowAt i r) : hd r≤cutLo r := head_le_cut u.increasing u.step_fits

theorem index (u : RowAt i r) (small : r.1.length≤5) :
    r.1.length-(r.2+2)≤1 := by
  have s := u.step
  unfold StepAllowed at s;omega

theorem fix (u : RowAt i r) (l : a<hd r) : act r a=a := by
  have b := cuts u
  have := hle u
  apply act_eq u
  unfold apEntry
  erw [if_neg (show ¬cutHi r<a by omega),if_pos l]

theorem single (u : RowAt i r) (small : r.1.length≤5)
    (d : Dom r a) (l : a<cutLo r) : a≤hd r := by
  by_contra! b
  obtain ⟨y,e⟩ := d l
  have bd := cuts u
  unfold apEntry at e
  erw [if_neg (show ¬cutHi r<a by omega),if_neg (not_lt.mpr b.le),if_pos l] at e
  split at e
  · rename_i m
    obtain ⟨j,hj,eq⟩ := List.getElem_of_mem m
    have k := index u small
    have f := u.step_fits
    have z : r.1.length-(r.2+2)<r.1.length := by omega
    rw [hd,head_getD,List.getD_eq_getElem _ _ (by omega),←eq] at b
    rw [cutLo,fromEnd,List.getD_eq_getElem _ _ z,←eq] at l
    have nz : j≠0 := by rintro rfl;omega
    rcases (show r.1.length-(r.2+2)≤j by omega).eq_or_lt with w|w
    · exact l.ne (by congr 1;omega)
    exact (List.pairwise_iff_getElem.mp u.increasing _ _ z hj w).asymm l
  contradiction

theorem tri_eq (u : RowAt i r) (e : hd r=cutLo r) : r.1.length=3 := by
  have f := u.step_fits
  have s := u.step
  unfold StepAllowed at s
  by_contra ne
  have n := u.nontrivial
  have z : 0<r.1.length-(r.2+2) := by omega
  have lt := List.pairwise_iff_getElem.mp u.increasing 0 _ (by omega) (by omega) z
  rw [hd,head_getD,cutLo,fromEnd,List.getD_eq_getElem _ _ (by omega),
    List.getD_eq_getElem _ _ (by omega)] at e
  omega

theorem target (u : RowAt i r) (sz : r.1.length≤5) (lt : hd r<cutLo r) :
    act r (hd r)=if r.1.length=5 then cutHi r else cutLo r := by
  have st := u.step
  unfold StepAllowed at st
  have fit := u.step_fits
  have n := u.nontrivial
  have bd := cuts u
  apply act_eq u
  unfold apEntry
  erw [if_neg (show ¬cutHi r<hd r by omega),if_neg (show ¬hd r<hd r by omega),
    if_pos lt,if_pos (head_mem u)]
  have eq : r.1.idxOf (hd r)=0 := by
    unfold hd
    cases e : r.1 with
    | nil => simp [e] at n
    | cons => simp
  have four : 4≤r.1.length := by
    by_contra! b
    rw [hd,head_getD,cutLo,fromEnd,show r.1.length-(r.2+2)=0 by omega] at lt
    omega
  rw [eq,Nat.zero_add]
  split
  · rw [cutHi,fromEnd,show r.1.length-(r.2+1)=r.2 by omega]
  · rw [cutLo,fromEnd,show r.1.length-(r.2+2)=r.2 by omega]

/-- A triple failure at p requires a strictly earlier bad pair in its suffix. -/
theorem tri_return (path : Reach P (Z++[r])) (g : Good (Z++[r])) (a : Ok Z)
    (fail : ¬Ok (Z++[r])) (eq : hd r=cutLo r) :
    ∃ t∈Z.drop (cutLo r-1), cutLo t<cutLo r ∧ Bad P (cutLo t) (hd t) := by
  obtain ⟨pos,fit,t,m,l,link⟩ := exit_of_failure g a fail
  obtain ⟨j,w⟩ := g.mem (List.mem_append_left _ (sub_span m))
  have b := link.bad path pos fit
  have := hle w
  rw [fix g.last.1 (show cutLo t<hd r by omega),fix g.last.1 (show hd t<hd r by omega)] at b
  exact ⟨_,List.mem_of_mem_take m,l,b⟩

theorem lower (early : ∀ x y,y<h→¬Bad P x y) (bad : Bad P a c) : h≤c ∧ h<a := by
  have l : h≤c := by by_contra! k;exact early _ _ k bad
  obtain ⟨Z,r,path,g,ok,fail,rfl,rfl⟩ := bad
  refine ⟨l,?_⟩
  have := hle g.last.1
  by_contra! e
  obtain ⟨t,m,lt,bt⟩ := tri_return path g ok fail (by omega)
  obtain ⟨j,w⟩ := g.mem (List.mem_append_left _ (List.mem_of_mem_drop m))
  have := hle w
  exact early _ _ (by omega) bt


def Gap (P Z : Pat) (r : R) :=
  r.1.length=5 ∧ hd r<cutLo r ∧ Fits r (spanRows Z r) ∧
  (∃ t∈spanRows Z r,t.1.length=3 ∧ hd t=hd r ∧ cutLo t=hd r ∧
    act r (cutLo t)=cutHi r ∧ Link Z r t) ∧
  (∃ y∈Z.drop (cutHi r-1),hd r≤hd y ∧ hd r<cutLo y ∧ cutLo y<cutHi r ∧
    Bad P (cutLo y) (hd y))

set_option maxHeartbeats 1000000 in
theorem gap (path : Reach P (Z++[r])) (g : Good (Z++[r])) (a : Ok Z)
    (fail : ¬Ok (Z++[r])) (early : ∀ x y,y<hd r→¬Bad P x y) : Gap P Z r := by
  obtain ⟨pos,fit,t,mt,l,link⟩ := exit_of_failure g a fail
  have u := g.last.1
  have sz := g.last.2
  have gz := g.pre (List.prefix_append Z [r])
  obtain ⟨j,v⟩ := gz.mem (sub_span mt)
  have le := single (a:=cutLo t) u sz (fit.dom _ mt _ (end_mem (by omega) v.step_fits)) l
  have b := link.bad path pos fit
  have ht := hle v
  have eq : hd t=hd r := by
    by_contra! n
    have lt : hd t<hd r := by omega
    rw [fix u lt] at b
    exact early _ _ lt b
  have st : cutLo t=hd r := by omega
  have lt : hd r<cutLo r := by omega
  let p := act r (hd r)
  have dest : p=if r.1.length=5 then cutHi r else cutLo r := target u sz lt
  have bd := cuts u
  have lo : cutLo r≤p := by split at dest <;> omega
  have ub : p≤Z.length+1 := by split at dest <;> omega
  have old : ∃ y∈Z.drop (p-1), hd r≤hd y ∧ hd r<cutLo y ∧ cutLo y<p ∧
      Bad P (cutLo y) (hd y) := by
    obtain ⟨B,q,_,_,_,s,_,gx,_,se,he,down,gy,ok,bad⟩ := link
    rw [eq] at he
    rw [st] at se
    have child : Move (Z++body Z r) (Z++[r]) := ⟨_,_,rfl,.inr ⟨pos,fit,rfl⟩⟩
    obtain ⟨y,m,small,by'⟩ := tri_return (down.trans (.head child path)) gy ok bad
      (he.trans se.symm)
    rw [se] at m small
    change cutLo y<p at small
    obtain ⟨yh,ys⟩ := lower early by'
    rw [List.drop_append_of_le_length (show act r (hd r)-1≤Z.length by omega)] at m
    rcases List.mem_append.mp m with m|m
    · exact ⟨_,m,yh,ys,small,by'⟩
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp m
    obtain ⟨i,w⟩ := gx.mem (List.mem_append_left _ (List.mem_append_right _ mz))
    rw [Five.map_cut w] at small ys
    have d : Dom r (cutLo z) := s _ (List.mem_append_left _ mz) _ (end_mem (by omega) w.step_fits)
    by_cases ext : cutLo z<cutLo r
    · rcases (single u sz d ext).eq_or_lt with same|less
      · rw [same] at small;exact (lt_irrefl _ small).elim
      rw [fix u less] at ys;omega
    rw [(act_ren u pos).shift _ (by omega)] at small
    omega
  have len : r.1.length=5 := by
    by_contra ne
    rw [if_neg ne] at dest
    obtain ⟨y,m,_,ys,small,_⟩ := old
    rw [dest] at m small
    have hi : cutHi r=Z.length+1 := Five.short_hi u (by omega)
    have my : y∈spanRows Z r := by
      rwa [spanRows,hi,List.take_of_length_le (by rw [List.length_drop];omega)]
    obtain ⟨i,w⟩ := gz.mem (sub_span my)
    exact ys.not_ge (single u sz (fit.dom _ my _ (end_mem (by omega) w.step_fits)) small)
  rw [if_pos len] at dest
  exact ⟨len,lt,fit,⟨t,mt,tri_eq v (by omega),eq,st,by rw [st];exact dest,link⟩,dest ▸ old⟩

theorem obstruction (g : Good P) (no : ¬Ok P) :
    ∃ Z r, Reach P (Z++[r]) ∧ Good (Z++[r]) ∧ Ok Z ∧ ¬Ok (Z++[r]) ∧ Gap P Z r := by
  obtain ⟨p,b,bad⟩ := bad_exists g no
  induction b using Nat.strong_induction_on generalizing p with
  | h b ih =>
    by_cases lower : ∃ x y,y<b ∧ Bad P x y
    · obtain ⟨x,y,l,b'⟩ := lower
      exact ih _ l x b'
    obtain ⟨Z,r,path,w,a,f,rfl,rfl⟩ := bad
    exact ⟨Z,r,path,w,a,f,gap path w a f (fun x y l u=>lower ⟨x,y,l,u⟩)⟩

theorem iff_gap (g : Good P) :
    Ok P ↔ ∀ Z r, Reach P (Z++[r]) → Good (Z++[r]) → Ok Z → Gap P Z r → Ok (Z++[r]) := by
  constructor
  · intro a Z r path _ _ back
    clear g back
    induction path with
    | refl => exact a
    | tail _ go ih => exact ih (a.inv go)
  intro hyp
  by_contra fail
  obtain ⟨Z,r,path,w,a,f,back⟩ := obstruction g fail
  exact f (hyp Z r path w a back)

#print axioms obstruction
#print axioms iff_gap

theorem raw_move (v : Valid P) (g : Good P) (dry : Raw.case P=.M → M P=copied P)
    (step : StepR rawStep Q P) : Move Q P ∧ Good Q := by
  obtain ⟨k,hk⟩ := step
  have size : 2<P.length := by
    have := v.base_len
    by_contra! b
    exact step_zero (by simp [Raw.case,show P.length=2 by omega]) hk
  have vz := v.dropLast size
  rcases nil_or_last P with rfl|⟨Z,r,rfl⟩
  · simp at size
  rw [List.dropLast_concat] at vz
  have dz : Move Z (Z++[r]) ∧ Good Z := ⟨pop,g.pre (List.prefix_append ..)⟩
  cases e : Raw.case (Z++[r]) with
  | zero => exact (step_zero e hk).elim
  | del => rw [step_del e hk,List.dropLast_concat];exact dz
  | successor => rw [step_succ e hk,List.dropLast_concat];exact dz
  | limit =>
    have l := g.last.2
    obtain ⟨s,j⟩ := r
    change s.length≤5 at l
    unfold Raw.case at e
    rw [kind_concat (by have := vz.base_len;omega)] at e
    split_ifs at e
    simp_all
  | M =>
    have cp : copied (Z++[r])=some Q := (dry e).symm.trans
      (show k=0 ∧ M (Z++[r])=some Q by simpa [rawStep,e] using hk).2
    have ne := Option.ne_none_iff_exists'.mpr ⟨Q,cp⟩
    have pos := Five.pos_cut vz ne
    have fit := Five.fits_of_copy v vz pos ne
    have eq := Option.some.inj (cp.symm.trans (Five.copied_of_fits v vz pos fit))
    subst Q
    exact ⟨⟨Z,r,rfl,.inr ⟨pos,fit,rfl⟩⟩,copied_good g pos fit⟩

theorem raw_ranked (v : Valid P) (g : Good P) (dry : Five.Dry P) (a : Ok P) : Ranked P := by
  apply (ranked_iff_acc v).mpr
  induction a with
  | intro P _ ih =>
    refine Acc.intro _ ?_
    intro Q step
    obtain ⟨go,gq⟩ := raw_move v g (dry P (.refl P)) step
    exact ih Q go (raw_call_valid v step.choose_spec) gq
      (fun W path=>dry W ((RawLiteralReach.Reaches.call step).trans path))

theorem dry_obstruction (v : Valid P) (small : ∀ r∈P,r.1.length≤5) (dry : Five.Dry P)
    (no : ¬Ranked P) :
    ∃ Z r, Reach P (Z++[r]) ∧ Good (Z++[r]) ∧ Ok Z ∧ ¬Ok (Z++[r]) ∧ Gap P Z r := by
  have g : Good P := fun j hj=>⟨v.rows j hj,small _ (List.getElem_mem hj)⟩
  exact obstruction g (fun a=>no (raw_ranked v g dry a))

#print axioms raw_ranked
#print axioms dry_obstruction
end LogicUnity.Lanes.AstraA8.Loose

namespace LogicUnity.Lanes.AstraA8.Five
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open LogicUnity.CrossRepo RawBLPWellFormed

/-- Sufficient test for an ordinary M on a stable prefix. Only the
images of moved gap ends require checking, all in the old prefix. -/
theorem scheduled {Z Q : Pat} {t : R} (v : Valid (Z++[t])) (st : Stable Z)
    (cp : copied (Z++[t])=some Q)
    (clear : ∀ r∈spanRows Z t, suitable r.1=true → Band.moved t (gapHi r) →
      ∀ w, remap t r=some w → inserted Z (gapLo w) (gapHi w)=[]) :
    M (Z++[t])=some Q := by
  apply M_of_triv cp
  obtain ⟨B,rfl,len,schedule⟩ := Band.copy_schedule v st cp
  intro w mw su
  rcases List.mem_append.mp mw with old|new
  · exact st _ _ old su
  obtain ⟨k,hk,rfl⟩ := List.getElem_of_mem new
  obtain ⟨e,work⟩ := schedule k hk
  let r := Z.getD (cutLo t-1+k) ([],0)
  have eq : r.1.length=B[k].1.length := by
    unfold remap at e
    obtain ⟨s,a,b⟩ := Option.map_eq_some_iff.mp e
    rw [←b]
    exact ap_length a
  have sr : suitable r.1=true := by unfold suitable;rw [eq];exact su
  apply (work sr).trans
  split
  · rename_i h
    have pos : 0<cutLo t := by
      by_contra! no
      have := v.base_len
      have lt : 2<(Z++[t]).length := by
        by_contra! b
        rw [copied,if_pos (by omega)] at cp;contradiction
      have vz := v.dropLast lt
      rw [List.dropLast_concat] at vz
      exact no.not_gt (pos_cut vz (by rw [cp];simp))
    have bd := cuts (RawAffineTransient.rowAt_last v)
    have ks : k<(spanRows Z t).length := by
      simp only [spanRows,List.length_take,List.length_drop];omega
    obtain ⟨ki,se⟩ := span_get _ ks
    have mem := List.getElem_mem ks
    rw [se] at mem
    have m : r∈spanRows Z t := by
      unfold r
      rwa [List.getD_eq_getElem _ _ ki]
    exact clear r m sr h _ e
  rfl

#print axioms scheduled
end LogicUnity.Lanes.AstraA8.Five

namespace LogicUnity.Lanes.AstraA8.Loose
open Relation LogicUnity.TrackA.Raw LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves
variable {P Q : Pat}

def HasFive (P : Pat) := ∃ t∈P,t.1.length=5

theorem keeps_five_back (go : Move Q P) (h : HasFive Q) : HasFive P := by
  obtain ⟨Z,r,rfl,alt⟩ := go
  suffices HasFive Z by
    obtain ⟨t,m,w⟩ := this
    exact ⟨t,List.mem_append_left _ m,w⟩
  rcases alt with rfl|⟨_,_,rfl⟩
  · exact h
  obtain ⟨t,m,w⟩ := h
  rcases List.mem_append.mp m with old|new
  · exact ⟨t,old,w⟩
  obtain ⟨u,mu,rfl⟩ := List.mem_map.mp new
  exact ⟨u,sub_span mu,by simpa [mapRow] using w⟩

def ValidMove (Q P : Pat) := Move Q P ∧ Valid Q ∧ Valid P

theorem valid_path (v : Valid P) (g : Good P) (path : Reach P Q) (h : HasFive Q) :
    HasFive P ∧ Valid Q ∧ ReflTransGen ValidMove Q P := by
  induction path with
  | refl => exact ⟨h,v,.refl⟩
  | @tail Y X _ go ih =>
    have hy : HasFive Y := by
      clear ih go v g
      rename_i path
      induction path with
      | refl => exact h
      | tail _ e j => exact keeps_five_back e j
    have hx := keeps_five_back go hy
    have big : 2<X.length := by
      obtain ⟨t,m,w⟩ := hx
      obtain ⟨U,eq⟩ := v.starts
      rw [←eq] at m ⊢
      rcases List.mem_append.mp m with b|b
      · simp [base] at b
        rcases b with rfl|rfl <;> simp at w
      have := List.length_pos_of_mem b
      simp [base];omega
    have vy : Valid Y ∧ Good Y := by
      obtain ⟨Z,t,rfl,alt⟩ := go
      have vz : Valid Z := by simpa using v.dropLast big
      rcases alt with rfl|⟨pos,fit,rfl⟩
      · exact ⟨vz,g.pre (List.prefix_append ..)⟩
      exact ⟨copied_valid v (Five.copied_of_fits v vz pos fit),copied_good g pos fit⟩
    obtain ⟨_,w,link⟩ := ih vy.1 vy.2
    exact ⟨hx,w,.tail link ⟨go,vy.1,v⟩⟩

theorem valid_dry_obstruction (v : Valid P) (small : ∀ r∈P,r.1.length≤5) (dry : Five.Dry P)
    (no : ¬Ranked P) :
    ∃ Z r, ReflTransGen ValidMove (Z++[r]) P ∧ Valid (Z++[r]) ∧ Good (Z++[r]) ∧
      Ok Z ∧ ¬Ok (Z++[r]) ∧ Gap P Z r := by
  obtain ⟨Z,r,path,w,a,f,b⟩ := dry_obstruction v small dry no
  have g : Good P := fun j hj=>⟨v.rows j hj,small _ (List.getElem_mem hj)⟩
  obtain ⟨_,vx,p⟩ := valid_path v g path ⟨r,by simp,b.1⟩
  exact ⟨Z,r,p,vx,w,a,f,b⟩

#print axioms valid_dry_obstruction
end LogicUnity.Lanes.AstraA8.Loose
