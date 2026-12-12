import LogicUnity.Lanes.AstraA8.Packets
import LogicUnity.Lanes.AstraA8.Gap

/-! Clearance through a sequence of tied exits. -/
namespace LogicUnity.Lanes.AstraA8
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {P Z Q B V : Pat} {r t : R} {a c h i n : ℕ}
variable {D : Pat→Prop} {W : Pat} {p : ℕ}

def ClearAt (c p : ℕ) (W : Pat) :=
  OnRows (fun x=>x≤c ∨ p≤x) (W.drop (p-1))

theorem bad_fit (v : Valid (W++[r])) (vw : Valid W) (a : A W) (fail : ¬A (W++[r]))
    (h : 3≤hd r) : Fits r (spanRows W r) := by
  apply fits_of_copy v h
  intro co
  have cs : Raw.case (W++[r])=.del := by
    unfold Raw.case
    rw [if_neg (by have := vw.base_len; simp; omega),if_pos co]
  apply fail
  refine Acc.intro _ ?_
  rintro Y ⟨k,hk⟩
  rwa [step_del cs hk,List.dropLast_concat]

/-- The next upper cut reaches beyond the entire prefix W.
A nontrivial moved band would block at the old supplier of c. -/
theorem stopped {Qrow : R} (v : Valid (W++[r])) (h : 3≤hd r) (len : r.1.length≤4)
    (vw : Valid W) (m : t∈spanRows W r) (l : src t<cutLo r)
    (same : act r (src t)=cutLo r)
    (s : OnRows (Dom r) (B++[Qrow]))
    (w : Valid (W++B.map (mapRow (act r))++[mapRow (act r) Qrow]))
    (eq : cutLo (mapRow (act r) Qrow)=cutLo r)
    (ok : Fits (mapRow (act r) Qrow)
      (spanRows (W++B.map (mapRow (act r))) (mapRow (act r) Qrow))) :
    hd (mapRow (act r) Qrow)=cutLo r := by
  let q := mapRow (act r) Qrow
  have u := rowAt_last v
  have uq := rowAt_last w
  have b := cuts u
  have F := act_ren u h
  have hc : 3≤cutLo r := h.trans (head_le_cut u.increasing u.step_fits)
  have gap : ∀ x∈q.1,x<cutLo r → x<hd r := by
    intro x mx low
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mx
    obtain ⟨e,lt⟩ := external u low (s _ (by simp) _ ma) le_rfl
    omega
  have bound : W.length+1≤cutHi q := by
    have gt : cutLo r<cutHi q := eq ▸ (cuts uq).1
    have mq : cutHi q∈q.1 := end_mem (by omega) (by have := uq.step_fits;change q.2+2≤q.1.length at this;omega)
    obtain ⟨x,mx,e⟩ := List.mem_map.mp mq
    by_cases low : x<cutLo r
    · have := Five.short_image u len (s _ (by simp) _ mx) low
      omega
    rw [←e,F.shift _ (by omega)];omega
  have appears : t∈spanRows (W++B.map (mapRow (act r))) q := by
    have subset : spanRows W r <+: spanRows (W++B.map (mapRow (act r))) q := by
      change cutLo q=cutLo r at eq
      rw [spanRows,spanRows,eq,List.drop_append_of_le_length (by omega)]
      apply List.prefix_of_prefix_length_le
        ((List.take_prefix ..).trans (List.prefix_append ..)) (List.take_prefix ..)
      simp only [List.length_take,List.length_append,List.length_drop];omega
    exact subset.subset m
  obtain ⟨j,ut⟩ := row_mem vw (sub_span m)
  have lo : hd r≤src t := by
    by_contra! k
    have e := act_eq u (x:=src t) (y:=src t) (by
      unfold apEntry;erw [if_neg (show ¬cutHi r<src t by omega),if_pos k])
    omega
  have le : hd q≤cutLo r := (show hd q≤cutLo q from head_le_cut uq.increasing uq.step_fits).trans_eq eq
  by_contra ne
  change hd q≠cutLo r at ne
  have j := gap _ (head_mem uq) (by omega)
  obtain ⟨z,e⟩ := ok t appears _ (src_mem ut)
  change apEntry q.1 q.2 (src t)=some z at e
  have bq : cutLo q<cutHi q := (cuts uq).1
  change cutLo q=cutLo r at eq
  unfold apEntry at e
  erw [if_neg (show ¬cutHi q<src t by omega),if_neg (show ¬src t<hd q by omega),
    if_pos (show src t<cutLo q by omega),if_neg (show src t∉q.1 from fun m=>(gap _ m l).not_ge lo)] at e
  contradiction

set_option maxHeartbeats 1300000 in
theorem relay (cl : Closed D) (cp : c<p) (early : ∀ x,x<c→∀ b,¬Bad D x b)
    : ∀ k W r, Z<+:W → ClearAt c p W → Valid W → Valid (W++[r]) → Clean (W++[r]) →
      D (W++[r]) → A W → src r=p → cost p (hd r)=k →
      (∀ t∈W.drop (p-1),src t<p→¬Bad D (src t) (hd t)) →
      ((hd r=c ∧ r.1.length≤4) ∨ hd r=p ∨ hd r<3) → A (W++[r]) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro W r pre clear vw v clean d aw sr len safe narrow
    have u := rowAt_last v
    have cw := clean_pre clean (List.prefix_append W [r])
    have nice := clean r (by simp) (by rw [u.own]; have := vw.base_len;omega)
    rcases nice with ⟨i,j,rfl⟩|⟨q,i,j,lo,rfl⟩|⟨hi,_⟩
    · obtain ⟨nm,nl⟩ := root_case (i:=i) (j:=j) vw.starts
      refine Acc.intro _ ?_
      rintro Y ⟨m,hm⟩
      cases e : Raw.case (W++[([0,1,2,i,j],2)]) with
      | M => exact (nm e).elim
      | limit => exact (nl e).elim
      | zero => exact (step_zero e hm).elim
      | del => simpa [step_del e hm] using (show A W from aw)
      | successor => simpa [step_succ e hm] using (show A W from aw)
    · change q=p at sr
      subst q
      exact limit_local cl lo v vw cw d aw safe
    rw [src,if_neg (not_lt.mpr hi)] at sr
    subst p
    by_contra bad
    have fit := bad_fit v vw aw bad hi
    apply bad
    apply m_acc cl v vw cw d aw hi fit
    intro t m l f
    obtain ⟨j,ut⟩ := row_mem vw (sub_span m)
    have dom : Dom r (src t) := fit.dom _ m _ (src_mem ut)
    by_cases late : cutLo r<act r (src t)
    · rcases narrow with small|eq|low
      · exact (Five.short_image u small.2 dom l).not_gt late
      · have b := cuts u
        have e := act_eq u (x:=src t) (y:=src t) (by
          unfold apEntry;erw [if_neg (show ¬cutHi r<src t by omega),if_pos (show src t<hd r by omega)])
        omega
      omega
    rcases descent u hi ut (fit.dom _ m) l (not_lt.mp late) with low|⟨same,down⟩
    · have b := f.bad
      have ex := external u low dom le_rfl
      have hh := hd_src ut
      have dh := fit.dom _ m _ (head_mem ut)
      have fix : act r (hd t)=hd t := by
        apply act_eq u
        have e := cuts u
        unfold apEntry
        erw [if_neg (show ¬cutHi r<hd t by omega),if_pos (show hd t<hd r by omega)]
      rw [ex.1,fix] at b
      exact safe t (List.mem_of_mem_take m) l b
    have hh : hd r<cutLo r := by
      have le : hd r≤cutLo r := head_le_cut u.increasing u.step_fits
      unfold cost at down; split_ifs at down <;> omega
    have short := narrow.resolve_right (by omega)
    have hc := short.1.le
    have low (x : ℕ) (dx : Dom r x) (lt : act r x<cutLo r) : act r x<c := by
      obtain ⟨eq,le⟩ := external u lt dx le_rfl
      omega
    obtain ⟨B,y,_,_,_,support,_,vx,_,_,se,he,vw',v',clean',d',_,a',fail⟩ := f
    rw [same] at se
    let U := B.map (mapRow (act r))
    have small : OnRows (fun x=>x<cutLo r → x<c) ((B++[y]).map (mapRow (act r))) := by
      intro q mq x mx
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp mq
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp mx
      exact low _ (support _ mz _ mw)
    rw [List.map_append,List.map_singleton] at small
    have bound := cuts u
    apply fail
    apply ih _ (down.trans_eq len) (W++U) (mapRow (act r) y)
      (pre.trans (List.prefix_append ..)) _ vw' v' clean' d' a' se (by rw [he]) _
      (.inr ?_)
    · unfold ClearAt
      rw [List.drop_append_of_le_length (by omega)]
      intro q mq x mx
      rcases List.mem_append.mp mq with old|new
      · exact clear q old x mx
      have := small _ (List.mem_append_left _ new) x mx
      omega
    · rw [List.drop_append_of_le_length (by omega)]
      intro q mq lt
      rcases List.mem_append.mp mq with old|new
      · exact safe q old lt
      obtain ⟨j,uq⟩ := row_mem vw' (List.mem_append_right W new)
      exact early _ (small _ (List.mem_append_left _ new) _ (src_mem uq) lt) _
    · by_cases hi' : 3≤hd (mapRow (act r) y)
      · left
        rw [src,if_neg (not_lt.mpr hi')] at se
        exact stopped v hi short.2 vw m l same support v' se
          (bad_fit v' vw' a' fail hi')
      exact .inr (by omega)


theorem pair_clear (v : Valid (W++[r])) (vw : Valid W) (a : A W) (fail : ¬A (W++[r]))
    (h : 3≤hd r) (len : r.1.length=4) : ClearAt (hd r) (cutLo r) W := by
  have fit := bad_fit v vw a fail h
  have u := rowAt_last v
  have w := RawShortEncoding.rowOf_letterOf u len.le
  generalize RawShortEncoding.letterOf r=x at w
  subst r
  cases x with
  | tri b => simp [RawShortEncoding.rowOf] at len
  | quad b p =>
    have inc := u.increasing
    simp [RawShortEncoding.rowOf,Increasing,List.pairwise_cons] at inc
    have bp : b<p := by omega
    have pn : p<W.length+1 := (cuts u).1
    rw [Five.short_span v len.le (show 1≤p by omega)] at fit
    intro y m x mx
    change x≤b ∨ p≤x
    by_contra! z
    obtain ⟨_,e⟩ := fit y m x mx
    erw [show apEntry _ _ x=none from RawPairEncoding.apEntry_pair_none pn z.1 z.2] at e
    contradiction

/-- If a copied pair jumps to (c,p), every old row from p is clear.
The return must use an old row at c with at least the initial cost. -/
theorem pair_return (cl : Closed D) (v : Valid (Z++[r])) (h : 3≤hd r)
    (early : ∀ q,q<cutLo r→∀ b,¬ Bad D q b)
    (small : ∀ b,cost (cutLo r) b<cost (cutLo r) (hd r)→¬ Bad D (cutLo r) b)
    (l : src t<cutLo r) (jump : cutLo r<act r (src t))
    (len : t.1.length=4) (head : act r (hd t)=cutLo r)
    (follow : Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r)
      (src t) (hd t) (stamp t)) :
    let p := act r (src t)
    ClearAt (cutLo r) p Z ∧
      (∃ y∈Z.drop (p-1), src y=cutLo r ∧ Bad D (src y) (hd y) ∧
          cost (cutLo r) (hd r)≤cost (cutLo r) (hd y)) := by
  intro p
  have a := rowAt_last v
  have hc : 3≤cutLo r := h.trans (head_le_cut a.increasing a.step_fits)
  have bd := cuts a
  have F := act_ren a h
  obtain ⟨B,u,su,_,sig',s,_,vx,_,_,se,he,vw,vy,cy,dy,_,aw,fail⟩ := follow
  let W := Z++B.map (mapRow (act r))
  let q := mapRow (act r) u
  change src q=p at se
  change hd q=_ at he
  rw [head] at he
  have hi : 3≤hd q := by omega
  have size : q.1.length=4 := (List.length_map _).trans
    ((congrArg Prod.fst sig').trans len)
  have e : cutLo q=p := by rwa [src,if_neg (not_lt.mpr hi)] at se
  have cw : ClearAt (cutLo r) p W := by
    have clear := pair_clear (r:=q) vy vw aw fail hi size
    rwa [he,e] at clear
  have bound : p≤Z.length := by
    have st := s u (by simp) _ (src_mem (rowAt_last vx))
    rw [su] at st
    exact F.low st (by omega)
  have cut := cw
  unfold ClearAt W at cut
  rw [List.drop_append_of_le_length (by omega)] at cut
  refine ⟨fun y m=>cut _ (List.mem_append_left _ m),?_⟩
  by_contra! none
  apply fail
  apply relay (Z:=Z) cl jump early _ W q (List.prefix_append ..) cw vw vy cy dy aw se rfl _
    (.inl ⟨he,size.le⟩)
  unfold W
  change ∀ y∈(Z++_).drop (p-1),src y<p→¬Bad D (src y) (hd y)
  rw [List.drop_append_of_le_length (by omega)]
  intro y m lt bad
  obtain ⟨j,uy⟩ := row_mem vw (List.mem_of_mem_drop (by
    rw [List.drop_append_of_le_length (show p-1≤Z.length by omega)];exact m))
  have le := cut y m _ (src_mem uy)
  rcases List.mem_append.mp m with old|new
  · by_cases b : src y<cutLo r
    · exact early _ b _ bad
    have eq : src y=cutLo r := by omega
    have lower := none _ old eq bad
    rw [eq] at bad
    exact small _ lower bad
  obtain ⟨z,mz,rfl⟩ := List.mem_map.mp new
  obtain ⟨i,uz⟩ := row_mem vx (List.mem_append_left _ (List.mem_append_right _ mz))
  have sup := s z (List.mem_append_left _ mz)
  have ez := F.src z (sup _ (head_mem uz))
  rw [ez] at lt le bad
  rw [F.head] at bad
  have low : src z<cutLo r := by
    by_contra! b
    rw [F.shift _ (by omega)] at lt;omega
  rcases descent a h uz sup low (by omega) with l'|⟨e',costlt⟩
  · exact early _ l' _ bad
  rw [e'] at bad
  exact small _ costlt bad

#print axioms stopped
#print axioms relay
#print axioms pair_return
theorem triple_return (cl : Closed D) (v : Valid (Z++[r])) (h : 3≤hd r)
    (early : ∀ q,q<cutLo r→∀ b,¬ Bad D q b)
    (small : ∀ b,cost (cutLo r) b<cost (cutLo r) (hd r)→¬ Bad D (cutLo r) b)
    {t : R} (l : src t<cutLo r)
    (_jump : cutLo r<act r (src t)) (len : t.1.length=3)
    (follow : Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r)
      (src t) (hd t) (stamp t)) : Return D Z r (act r (src t)) := by
  have a := rowAt_last v
  have hc : 3≤cutLo r := h.trans (head_le_cut a.increasing a.step_fits)
  have bd := cuts a
  have F := act_ren a h
  obtain ⟨B,u,su,_,sig',s,_,vx,_,_,se,he,vw,vy,cy,dy,_,aw,fail⟩ := follow
  let W := Z++B.map (mapRow (act r))
  let q := mapRow (act r) u
  change src q=_ at se
  change hd q=_ at he
  change Valid W at vw
  change Valid (W++[q]) at vy
  change Clean (W++[q]) at cy
  change D (W++[q]) at dy
  change ¬ A (W++[q]) at fail
  have size : q.1.length=3 := (List.length_map _).trans ((congrArg Prod.fst sig').trans len)
  have hi : 3≤hd q := by
    have nice := cy q (by simp) (by rw [(rowAt_last vy).own]; have := vw.base_len;omega)
    rcases nice with ⟨i,j,e⟩|⟨p,i,j,_,e⟩|h
    · simp [e] at size
    · simp [e] at size
    exact h.1
  rw [src,if_neg (not_lt.mpr hi)] at se
  have bound : act r (src t)≤Z.length := by
    have st := s u (by simp) _ (src_mem (rowAt_last vx))
    rw [su] at st
    exact F.low st (by omega)
  by_contra no
  have localSafe : ∀ w∈W.drop (act r (src t)-1), src w<act r (src t)→¬Bad D (src w) (hd w) := by
    intro w hw lt bad
    unfold W at hw
    rw [List.drop_append_of_le_length (by omega)] at hw
    rcases List.mem_append.mp hw with old|new
    · by_cases low : src w<cutLo r
      · exact early _ low _ bad
      exact no (.inl ⟨w,old,by omega,lt,bad⟩)
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp new
    obtain ⟨j,uz⟩ := row_mem vx
      (List.mem_append_left _ (List.mem_append_right _ hz))
    have sup := s z (List.mem_append_left _ hz)
    have ez := F.src z (sup _ (head_mem uz))
    rw [ez] at lt bad
    rw [F.head] at bad
    have low : src z<cutLo r := by
      by_contra! b
      rw [F.shift _ (by omega)] at lt
      omega
    by_cases cap : act r (src z)≤cutLo r
    · rcases descent a h uz sup low cap with e|⟨e,costlt⟩
      · exact early _ e _ bad
      rw [e] at bad
      exact small _ costlt bad
    exact no (.inr ⟨_,sup _ (src_mem uz),low,by omega,lt⟩)
  have fit := bad_fit vy vw aw fail hi
  apply fail
  apply m_acc cl vy vw (clean_pre cy (List.prefix_append ..)) dy aw hi fit
  intro z m lz fol
  have hh : hd q=cutLo q := by
    have step := Five.short_step (rowAt_last vy) (by omega)
    rw [hd,head_getD,cutLo,step,fromEnd,size]
  obtain ⟨i,w⟩ := row_mem vw (sub_span m)
  have low := hd_src w
  have b := fol.bad
  have fix (x : ℕ) (l : x<cutLo q) : act q x=x := by
    apply act_eq (rowAt_last vy)
    have bc := cuts (rowAt_last vy)
    unfold apEntry
    erw [if_neg (show ¬cutHi q<x by omega),if_pos (show x<hd q by omega)]
  rw [fix _ lz,fix _ (by omega)] at b
  rw [←se] at localSafe
  exact localSafe _ (List.mem_of_mem_take m) lz b

#print axioms triple_return

theorem low_pair (cl : Closed D) 
    (early : ∀ q,q<cutLo r→∀ b,¬ Bad D q b)
    (jump : cutLo r<act r (src t)) (len : t.1.length=4)
    (follow : Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r)
      (src t) (hd t) (stamp t)) : cutLo r≤act r (hd t) := by
  by_contra! lo
  obtain ⟨B,u,_,_,sig',_,_,_,_,_,se,he,vw,vy,cy,dy,_,aw,fail⟩ := follow
  let W := Z++B.map (mapRow (act r))
  let q := mapRow (act r) u
  change hd q=_ at he
  change src q=_ at se
  have size : q.1.length=4 := (List.length_map _).trans ((congrArg Prod.fst sig').trans len)
  have hi : 3≤hd q := by
    have nice := cy q (by simp [q]) (by rw [(rowAt_last vy).own]; have := vw.base_len;omega)
    rcases nice with ⟨i,j,e⟩|⟨p,i,j,_,e⟩|h
    · simp [e] at size
    · simp [e] at size
    exact h.1
  have e : cutLo q=act r (src t) := by rwa [src,if_neg (not_lt.mpr hi)] at se
  have clear := pair_clear (r:=q) vy vw aw fail hi size
  rw [e] at clear
  apply fail
  apply relay (Z:=Z) cl (c:=hd q) (by omega) (fun x l=>early x (by omega)) _ W q
    (List.prefix_append ..) clear vw vy cy dy aw se rfl _ (.inl ⟨rfl,size.le⟩)
  intro y m l
  obtain ⟨j,w⟩ := row_mem vw (List.mem_of_mem_drop m)
  have := clear _ m _ (src_mem w)
  exact early _ (by omega) _

#print axioms low_pair

def RelayJump (D : Pat→Prop) (Z : Pat) (r : R) :=
  ∃ t∈spanRows Z r, src t<cutLo r ∧ cutLo r<act r (src t) ∧
      Follow D (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r) (src t) (hd t) (stamp t) ∧
      (hd t=0 → Return D Z r (act r (src t))) ∧
      (t.1.length=3 → Return D Z r (act r (src t))) ∧
      (t.1.length=4 → cutLo r≤act r (hd t)) ∧
      (t.1.length=4 → act r (hd t)=cutLo r →
        let p := act r (src t)
        ClearAt (cutLo r) p Z ∧
          (∃ y∈Z.drop (p-1), src y=cutLo r ∧ Bad D (src y) (hd y) ∧
          cost (cutLo r) (hd r)≤cost (cutLo r) (hd y)))

def RelayClosure (D : Pat→Prop) :=
  ∀ Z r, Valid Z → Valid (Z++[r]) → Clean (Z++[r]) → D (Z++[r]) →
    3≤hd r → Raw.case (Z++[r])=.M → RelayJump D Z r → Ranked Z → Ranked (Z++[r])

theorem relay_no_bad (cl : Closed D) (hyp : RelayClosure D) : ∀ p b, ¬ Bad D p b := by
  intro p
  induction p using Nat.strong_induction_on with
  | h p early =>
    suffices ∀ k b, cost p b=k → ¬ Bad D p b from fun b=>this _ b rfl
    intro k
    induction k using Nat.strong_induction_on with
    | h k small =>
      rintro b eq ⟨Z,r,vz,v,c,d,a,fail,rfl,rfl⟩
      have cz := clean_pre c (List.prefix_append Z [r])
      have t := rowAt_last v
      have nic := c r (by simp) (by rw [t.own]; have := vz.base_len; omega)
      apply fail
      rcases nic with ⟨i,j,rfl⟩|⟨p,i,j,pa,rfl⟩|⟨h,_⟩
      · obtain ⟨nm,nl⟩ := root_case (i:=i) (j:=j) vz.starts
        refine Acc.intro _ ?_
        rintro Y ⟨k,hk⟩
        have aux : Y=Z := by
          cases e : Raw.case (Z++[([0,1,2,i,j],2)]) with
          | M => exact (nm e).elim
          | limit => exact (nl e).elim
          | zero => exact (step_zero e hk).elim
          | del => simpa using step_del e hk
          | successor => simpa using step_succ e hk
        rwa [aux]
      · exact limit_acc cl pa v vz cz d a early
      · have e : src r=cutLo r := if_neg (not_lt.mpr h)
        rw [e] at eq early small
        by_cases co : copied (Z++[r])=none
        · have cs : Raw.case (Z++[r])=.del := by
            unfold Raw.case
            rw [if_neg (by have := vz.base_len; simp; omega),if_pos co]
          refine Acc.intro _ ?_
          rintro Y ⟨k,hk⟩
          rwa [step_del cs hk,List.dropLast_concat]
        have fit := fits_of_copy v h co
        apply m_acc cl v vz cz d a h fit
        intro q hq l follow
        have bad := follow.bad
        by_cases late : cutLo r<act r (src q)
        · exact fail ((ranked_iff_acc v).mp (hyp Z r vz v c d h (high_case v h fit)
            ⟨q,hq,l,late,follow,fun zero=>gap_return cl v h early
              (fun _ lt=>small _ (lt.trans_eq eq) _ rfl) l late zero follow,
              fun sz=>triple_return cl v h early
                (fun _ lt=>small _ (lt.trans_eq eq) _ rfl) l late sz follow,
              fun sz=>low_pair cl early late sz follow,
              fun sz head=>pair_return cl v h early (fun _ lt=>small _ (lt.trans_eq eq) _ rfl)
                l late sz head follow⟩ ((ranked_iff_acc vz).mpr a)))
        obtain ⟨j,u⟩ := row_mem vz (sub_span hq)
        rcases descent t h u (fit.dom _ hq) l (not_lt.mp late) with lt|⟨same,lower⟩
        · exact early _ lt _ bad
        · rw [same] at bad
          exact small _ (lower.trans_eq eq) _ rfl bad

theorem clean_iff_relayClosure (cl : Closed D) :
    (∀ P, Valid P → Clean P → D P → Ranked P) ↔ RelayClosure D := by
  constructor
  · exact fun all Z r _ v c d _ _ _ _=>all _ v c d
  intro hyp P
  induction P using List.reverseRecOn with
  | nil =>
    intro v
    have := v.base_len; simp at this
  | append_singleton Z t ih =>
    intro v c d
    by_cases h : (Z++[t]).length=2
    · exact ⟨_,.zero (by simp [Raw.case,h])⟩
    have vz : Valid Z := by simpa using v.dropLast (by have := v.base_len; omega)
    have p := List.prefix_append Z [t]
    have a := (ranked_iff_acc vz).mp (ih vz (clean_pre c p) (cl.pre d p vz.starts))
    apply (ranked_iff_acc v).mpr
    by_contra no
    exact relay_no_bad cl hyp _ _ ⟨Z,t,vz,v,c,d,a,no,rfl,rfl⟩


theorem pair_two {a b c d n : ℕ} (ab : a<b) (bc : b<c) (cd : c<d) (_dn : d<n)
    (eq : r=([a,b,c,d,n,n+1],2)) (ht : hd t=a) (st : src t=b) :
    act r (hd t)=cutLo r ∧ act r (src t)=d := by
  subst r
  rw [ht,st]
  simp [act,cutLo,apEntry,fromEnd,List.getD,show a<c by omega,bc,
    show ¬d<a by omega,show ¬d<b by omega,show ¬b<a by omega,List.idxOf_cons_ne _ ab.ne]

#print axioms pair_two
#print axioms clean_iff_relayClosure
end LogicUnity.Lanes.AstraA8
