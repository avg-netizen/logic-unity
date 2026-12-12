import LogicUnity.Lanes.AstraA8.Echo

/-! Pair jumps, retaining both links and the location of the old donor. -/
namespace LogicUnity.Lanes.AstraA8.Transform
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo
open RawBLPWellFormed RawOrderedCopy RawReplicaSweep RawStableCopy RawCallOrder RawMacroLeaves
open RawStableFrontier RawStablePrefixAccess RawTransientClosure RawAffineTransient
variable {W Z T V H B : Pat} {r q t y : R} {c p i : ℕ} {o : Op}

def Tie (W : Pat) (q : R) (U : Pat) (u : R) :=
  ∃ t, Link (copyOp W q) (spanRows W q) t U u ∧ src t<cutLo q ∧
    act q (src t)=cutLo q ∧ src u=cutLo q ∧ (hd u=cutLo q ∨ hd u<3)

theorem pair_tie (f : Failure W q) (hc : 3≤hd q) (len : q.1.length=4)
    (early : Earlier (hd q)) :
    ∃ U u, Tie W q U u ∧ Failure U u ∧ W<+:U ∧ ClearAt (hd q) (cutLo q) U ∧
      ∀ y∈U.drop (cutLo q-1),src y=hd q → y∈W.drop (cutLo q-1) := by
  obtain ⟨test,d,no⟩ := f.copy hc
  obtain ⟨t,U,u,l,bad⟩ := failed_link test d no
  have v := f.six.1
  have a := rowAt_last v
  have b := cuts a
  have le : hd q≤cutLo q := head_le_cut a.increasing a.step_fits
  have F := act_ren a hc
  obtain ⟨pre,se,_,_⟩ := l.data
  have link := l
  obtain ⟨m,lt,B,z,_,_,_,s,_,_,_,_,rfl,rfl,_⟩ := l
  change src t≤(W.take (cutLo q-1)).length at lt
  rw [List.length_take] at lt
  have low : src t<cutLo q := by omega
  have dom := test.supported
  change OnRows (Dom q) (spanRows W q) at dom
  obtain ⟨_,ut⟩ := row_mem f.pre (sub_span m)
  have st := dom _ m _ (src_mem ut)
  have same : act q (src t)=cutLo q := by
    have cap := Five.short_image a len.le st low
    by_contra! ne
    obtain ⟨ex,h⟩ := external a (show act q (src t)<cutLo q by omega) st le_rfl
    have eq : src (mapRow (act q) z)=act q (src t) := se
    exact early _ (by change src (mapRow (act q) z)<hd q;omega) _ bad.bad
  have sr : src (mapRow (act q) z)=cutLo q := se.trans same
  have kind : hd (mapRow (act q) z)=cutLo q ∨ hd (mapRow (act q) z)<3 := by
    by_cases hi : 3≤hd (mapRow (act q) z)
    · have e := sr
      rw [src,if_neg (not_lt.mpr hi)] at e
      exact .inl (stopped v hc len.le f.pre m low same s bad.six.1 e
        (bad_fit bad.six.1 bad.pre bad.start bad.fail hi))
    exact .inr (by omega)
  refine ⟨_,_,⟨t,link,low,same,sr,kind⟩,bad,pre,?_⟩
  have gap : OnRows (fun x=>x<hd q ∨ cutLo q≤x) (B.map (mapRow (act q))) := by
    intro y my x mx
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp my
    obtain ⟨j,mj,rfl⟩ := List.mem_map.mp mx
    by_cases high : cutLo q≤act q j
    · exact .inr high
    obtain ⟨eq,h⟩ := external a (lt_of_not_ge high) (s _ (List.mem_append_left _ mw) _ mj) le_rfl
    exact .inl (eq.trans_lt h)
  have rwDrop : ((copyOp W q).out B).drop (cutLo q-1) =
      W.drop (cutLo q-1)++B.map (mapRow (act q)) :=
    List.drop_append_of_le_length (by change cutLo q-1≤W.length; omega)
  refine ⟨?_,?_⟩
  · unfold ClearAt
    rw [rwDrop]
    intro y my x mx
    rcases List.mem_append.mp my with old|new
    · exact pair_clear v f.pre f.start f.fail hc len y old x mx
    have := gap _ new _ mx
    omega
  · rw [rwDrop]
    intro y my sy
    rcases List.mem_append.mp my with old|new
    · exact old
    obtain ⟨_,uy⟩ := row_mem bad.pre (List.mem_append_right W new)
    have := gap _ new _ (src_mem uy)
    have strict : hd q<cutLo q := lt_of_le_of_ne le (fun e=>by have := head_cut_short a e;omega)
    omega

/-- Positive data on the two linked requests, including the old position.
The second request reads the entire old suffix through the donor. -/
def ReturnAt (Z : Pat) (c p : ℕ) (W : Pat) (q : R) (y : R) (T : Pat) (r : R) :=
  ∃ U u, Tie W q U u ∧ W<+:U ∧ ClearAt c p U ∧ Echo U c p y T r ∧ U<+:T ∧
    y∈Z.drop (p-1) ∧ src y=c ∧ src r=c ∧ hd r=hd y ∧ y.1.length=6 ∧ r.1.length=6 ∧
    3≤hd r ∧ hd r<c ∧ U.length<cutHi r ∧ U.drop (c-1)<+:spanRows T r ∧
    p≤fromEnd y.1 2 ∧ fromEnd y.1 2<cutHi r ∧ y∈spanRows T r

theorem pair_lift (f : Failure W q) (hc : 3≤c) (cp : c<p)
    (eq : hd q=c) (sr : src q=p) (len : q.1.length=4)
    (early : Earlier c) (old : ∀ y∈W.drop (p-1),src y=c → Bad Six c (hd y) → y∈Z.drop (p-1)) :
    ∃ y T r, ReturnAt Z c p W q y T r ∧ Failure T r := by
  have hi : 3≤hd q := by omega
  rw [src,if_neg (not_lt.mpr hi)] at sr
  obtain ⟨U,u,tie,bad,pre,clear,mem⟩ := pair_tie f hi len (by rwa [eq])
  obtain ⟨t,_,_,_,su,kind⟩ := id tie
  rw [eq,sr] at clear mem
  rw [sr] at su kind
  have bound : p≤U.length := by
    have := pre.length_le;have := cuts (rowAt_last f.six.1);omega
  obtain ⟨y,T,r,e,g⟩ := echo_of_failure bad hc cp clear su kind
  obtain ⟨inc,m,_,_,_,_,_⟩ := e.data bad.pre hc cp bound clear
  have h := e.reaches bad.pre hc cp bound clear g early
  obtain ⟨sy,se,he,_⟩ := id h
  have b := g.bad
  rw [se,he] at b
  exact ⟨_,_,_,⟨U,u,tie,pre,clear,e,inc,old _ (mem _ m sy) sy b,h⟩,g⟩

/-- The only remaining old suppliers of failed returns in the pair case
are high sixes at the original cut. -/
theorem pair_follow (v : Valid (Z++[r])) (hi : 3≤hd r)
    (early : Earlier (cutLo r))
    (small : ∀ b,cost (cutLo r) b<cost (cutLo r) (hd r)→¬Bad Six (cutLo r) b)
    (m : t∈spanRows Z r) (l : src t<cutLo r) (jump : cutLo r<act r (src t))
    (len : t.1.length=4) (head : act r (hd t)=cutLo r)
    (follow : Follow Six (Z.take (cutLo r-1)) Z (spanRows Z r) (Dom r) (act r)
      (src t) (hd t) (stamp t)) :
    let p := act r (src t)
    ∃ W q y T u, Link (copyOp Z r) (spanRows Z r) t W q ∧ Failure W q ∧
      ReturnAt Z (cutLo r) p W q y T u ∧ Failure T u ∧ hd r≤hd y := by
  intro p
  have a := rowAt_last v
  have bd := cuts a
  have F := act_ren a hi
  have le : hd r≤cutLo r := head_le_cut a.increasing a.step_fits
  have hc : 3≤cutLo r := by omega
  obtain ⟨B,z,s,h,g,sup,path,vx,cx,ax,se,he,vw,vy,cy,dy,below,aw,no⟩ := follow
  let W := Z++B.map (mapRow (act r))
  let q := mapRow (act r) z
  have link : Link (copyOp Z r) (spanRows Z r) t W q :=
    ⟨m,by change src t≤(Z.take (cutLo r-1)).length;rw [List.length_take];omega,
      B,z,s,h,g,sup,path,vx,cx,ax,rfl,rfl,se,he,vw,vy,cy,below,aw⟩
  have f : Failure W q := ⟨vw,dy,aw,no⟩
  have bound : p≤Z.length := by
    have ds := sup z (by simp) _ (src_mem (rowAt_last vx))
    rw [s] at ds
    exact F.low ds (by omega)
  have old : ∀ y∈W.drop (p-1),src y=cutLo r → Bad Six (cutLo r) (hd y) → y∈Z.drop (p-1) := by
    unfold W
    rw [List.drop_append_of_le_length (by omega)]
    intro y my sy bad
    rcases List.mem_append.mp my with orig|new
    · exact orig
    obtain ⟨w,mw,rfl⟩ := List.mem_map.mp new
    obtain ⟨i,uw⟩ := row_mem vx (List.mem_append_left _ (List.mem_append_right _ mw))
    have dom := sup w (List.mem_append_left _ mw)
    rw [F.src w (dom _ (head_mem uw))] at sy
    rw [F.head] at bad
    have low : src w<cutLo r := by
      by_contra! b
      rw [F.shift _ (by omega)] at sy;omega
    rcases descent a hi uw dom low sy.le with lt|⟨_,lt⟩
    · omega
    exact (small _ lt bad).elim
  obtain ⟨y,T,u,ret,bad⟩ := pair_lift f hc jump (he.trans head) se
    (link.data.2.2.2.trans len) early old
  refine ⟨W,q,y,T,u,link,f,ret,bad,?_⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,e,hy,_,_,_,lt,_⟩ := ret
  have b := bad.bad
  rw [e,hy] at b
  by_contra! ne
  have lt' : hd r<cutLo r := by
    by_contra! z
    have eq : hd r=cutLo r := by omega
    have fix := act_eq a (x:=src t) (y:=src t) (by
      unfold apEntry
      erw [if_neg (show ¬cutHi r<src t by omega),if_pos (show src t<hd r by omega)])
    omega
  exact small _ (by unfold cost;split_ifs <;> omega) b

#print axioms pair_tie
#print axioms pair_lift
#print axioms pair_follow
end LogicUnity.Lanes.AstraA8.Transform
