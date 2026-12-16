import LogicUnity.CrossRepo.AppFiniteMTransport
import LogicUnity.CrossRepo.AppSingleLevelPathBudget
import LogicUnity.CrossRepo.AppSuccessorChunks

namespace LogicUnity.CrossRepo.AppSingleLevelQiEvaluator

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LaverFBridge
open RawBLPWellFormed RawStableCopy RawTransientClosure RawCallOrder QiEvaluator
open AppFiniteCriticalAction AppFiniteSourceSupply AppFiniteLimitTransport
open AppMixedSuffix (copies_add)
open AppSuccessorChunks (head copies_middle successor_shape)
open AppSingleLevelPathBudget (Chart)

def Jump (K u v : ℕ) := ∃ h : LTerm, sigN K h = u ∧ actN K h u = v

theorem Jump.transport {K u v} (h : Jump K u v) (f : LTerm) :
    Jump K (actN K f u) (actN K f v) := by
  obtain ⟨w,hw,ha⟩ := h
  exact ⟨.dot f w,by rw [sigN_app,hw],by rw [actN_app,ha]⟩

theorem Jump.trans {K u v w} (h : Jump K u v) (g : Jump K v w) (hv : v<K) :
    Jump K u w := by
  obtain ⟨f,fc,fa⟩ := g
  obtain ⟨e,ec,ea⟩ := h
  have uk : u<K := by
    by_contra! bad
    have eq : sigN K e=K := le_antisymm (sigN_le _ _) (ec.symm ▸ bad)
    have h := top_identity eq (show u≤K from ec ▸ sigN_le K e)
    rw [ea] at h
    omega
  have uv : u<v := by
    have h := actN_moves (a:=e) (ec.symm ▸ uk)
    rwa [ec,ea] at h
  have fix : actN K f u=u := actN_fix (fc.symm ▸ uv)
  have r := Jump.transport (show Jump K u v from ⟨e,ec,ea⟩) f
  rwa [fix,fa] at r

theorem finite_jump {K u v : ℕ} {θ : ℕ → ℕ} (lt : u<v) (act : ∀ k≤v, θ k<K)
    (adj : ∀ k, u≤k → k<v → Jump K (θ k) (θ (k+1))) : Jump K (θ u) (θ v) := by
  induction v with
  | zero => omega
  | succ v ih =>
    by_cases e : u=v
    · exact e ▸ adj v (by omega) (by omega)
    · exact (ih (by omega) (fun k hk => act k (by omega)) (fun k a b => adj k a (by omega))).trans
        (adj v (by omega) (by omega)) (act v (by omega))

theorem get_row {K θ P ws} (R : Rows K θ P ws) {i : ℕ} (hi : i<P.length) :
    ∃ j : LTerm, Row K j (P[i].1.map θ) P[i].2 := by
  have hw : i<ws.length := R.length_eq ▸ hi
  exact ⟨ws[i],R.get hi hw⟩


theorem named_adjacent {K θ P ws} (v : Valid P) (R : Rows K θ P ws)
    (g : Good K θ (P.length+1)) : ∀ k≤P.length, Jump K (θ k) (θ (k+1)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    by_cases hsmall : k<2
    · have hz := v.base_len
      have e := v.starts.getElem (i := 0) (show 0<base.length by decide)
      obtain ⟨w,hw⟩ := get_row R (i:=0) (by omega)
      have eq : P[0]'(by omega) = ([0,1,2],1) := e.symm
      have hw : Row K w [θ 0,θ 1,θ 2] 1 := by simpa only [eq,List.map_cons,List.map_nil] using hw
      have h0 : sigN K w = θ 0 := hw.1.2
      have h1 : actN K w (θ 0) = θ 1 := hw.2 0 (by simp)
      have h2 : actN K w (θ 1) = θ 2 := hw.2 1 (by simp)
      interval_cases k
      · exact ⟨w,h0,h1⟩
      · have a := Jump.transport (show Jump K (θ 0) (θ 1) from ⟨w,h0,h1⟩) w
        rwa [h1,h2] at a
    · have idx : k-1<P.length := by omega
      let r := P[k-1]
      have row : RowAt k r := by simpa only [show k-1+1=k by omega] using v.rows (k-1) idx
      obtain ⟨j,act⟩ := get_row R idx
      have hfit := row.step_fits
      have hpos := row.step_pos
      let a := fromEnd r.1 (r.2+2)
      let b := fromEnd r.1 (r.2+1)
      have ab : a<b := by
        let p := r.1.length-(r.2+2)
        let q := r.1.length-(r.2+1)
        have hp : p<r.1.length := by dsimp [p]; omega
        have hq : q<r.1.length := by dsimp [q]; omega
        have pq : p<q := by dsimp [p,q]; omega
        dsimp [a,b,fromEnd]
        rw [List.getD_eq_getElem _ _ hp, List.getD_eq_getElem _ _ hq]
        exact List.pairwise_iff_getElem.mp row.increasing _ _ hp hq pq
      have bk : b≤k :=
        (fromEnd_antitone row.increasing (show 0<2 by decide) (show 2≤r.2+1 by omega)
          (by omega)).trans row.own.le
      have e := (finite_jump (K:=K) (θ:=θ) ab
        (fun x h => (g.le (h.trans (bk.trans (by omega))) le_rfl).trans_lt g.active)
        (fun x _ h => ih x (h.trans_le bk) (by omega))).transport j
      have ea := (AppFiniteMTransport.cut_image act hfit).trans (congrArg θ row.own)
      have eb := (AppFiniteMTransport.ceiling_image act hfit).trans (congrArg θ row.next)
      rwa [ea,eb] at e

theorem named_jump {K θ P ws} (v : Valid P) (R : Rows K θ P ws) (g : Good K θ (P.length+1))
    {a b : ℕ} (ab : a<b) (bd : b≤P.length+1) : Jump K (θ a) (θ b) :=
  finite_jump ab (fun k h => (g.le (h.trans bd) le_rfl).trans_lt g.active)
    (fun k _ hi => named_adjacent v R g k (by omega))

theorem extend_end {K m c a u v} (pos : 0<m) (L : Lined K c m a u)
    (jump : Jump K u v) (active : u<K) : Lined K c m a v := by
  cases m with
  | zero => omega
  | succ m =>
    obtain ⟨z,prev,w,crit,first,last⟩ := L
    obtain ⟨k,hc,ha⟩ := jump
    have cz := (Lined.start prev).trans_le (Lined.le prev)
    have zu : z<u := by
      have hh : actN K w c<K := (actN_mono K w cz.le).trans_lt (last ▸ active)
      have h := actN_strict_active (a:=w) cz hh
      rwa [first,last] at h
    have fixc : actN K k c=c := actN_fix (hc.symm ▸ cz.trans zu)
    have fixz : actN K k z=z := actN_fix (hc.symm ▸ zu)
    refine ⟨z,prev,.dot k w,by rw [sigN_app,crit,fixc],?_,?_⟩
    · rw [←fixc,actN_app,first,fixz]
    · rw [←fixz,actN_app,last,ha]

theorem rebase {K θ P ws} (v : Valid P) (R : Rows K θ P ws) (g : Good K θ (P.length+1))
    {j : ℕ} (j2 : 2≤j) (hi : j≤P.length+1) :
    ∃ w : LTerm, Row K w [θ 0,θ 1,θ j] 1 := by
  have hz := v.base_len
  have e := v.starts.getElem (i := 0) (show 0<base.length by decide)
  obtain ⟨w,hw⟩ := get_row R (i:=0) (by omega)
  have eq : P[0]'(by omega) = ([0,1,2],1) := e.symm
  have hw' : Row K w [θ 0,θ 1,θ 2] 1 := by simpa only [eq,List.map_cons,List.map_nil] using hw
  rcases j2.eq_or_lt with rfl | j2
  · exact ⟨w,hw'⟩
  · obtain ⟨k,hc,ha⟩ := named_jump v R g j2 hi
    have z := hw'.transport k
    have f0 : actN K k (θ 0)=θ 0 := by
      have a : θ 0 < θ 2 := g.mono (by decide) (j2.le.trans hi)
      exact actN_fix (by simpa only [hc] using a)
    have f1 : actN K k (θ 1)=θ 1 := by
      have a : θ 1 < θ 2 := g.mono (by decide) (j2.le.trans hi)
      exact actN_fix (by simpa only [hc] using a)
    exact ⟨.dot k w,by simpa only [List.map_cons,List.map_nil,f0,f1,ha] using z⟩


theorem rows_unshift {K θ B w a d}
    (r : Rows K θ (B.map (mapRow (sh a d))) w) : Rows K (θ ∘ sh a d) B w := by
  induction B generalizing w with
  | nil => cases r; exact .nil
  | cons b bs ih =>
    cases r with
    | cons hr rest =>
      refine .cons ?_ (ih rest)
      simpa only [mapRow,List.map_map] using hr

theorem chunk {K B N j θ w} (b : 0 < B.length) (hj : j<N)
    (valid : Valid (head++RawTransientClosure.copies 2 B N)) (R : Rows K θ (head++RawTransientClosure.copies 2 B N) w)
    (mono : Good K θ ((head++RawTransientClosure.copies 2 B N).length+1)) :
    ∃ wo q, Good K (θ ∘ sh 2 (B.length*j)) ((head++B).length+1) ∧
      Rows K (θ ∘ sh 2 (B.length*j)) (head++B) wo ∧ wo.getLast? = some q ∧
      (j+1=N → w.getLast? = some q) ∧
      (θ ∘ sh 2 (B.length*j)) 0 = θ 0 ∧
      (θ ∘ sh 2 (B.length*j)) 1 = θ 1 ∧
      (θ ∘ sh 2 (B.length*j)) 2 = θ (2+B.length*j) ∧
      (θ ∘ sh 2 (B.length*j)) ((head++B).length+1) = θ (2+B.length*(j+1)) := by
  let A := head++RawTransientClosure.copies 2 B j
  let D := B.map (mapRow (sh 2 (B.length*j)))
  let C := (RawTransientClosure.copies 2 B (N-j-1)).map (mapRow (sh 2 (B.length*(j+1))))
  have form : head++RawTransientClosure.copies 2 B N = (A++D)++C := by
    rw [copies_middle 2 B j N hj]
    simp [A,D,C,List.append_assoc]
  have W : Rows K θ ((A++D)++C) w := form ▸ R
  let u := w.take (A++D).length
  let r := u.take A.length
  let t := u.drop A.length
  let l := w.drop (A++D).length
  have S : Rows K θ (A++D) u := W.split.1
  have V : Rows K θ D t := S.split.2
  have split : w = r++t++l := by simp [u,r,t,l,List.take_append_drop]
  have ht : t.length = B.length := by rw [←V.length_eq]; simp [D]
  obtain ⟨q,hq⟩ : ∃ q, t.getLast? = some q := by
    cases alt : t.getLast? with
    | none =>
      have z := List.getLast?_eq_none_iff.mp alt
      simp [z] at ht
      omega
    | some q => exact ⟨q,rfl⟩
  have Pj : B.length*j ≤ B.length*N := Nat.mul_le_mul_left _ hj.le
  have Pj' : B.length*(j+1) ≤ B.length*N := Nat.mul_le_mul_left _ hj
  have ej : 2+B.length*j ≤ (head++RawTransientClosure.copies 2 B N).length+1 := by simp [head,copies_len]; omega
  have endidx : sh 2 (B.length*j) ((head++B).length+1) = 2+B.length*(j+1) := by
    have e : (head++B).length+1 = 2+B.length := by simp [head]; omega
    rw [e,sh,if_neg (by omega),Nat.mul_succ]; omega
  have ea : sh 2 (B.length*j) ((head++B).length+1) ≤ (head++RawTransientClosure.copies 2 B N).length+1 := by
    rw [endidx]
    simp [head,copies_len]; omega
  obtain ⟨g,hg⟩ := rebase valid R mono (by omega) ej
  have endq : j+1=N → w.getLast? = some q := by
    intro endj
    have e : C = [] := by simp [C,← endj,RawTransientClosure.copies]
    have h : C.length = l.length := W.split.2.length_eq
    have z : l=[] := List.length_eq_zero_iff.mp (by simpa [e] using h.symm)
    rw [split,z,List.append_nil,List.getLast?_append_of_ne_nil _ (by intro zz; simp [zz] at hq),hq]
  refine ⟨g::t,q,⟨?_,?_⟩,?_,?_,endq,?_,?_,?_,congrArg θ endidx⟩
  · intro i v ij vb
    exact mono.mono (shift_mono 2 (B.length*j) ij) (((shift_mono 2 (B.length*j)).monotone vb).trans ea)
  · exact (mono.le ea le_rfl).trans_lt mono.active
  · apply List.Forall₂.cons _ (rows_unshift V)
    simpa [head,Function.comp_def,sh] using hg
  · change ([g]++t).getLast? = some q
    rw [List.getLast?_append_of_ne_nil _ (by intro e; simp [e] at hq),hq]
  · simp [sh]
  · simp [sh]
  · simp [sh]

theorem successor_unfold {K P θ w J m}
    (v : Valid P) (tag : Raw.case P = .successor) (R : Rows K θ P w)
    (mono : Good K θ (P.length+1)) (pl : w.getLast? = some J)
    (pos : 0<m) (lining : Lined K (θ 0) m (θ 1) (θ 2)) :
    ∃ (B : Pat) (ψ : ℕ → ℕ) (wo : List LTerm) (q : LTerm),
      P.dropLast=head++B ∧ 0<B.length ∧ Valid (head++B) ∧
      Valid (head++RawTransientClosure.copies 2 B (2^m)) ∧
      Good K ψ ((head++RawTransientClosure.copies 2 B (2^m)).length+1) ∧
      Rows K ψ (head++RawTransientClosure.copies 2 B (2^m)) wo ∧ wo.getLast? = some q ∧
      (∀ j≤2, ψ j = θ j) ∧ ψ ((head++RawTransientClosure.copies 2 B (2^m)).length+1) = θ (P.length+1) ∧
      depth (θ (P.length+1)) q < depth (θ (P.length+1)) J := by
  obtain ⟨sz,pEq⟩ := successor_shape v tag
  let Y := P.dropLast
  have len : Y.length+1=P.length := by simp [Y,List.length_dropLast]; omega
  have vy : Valid Y := v.dropLast sz
  obtain ⟨T,tEq⟩ := vy.starts
  let B : Pat := [([0,1,2,3],1)]++T
  have hy : Y = head++B := by simpa [base,head,B] using tEq.symm
  have b : 0<B.length := by simp [B]
  let r : Raw.Row × ℕ := ([0,1,2,P.length,P.length+1],2)
  change P=Y++[r] at pEq
  have rr : P.getLast?=some r := by rw [pEq]; simp
  obtain ⟨s,rs,act⟩ := R.last pl
  have se : s=r := Option.some.inj (rs.symm.trans rr)
  subst s
  have act' : Row K J (θ 0::θ 1::θ 2::θ P.length::[θ (P.length+1)]) 2 := act
  obtain ⟨⟨_,jcrit⟩,acts⟩ := act'
  have jc : actN K J (θ 0) = θ (head.length+1) := acts 0 (by simp)
  have jx : actN K J (θ 1) = θ ((head++B).length+1) := by
    rw [← hy,len]
    exact acts 1 (by simp)
  have jy : actN K J (θ 2) = θ (P.length+1) := acts 2 (by simp)
  have RY : Rows K θ Y (w.take Y.length) := ((pEq ▸ R).split).1
  have RB : Rows K θ (head++B) (w.take Y.length) := hy ▸ RY
  obtain ⟨RH,RT⟩ := RB.split
  let t := (w.take Y.length).drop head.length
  have tne : t ≠ [] := by
    have e : B.length=t.length := RT.length_eq
    intro z; rw [z,List.length_nil] at e; omega
  obtain ⟨q,hq⟩ : ∃ q, t.getLast? = some q := by
    cases h : t.getLast? with
    | none => exact (tne (List.getLast?_eq_none_iff.mp h)).elim
    | some q => exact ⟨q,rfl⟩
  have vB : Valid (head++B) := hy ▸ vy
  have GD : Good K θ ((head++B).length+1) := mono.restrict (by rw [←hy,len]; omega)
  obtain ⟨ψ,wo,k,mp,kept,RH',RT',vQ,cap,last,steps⟩ :=
    realize_copies RH RT vB GD hq jc jx lining (jy.symm ▸ mono.active)
  change Rows K ψ (RawTransientClosure.copies 2 B (2^m)) wo at RT'
  change Valid (head++RawTransientClosure.copies 2 B (2^m)) at vQ
  rw [jy] at cap
  obtain ⟨l,pre,app,crit⟩ := steps pos
  let ws := (w.take Y.length).take head.length ++ wo
  have RQ : Rows K ψ (head++RawTransientClosure.copies 2 B (2^m)) ws := RH'.append RT'
  have lk : ws.getLast? = some k := by
    dsimp [ws]
    rw [List.getLast?_append_of_ne_nil _ (by intro e; simp [e] at last),last]
  have cf : sigN K (.dot J l) < θ (P.length+1) := by
    rw [crit]
    exact mono.mono (by change 2 < P.length+1; omega) le_rfl
  have d₁ : depth (θ (P.length+1)) k < depth (θ (P.length+1)) (.dot J l) :=
    app.symm ▸ depth_drop cf mono.active.le pre
  have d₂ := depth_drop (last_active R v mono pl) mono.active.le l
  refine ⟨B,ψ,ws,k,hy,b,vB,vQ,mp,RQ,lk,?_,cap,d₁.trans d₂⟩
  intro j hj
  apply kept
  rw [← hy,len]
  omega


theorem lined_transport (K : ℕ) (f : LTerm) :
    ∀ {m c x y : ℕ}, Lined K c m x y → actN K f y<K →
      Lined K (actN K f c) m (actN K f x) (actN K f y)
  | 0, _, _, _, ⟨h, rfl⟩, hy => ⟨actN_strict_active h ((actN_mono K f h.le).trans_lt hy),rfl⟩
  | _+1, _, _, _, ⟨z,hz,a,hca,hac,haz⟩, hy =>
    ⟨actN K f z, lined_transport K f hz ((actN_mono K f (by
          have e := actN_mono K a ((Lined.start hz).le.trans (Lined.le hz))
          simpa only [hac,haz] using e)).trans_lt hy),
      .dot f a, by rw [sigN_app,hca],by rw [actN_app,hac],by rw [actN_app,haz]⟩

theorem lined_append {K c m x y z} (X : Lined K c m x y) :
    ∀ {n}, Lined K c n y z → Lined K c (m+n) x z := by
  intro n
  induction n generalizing z with
  | zero => rintro ⟨_,rfl⟩; simpa using X
  | succ n ih =>
    rintro ⟨w,hw,a,hc,ha,hb⟩
    exact ⟨w,ih hw,a,hc,ha,hb⟩

theorem lined_comp :
    ∀ (n : ℕ) {K m c x y z : ℕ}, Lined K c m x y → Lined K x n y z →
      z<K → Lined K c (m*2^n) x z := by
  intro n
  induction n with
  | zero => rintro K m c x y z X ⟨_,rfl⟩ _; simpa using X
  | succ n ih =>
    rintro K m c x y z X ⟨μ,H,l,lc,lx,ly⟩ active
    have pos := Lined.start X
    have fix : actN K l c = c := by apply actN_fix; rwa [lc]
    have b : actN K l y < K := (actN_mono K l (Lined.le H)).trans_lt (ly ▸ active)
    have B := lined_transport K l X b
    rw [fix,lx] at B
    have C := lined_transport K l H (ly ▸ active)
    rw [lx,ly] at C
    have mu_le : μ ≤ z := by
      have e := actN_mono K l ((Lined.start H).le.trans (Lined.le H))
      rwa [lx,ly] at e
    have A := ih X H (mu_le.trans_lt active)
    have D := ih B C active
    simpa [pow_succ,mul_two,mul_add] using lined_append A D

theorem base_output {K m c x y z w} (L : Lined K c m x y)
    (first : actN K w c=x) (second : actN K w x=y)
    (third : actN K w y=z) (active : z<K) :
    Lined K c (m*2^m) x z := by
  have T := lined_transport K w L (third ▸ active)
  rw [first,second,third] at T
  exact lined_comp m L T active

theorem finite_gap {K : ℕ} (a : LTerm) {x y : ℕ} (xy : x≤y) (active : actN K a y<K) :
    actN K a x + (y-x) ≤ actN K a y := by
  induction y with
  | zero => obtain rfl : x=0 := by omega
            simp
  | succ y ih =>
    rcases xy.lt_or_eq with h | rfl
    · have pre := (actN_mono K a (Nat.le_succ y)).trans_lt active
      have adj := actN_strict_active (a:=a) (Nat.lt_succ_self y) pre
      specialize ih (by omega) pre
      change actN K a y < actN K a (y+1) at adj
      omega
    · simp

theorem lined_pow {K m c x y} (L : Lined K c m x y) (active : y<K) : c+2^m≤y := by
  induction m generalizing y with
  | zero => obtain ⟨h,rfl⟩ := L; simpa using h
  | succ m ih =>
    obtain ⟨z,H,w,wc,wx,wy⟩ := L
    have cz := (Lined.start H).le.trans (Lined.le H)
    have delta := finite_gap w cz (wy ▸ active)
    rw [wx,wy] at delta
    have low := ih H (by omega)
    rw [pow_succ]
    omega

theorem succ_trace {K m P} (C : Chart K m P) (tag : Raw.case P = .successor) (hm : 0<m)
    {f : ℕ → Option ℕ} (pos : ∀ {x y}, f x=some y → 0<y)
    (ih : ∀ n (D : Chart K n P.dropLast), 0<n → D.key<C.key →
      ∃ u, f n=some u ∧ Lined K (D.theta 0) u (D.theta 1) D.top) :
    ∃ u, QiEvaluator.iterate f (2^m) m=some u ∧ Lined K (C.theta 0) u (C.theta 1) C.top := by
  obtain ⟨B,ψ,ws,q,split,b,vB,vQ,mp,R,lastP,low,top,dd⟩ :=
    successor_unfold C.valid tag C.rows C.good C.last hm C.lined
  let e := fun j : ℕ => ψ (2+B.length*j)
  have first : e 0=C.theta 2 := by simpa [e] using low 2 (by decide)
  have tidx : (head++RawTransientClosure.copies 2 B (2^m)).length+1 = 2+B.length*(2^m) := by
    simp [head,copies_len]; omega
  have top' : e (2^m)=C.top := by
    unfold Chart.top
    rw [←top,tidx]
  have go : ∀ i < 2^m, ∀ n, Lined K (C.theta 0) n (C.theta 1) (e i) → 0<n →
      ∃ u, f n=some u ∧ Lined K (C.theta 0) u (C.theta 1) (e (i+1)) := by
    intro i hi n lin hn
    obtain ⟨wo,p,g,rc,hp,lastChunk,c0,c1,c2,ct⟩ := chunk b hi vQ R mp
    let χ := ψ ∘ sh 2 (B.length*i)
    have l0 : χ 0=C.theta 0 := c0.trans (low 0 (by decide))
    have l1 : χ 1=C.theta 1 := c1.trans (low 1 (by decide))
    have vY : Valid P.dropLast := split.symm ▸ vB
    have g' : Good K χ (P.dropLast.length+1) := split.symm ▸ g
    have r' : Rows K χ P.dropLast wo := split.symm ▸ rc
    have lin' : Lined K (χ 0) n (χ 1) (χ 2) := by
      have h2 : χ 2=e i := c2
      rwa [l0,l1,h2]
    let D : Chart K n P.dropLast := ⟨vY,χ,g',wo,r',p,hp,lin'⟩
    have te : D.top = e (i+1) := by unfold Chart.top; change χ (P.dropLast.length+1) = _; rw [split]; exact ct
    have key : D.key<C.key := by
      by_cases last : i+1=2^m
      · have eq : p=q := Option.some.inj ((lastChunk last).symm.trans lastP)
        have t : D.top=C.top := te.trans (last ▸ top')
        unfold Chart.key
        rw [t,show D.word=q from eq]
        exact Nat.add_lt_add_left dd _
      · have mj : B.length*(i+1)<B.length*(2^m) := Nat.mul_lt_mul_of_pos_left (by omega) b
        have idx : 2+B.length*(i+1) < (head++RawTransientClosure.copies 2 B (2^m)).length+1 := by rw [tidx]; omega
        have drop : D.top<C.top := by
          rw [te]
          unfold Chart.top
          rw [←top]
          exact mp.mono idx le_rfl
        exact D.key_lt.trans_le ((Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt drop)).trans
          (Nat.le_add_right ..))
    obtain ⟨u,run,L⟩ := ih n D hn key
    change Lined K (χ 0) u (χ 1) D.top at L
    exact ⟨u,run,by simpa only [te,l0,l1] using L⟩
  have loop : ∀ j≤2^m, ∃ u, QiEvaluator.iterate f j m=some u ∧ 0<u ∧
      Lined K (C.theta 0) u (C.theta 1) (e j) := by
    intro j
    induction j with
    | zero => intro _; exact ⟨m,rfl,hm,first.symm ▸ C.lined⟩
    | succ j ih =>
      intro hj
      obtain ⟨t,old,ht,l⟩ := ih (by omega)
      obtain ⟨u,run,L⟩ := go j (by omega) t l ht
      exact ⟨u,by rw [QiEvaluator.iterate,old,Option.bind_some,run],pos run,L⟩
  obtain ⟨out,run,_,l⟩ := loop (2^m) le_rfl
  exact ⟨out,run,top' ▸ l⟩

theorem eval_chart {K : ℕ} : ∀ fuel {P : Pat} {m : ℕ} (C : Chart K m P),
    0<m → C.key<fuel →
    ∃ u, eval fuel P m=some u ∧ Lined K (C.theta 0) u (C.theta 1) C.top := by
  intro fuel
  induction fuel with
  | zero => intro P m C hm b; omega
  | succ fuel ih =>
    intro P m C hm budget
    have enough {n Q} (D : Chart K n Q) (down : D.key<C.key) : D.key<fuel :=
      down.trans_le (Nat.le_of_lt_succ budget)
    cases tag : Raw.case P with
    | zero =>
      have eq : P.length=2 := by
        by_contra h
        simp only [Raw.case,if_neg h] at tag
        split at tag
        · contradiction
        · unfold kind at tag
          rw [if_neg h] at tag
          cases e : P.getLast? with
          | none => simp [e] at tag
          | some r =>
            obtain ⟨s,l⟩ := r
            rw [e] at tag
            change (if s.take 3=[0,1,2] ∧ s.length=6 ∧ l=3 then Case.limit
              else if s.take 3=[0,1,2] ∧ s.length=5 then Case.successor else Case.M)=Case.zero at tag
            split at tag
            · contradiction
            · split at tag <;> contradiction
      have baseEq : base=P := C.valid.starts.eq_of_length (by simpa [base] using eq.symm)
      obtain ⟨r,lr,act⟩ := C.rows.last C.last
      have ri : r=([0,1,2,3],1) := by rw [←baseEq] at lr; simpa [base] using lr.symm
      subst r
      have a : Row K C.word [C.theta 0,C.theta 1,C.theta 2,C.theta 3] 1 := act
      have top : C.top=C.theta 3 := by unfold Chart.top; rw [eq]
      have active : C.theta 3<K := top ▸ C.good.active
      exact ⟨_, by simp [eval,tag,hm.ne'], top.symm ▸
        base_output C.lined (a.2 0 (by simp)) (a.2 1 (by simp)) (a.2 2 (by simp)) active⟩
    | del =>
      have sz : 2<P.length := by
        have b := C.valid.base_len
        by_contra! e
        have t : P.length=2 := by omega
        simp [Raw.case,t] at tag
      let Y := P.dropLast
      have vY : Valid Y := C.valid.dropLast sz
      have len : Y.length+1=P.length := by simp [Y,List.length_dropLast]; omega
      let wy := C.words.take Y.length
      have rY : Rows K C.theta Y wy := by
        rw [show Y=P.take Y.length by simp [Y,List.dropLast_eq_take]]
        exact AppFiniteMTransport.take_rows C.rows (by omega)
      obtain ⟨q,hq⟩ := AppSingleLevelPathBudget.rows_last_exists rY vY
      let D : Chart K m Y := ⟨vY,C.theta,C.good.restrict (by omega),wy,rY,q,hq,C.lined⟩
      have down : D.top < C.top := C.good.mono (by omega) le_rfl
      have key := AppSingleLevelPathBudget.Chart.key_of_top_lt C D down
      obtain ⟨out,co,lc⟩ := ih D hm (enough D key)
      have lc' : Lined K (C.theta 0) out (C.theta 1) (C.theta P.length) := by
        change Lined K (C.theta 0) out (C.theta 1) (C.theta (Y.length+1)) at lc
        rwa [len] at lc
      have j := named_jump C.valid C.rows C.good (a:=P.length) (b:=P.length+1) (by omega) le_rfl
      exact ⟨out,(by simpa [eval,tag,hm.ne',Y] using co),
        extend_end (eval_sound co).positive.2 lc' j
          ((C.good.le (Nat.le_succ _) le_rfl).trans_lt C.good.active)⟩
    | successor =>
      obtain ⟨out,co,l⟩ := succ_trace C tag hm
        (f:=fun n=>eval fuel P.dropLast n) (fun r => (eval_sound r).positive.2)
        (fun n D hn down => ih D hn (enough D down))
      exact ⟨out,by simpa [eval,tag,hm.ne'] using co,l⟩
    | limit =>
      have m' : m-1+1=m := by omega
      have L : Lined K (C.theta 0) (m-1+1) (C.theta 1) (C.theta 2) := by rw [m']; exact C.lined
      obtain ⟨Q,ψ,wo,q,l,prev,run,g,v,R,hq,keep,cap,lined,app,d1,d2⟩ :=
        realize_limit_step (m:=m-1) C.valid tag C.rows C.good C.last L
      let D : Chart K m Q := ⟨v,ψ,g,wo,R,q,hq,m' ▸ lined⟩
      have dt : D.top=C.top := cap
      have key : D.key<C.key := by
        unfold Chart.key
        rw [dt]
        exact Nat.add_lt_add_left (d1.trans d2) _
      obtain ⟨out,co,lc⟩ := ih D hm (enough D key)
      have st : E P m=some Q := by simpa [rawStep,tag,m'] using run
      have base := C.valid.base_len
      change Lined K (ψ 0) out (ψ 1) D.top at lc
      exact ⟨out,by simp [eval,tag,hm.ne',st,co],
        by simpa only [keep 0 (by omega),keep 1 (by omega),dt] using lc⟩
    | M =>
      have cp : copied P ≠ none := by
        intro e
        unfold Raw.case at tag
        split at tag
        · contradiction
        · contradiction
      obtain ⟨Q,run⟩ : ∃ Q, M P=some Q := by
        cases e : copied P with
        | none => exact (cp e).elim
        | some q =>
          refine ⟨((List.range q.length).reverse.filter
            (fun k => suitable (q.getD k ([],0)).1)).foldl
            (fun acc k => fullcomp acc (k+1)) q,?_⟩
          simp only [M,e,Option.map_some]
      obtain ⟨ψ,wo,q,g,v,R,hq,cap,dd,keep,lined⟩ :=
        AppFiniteMTransport.realize_M C.valid C.rows C.good C.last run C.lined
      let D : Chart K m Q := ⟨v,ψ,g,wo,R,q,hq,lined⟩
      have dt : D.top=C.top := cap
      have key : D.key<C.key := by unfold Chart.key; rw [dt]; exact Nat.add_lt_add_left dd _
      obtain ⟨out,co,lc⟩ := ih D hm (enough D key)
      change Lined K (ψ 0) out (ψ 1) D.top at lc
      exact ⟨out,by simp [eval,tag,hm.ne',run,co],
        by simpa only [keep 0 (by decide),keep 1 (by decide),dt] using lc⟩

/-- The first nonidentity table for this particular generator bounds both
the full literal numeric evaluation and its exponential output. -/
theorem single_level_total {K P m} (v : Valid P) (hm : 0<m)
    (sep : evalL K (uL (m+P.length)) ≠ 2^K) :
    ∃ u, eval (2^K) P m = some u ∧ Computes P m u ∧ 2^u ≤ rail K (m+P.length) := by
  obtain ⟨C,top⟩ := AppSingleLevelPathBudget.initial v hm sep
  obtain ⟨u,run,L⟩ := eval_chart (2^K) C hm C.key_lt_table
  have h := lined_pow L C.good.active
  exact ⟨u,run,eval_sound run,top ▸ (Nat.le_add_left ..).trans h⟩

/-- Finite numeric evidence excludes generator separation through the
exponential output threshold; it does not ensure later separation. -/
theorem identity_through_output {K P m u} (v : Valid P) (co : Computes P m u)
    (small : K≤2^u) : evalL K (uL (m+P.length)) = 2^K := by
  by_contra sep
  obtain ⟨C,_⟩ := AppSingleLevelPathBudget.initial v co.positive.1 sep
  obtain ⟨out,run,L⟩ := eval_chart (2^K) C co.positive.1 C.key_lt_table
  have eq := (eval_sound run).functional co
  have lt := (lined_pow L C.good.active).trans_lt C.good.active
  rw [eq] at lt
  omega

theorem absent_numeric_forces_identity {P m} (v : Valid P) (hm : 0<m)
    (none : ¬ ∃ u, Computes P m u) : ∀ K, evalL K (uL (m+P.length)) = 2^K := by
  intro K
  by_contra sep
  obtain ⟨u,_,co,_⟩ := single_level_total v hm sep
  exact none ⟨u,co⟩

end LogicUnity.CrossRepo.AppSingleLevelQiEvaluator
#print axioms LogicUnity.CrossRepo.AppSingleLevelQiEvaluator.succ_trace
#print axioms LogicUnity.CrossRepo.AppSingleLevelQiEvaluator.eval_chart
#print axioms LogicUnity.CrossRepo.AppSingleLevelQiEvaluator.single_level_total
#print axioms LogicUnity.CrossRepo.AppSingleLevelQiEvaluator.identity_through_output
#print axioms LogicUnity.CrossRepo.AppSingleLevelQiEvaluator.absent_numeric_forces_identity
