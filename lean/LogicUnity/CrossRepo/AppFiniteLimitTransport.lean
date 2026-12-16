import LogicUnity.CrossRepo.AppFiniteSourceSupply
import LogicUnity.CrossRepo.AppMixedSuffix

namespace LogicUnity.CrossRepo.AppFiniteLimitTransport

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open RawBLPWellFormed RawTransientClosure RawCallOrder
open AppFiniteCriticalAction AppFiniteSourceSupply
open AppMixedSuffix (Bounded valid_bounded copies_add)

def Rows (K : ℕ) (θ : ℕ → ℕ) (P : Pat) (words : List LTerm) : Prop :=
  List.Forall₂ (fun r w => Row K w (r.1.map θ) r.2) P words

structure Good (K : ℕ) (θ : ℕ → ℕ) (N : ℕ) : Prop where
  mono : ∀ {i j}, i < j → j ≤ N → θ i < θ j
  active : θ N < K

theorem Good.le {K θ N} (g : Good K θ N) {i j} (ij : i ≤ j) (jN : j ≤ N) :
    θ i ≤ θ j := by
  rcases ij.lt_or_eq with h|rfl
  · exact (g.mono h jN).le
  · exact le_rfl

theorem Good.restrict {K θ N M} (g : Good K θ N) (h : M ≤ N) : Good K θ M :=
  ⟨fun ij l => g.mono ij (l.trans h),(g.le h le_rfl).trans_lt g.active⟩

theorem Lined.start {K c m x y} (h : Lined K c m x y) : c < x := by
  induction m generalizing y with
  | zero => exact h.1
  | succ m ih => obtain ⟨z,hz,_,_⟩ := h; exact ih hz

theorem Lined.le {K c m x y} (h : Lined K c m x y) : x ≤ y := by
  induction m generalizing y with
  | zero => exact h.2.le
  | succ m ih =>
    obtain ⟨z,hz,w,wc,wx,wy⟩ := h
    have le : actN K w c ≤ actN K w z :=
      actN_mono K w ((Lined.start hz).le.trans (ih hz))
    exact (ih hz).trans (wx ▸ wy ▸ le)

theorem Rows.append {K θ H B s t} (R : Rows K θ H s) (T : Rows K θ B t) :
    Rows K θ (H++B) (s++t) := by
  induction R with
  | nil => exact T
  | cons h _ ih => exact .cons h ih

theorem Rows.agree {K θ ψ P s N} (R : Rows K θ P s) (bd : Bounded P N)
    (agree : ∀ i≤N, ψ i = θ i) : Rows K ψ P s := by
  induction R with
  | nil => exact .nil
  | @cons r u P s hr _ ih =>
    have e : r.1.map ψ = r.1.map θ :=
      List.map_congr_left (fun x hx => agree x (bd r (by simp) x hx))
    exact .cons (by rw [e]; exact hr) (ih (fun a ha => bd a (by simp [ha])))

def seam (K : ℕ) (θ : ℕ → ℕ) (w : LTerm) (a N j : ℕ) : ℕ :=
  if j ≤ N then θ j else actN K w (θ (j-(N-a)))

theorem seam_old {K θ w a N j} (hj : j ≤ N) :
    seam K θ w a N j = θ j := if_pos hj

theorem seam_after {K θ w a N j} (hj : N < j) :
    seam K θ w a N j = actN K w (θ (j-(N-a))) := if_neg (not_le.mpr hj)

theorem seam_good {K θ w a N} (g : Good K θ N) (an : a ≤ N)
    (join : actN K w (θ a) = θ N) (h : actN K w (θ N) < K) :
    Good K (seam K θ w a N) (N+(N-a)) := by
  constructor
  · intro i j ij jN
    by_cases hj : j ≤ N
    · rw [seam_old (ij.le.trans hj),seam_old hj]
      exact g.mono ij hj
    · rw [seam_after (not_le.1 hj)]
      have cap : j-(N-a) ≤ N := by omega
      have act : actN K w (θ (j-(N-a))) < K :=
        (actN_mono K w (g.le cap le_rfl)).trans_lt h
      by_cases hi : i ≤ N
      · rw [seam_old hi]
        have lt := actN_strict_active (g.mono (show a < j-(N-a) by omega) cap)
          (lt_of_le_of_lt (actN_mono K w (g.le (show a ≤ j-(N-a) by omega) cap)) act)
        rw [join] at lt
        exact (g.le hi le_rfl).trans_lt lt
      · rw [seam_after (not_le.1 hi)]
        have lt := g.mono (show i-(N-a) < j-(N-a) by omega) cap
        exact actN_strict_active lt ((actN_mono K w lt.le).trans_lt act)
  · by_cases eq : N-a = 0
    · simpa [eq,seam] using g.active
    · rw [seam_after (show N < N+(N-a) by omega),Nat.add_sub_cancel]
      exact h

theorem seam_shift {K θ w a N} (g : Good K θ N) (an : a ≤ N)
    (hc : sigN K w = θ a) (join : actN K w (θ a) = θ N) {j : ℕ} (jN : j ≤ N) :
    seam K θ w a N (sh a (N-a) j) = actN K w (θ j) := by
  by_cases hj : j<a
  · rw [sh,if_pos hj,seam_old (by omega)]
    exact (actN_fix (a:=w) (hc ▸ g.mono hj an)).symm
  · rw [sh,if_neg hj]
    by_cases he : j=a
    · subst j
      rw [show a+(N-a)=N by omega,seam_old le_rfl,join]
    · rw [seam_after (by omega),Nat.add_sub_cancel]

theorem Rows.shift {K θ ψ P words h a d N} (R : Rows K θ P words)
    (bd : Bounded P N) (eq : ∀ j ≤ N, ψ (sh a d j) = actN K h (θ j)) :
    Rows K ψ (P.map (mapRow (sh a d))) (words.map (LTerm.dot h)) := by
  induction R with
  | nil => exact .nil
  | @cons r u P words hr _ ih =>
    refine .cons ?_ (ih (fun a ha => bd a (by simp [ha])))
    have e : (r.1.map (sh a d)).map ψ = (r.1.map θ).map (actN K h) := by
      simp only [List.map_map]
      exact List.map_congr_left (fun j hj => eq j (bd r (by simp) j hj))
    change Row K (.dot h u) ((r.1.map (sh a d)).map ψ) r.2
    rw [e]
    exact hr.transport h

theorem Rows.split {K θ H B w} (R : Rows K θ (H++B) w) :
    Rows K θ H (w.take H.length) ∧ Rows K θ B (w.drop H.length) := by
  induction H generalizing w with
  | nil => exact ⟨.nil,R⟩
  | cons r H ih =>
    cases R with
    | cons hr hs =>
      obtain ⟨L,T⟩ := ih hs
      exact ⟨.cons hr L,T⟩

theorem Rows.last {K θ P words w} (R : Rows K θ P words) (h : words.getLast? = some w) :
    ∃ r, P.getLast? = some r ∧ Row K w (r.1.map θ) r.2 := by
  induction R with
  | nil => simp at h
  | @cons r u P words hr hs ih =>
    cases words with
    | nil =>
      cases hs
      have e : u=w := by simpa using h
      subst w
      exact ⟨r,rfl,hr⟩
    | cons v words =>
      obtain ⟨q,hq,hw⟩ := ih (by simpa using h)
      obtain ⟨pre,hpre⟩ := List.getLast?_eq_some_iff.mp hq
      exact ⟨q,List.getLast?_eq_some_iff.mpr ⟨r::pre,by simp [hpre]⟩,hw⟩

theorem glue {K H B s t θ w}
    (R : Rows K θ H s) (T : Rows K θ B t) (v : Valid (H++B))
    (g : Good K θ ((H++B).length+1))
    (hc : sigN K w = θ (H.length+1))
    (join : actN K w (θ (H.length+1)) = θ ((H++B).length+1))
    (h : actN K w (θ ((H++B).length+1)) < K) :
    ∃ ψ, Good K ψ ((H++B++B.map (mapRow (sh (H.length+1) B.length))).length+1) ∧
      (∀ j ≤ (H++B).length+1, ψ j = θ j) ∧
      (∀ j ≤ (H++B).length+1, ψ (sh (H.length+1) B.length j) = actN K w (θ j)) ∧
      Rows K ψ H s ∧
      Rows K ψ (B++B.map (mapRow (sh (H.length+1) B.length))) (t++t.map (LTerm.dot w)) := by
  let a := H.length+1
  let N := (H++B).length+1
  let ψ := seam K θ w a N
  have an : a≤N := by simp [a,N]
  have ed : N-a = B.length := by simp [N,a]
  have old : ∀ j≤N, ψ j=θ j := fun _ hj => seam_old hj
  have move : ∀ j≤N, ψ (sh a B.length j)=actN K w (θ j) := by
    intro j hj
    rw [←ed]
    exact seam_shift g an hc join hj
  have bdH : Bounded H N := fun r hr => valid_bounded v r (List.mem_append_left _ hr)
  have bdB : Bounded B N := fun r hr => valid_bounded v r (List.mem_append_right _ hr)
  have bound := seam_good g an join h
  rw [ed] at bound
  refine ⟨ψ,?_,old,move,R.agree bdH old,(T.agree bdB old).append (T.shift bdB move)⟩
  simpa [ψ,N,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound

theorem realize_copies {K H B s t θ c x y J last m}
    (R : Rows K θ H s) (T : Rows K θ B t)
    (v : Valid (H++B)) (g : Good K θ ((H++B).length+1)) (ht : t.getLast? = some last)
    (jc : actN K J c = θ (H.length+1))
    (jx : actN K J x = θ ((H++B).length+1)) (lined : Lined K c m x y)
    (active : actN K J y < K) :
    ∃ ψ w q,
      Good K ψ ((H++copies (H.length+1) B (2^m)).length+1) ∧
      (∀ j ≤ (H++B).length+1, ψ j = θ j) ∧
      Rows K ψ H s ∧ Rows K ψ (copies (H.length+1) B (2^m)) w ∧
      Valid (H++copies (H.length+1) B (2^m)) ∧
      ψ ((H++copies (H.length+1) B (2^m)).length+1) = actN K J y ∧
      w.getLast? = some q ∧
      (0 < m → ∃ l prev, q = .dot (.dot J l) prev ∧ sigN K (.dot J l) = θ (H.length+1)) := by
  induction m generalizing y with
  | zero =>
    obtain ⟨_,eq⟩ := lined
    subst y
    refine ⟨θ,t,last,?_,fun _ _ => rfl,R,?_,?_,?_,ht,by omega⟩
    · simpa [copies_one] using g
    · simpa [copies_one] using T
    · simpa [copies_one] using v
    · simpa [copies_one] using jx.symm
  | succ m ih =>
    obtain ⟨z,hz,l,lc,lx,ly⟩ := lined
    have zy : z ≤ y := by
      have le := actN_mono K l ((Lined.start hz).le.trans (Lined.le hz))
      rwa [lx,ly] at le
    obtain ⟨ψ,w,q,mp,old,R',T',vp,cap,lastW,_⟩ := ih hz
      ((actN_mono K J zy).trans_lt active)
    let a := H.length+1
    let B' := copies a B (2^m)
    let N := (H++B').length+1
    let h := LTerm.dot J l
    have aN : a ≤ N := by simp [a,N]
    have olda : ψ a = θ a := old a (by simp [a])
    have hc : sigN K h = ψ a := by dsimp [h]; rw [sigN_app,lc,jc,olda]
    have join : actN K h (ψ a) = ψ N := by
      change ψ N = actN K J z at cap
      rw [olda,← jc,cap]
      change actN K (.dot J l) (actN K J c) = _
      rw [actN_app,lx]
    have he : actN K h (ψ N) = actN K J y := by
      rw [show ψ N = actN K J z from cap]
      change actN K (.dot J l) (actN K J z) = _
      rw [actN_app,ly]
    obtain ⟨χ,mc,keep,move,R'',T''⟩ := glue R' T' vp mp hc join (he ▸ active)
    have eq : copies a B (2^(m+1)) = B' ++ B'.map (mapRow (sh a B'.length)) := by
      rw [pow_succ, Nat.mul_two, copies_add]
      simp [B',copies_len]
    have val := valid_concat vp vp
    have hn : sh a B'.length N = (H++copies a B (2^(m+1))).length+1 := by
      rw [eq,sh,if_neg (not_lt_of_ge aN)]
      simp only [N,List.length_append,List.length_map]
      omega
    have fin : χ ((H++copies a B (2^(m+1))).length+1) = actN K J y := by
      rw [← hn,move N le_rfl,he]
    have bw : w.map (LTerm.dot h) ≠ [] := by
      intro e
      have p := congrArg List.getLast? e
      simp [List.getLast?_map,lastW] at p
    have lw : (w++w.map (LTerm.dot h)).getLast? = some (LTerm.dot h q) := by
      rw [List.getLast?_append_of_ne_nil _ bw,List.getLast?_map,lastW]
      rfl
    have NN : (H++B).length+1 ≤ N := by
      dsimp [N,B']
      simp only [copies_len,List.length_append]
      have p : B.length*1 ≤ B.length*2^m := Nat.mul_le_mul_left _ Nat.one_le_two_pow
      simpa using Nat.add_le_add_right (Nat.add_le_add_left p H.length) 1
    refine ⟨χ,w++w.map (LTerm.dot h),.dot h q,?_,
      fun j hj => (keep j (hj.trans NN)).trans (old j hj),
      R'',?_,?_,fin,lw,fun _ => ⟨l,q,rfl,hc.trans olda⟩⟩
    · rw [eq,←List.append_assoc]
      exact mc
    · rw [eq]; exact T''
    · rw [eq,←List.append_assoc]; exact val

theorem last_active {K θ P words w} (R : Rows K θ P words) (v : Valid P)
    (g : Good K θ (P.length+1)) (h : words.getLast? = some w) :
    sigN K w < θ (P.length+1) := by
  obtain ⟨r,hr,row⟩ := R.last h
  obtain ⟨pre,hp⟩ := List.getLast?_eq_some_iff.mp hr
  subst P
  have hi : pre.length < (pre++[r]).length := by simp
  have vr := v.rows pre.length hi
  have e : (pre++[r])[pre.length] = r := by simp
  rw [e] at vr
  obtain ⟨⟨_,crit⟩,_⟩ := row
  have lastidx : r.1.length-1 < r.1.length := by have := vr.nontrivial; omega
  have firstidx : 0 < r.1.length := by have := vr.nontrivial; omega
  have ord := (List.pairwise_iff_getElem.mp vr.increasing) 0 (r.1.length-1) firstidx lastidx
    (by have := vr.nontrivial; omega)
  have hn := vr.next
  unfold fromEnd at hn
  rw [List.getD_eq_getElem _ _ lastidx] at hn
  have eqcrit : sigN K w = θ (r.1[0]'firstidx) := by simpa only [List.getElem_map] using crit
  rw [eqcrit]
  apply g.mono _ le_rfl
  simp only [List.length_append,List.length_singleton]
  rwa [hn] at ord

def depth (t : ℕ) (w : LTerm) : ℕ := 2^t - evalL t w

theorem depth_drop {K t : ℕ} {w : LTerm} (h : sigN K w < t) (tK : t ≤ K) (l : LTerm) :
    depth t (.dot w l) < depth t w := by
  apply active_application_depth
  intro e
  exact h.not_ge ((sigN_zero w tK).1 e)

theorem realize_limit_step {K P θ words J m}
    (v : Valid P) (lim : Raw.case P = .limit)
    (R : Rows K θ P words) (g : Good K θ (P.length+1)) (lastP : words.getLast? = some J)
    (lining : Lined K (θ 0) (m+1) (θ 1) (θ 2)) :
    ∃ Q ψ wo q l prev,
      rawStep P m = some Q ∧ Good K ψ (Q.length+1) ∧ Valid Q ∧ Rows K ψ Q wo ∧
      wo.getLast? = some q ∧
      (∀ j ≤ P.length, ψ j = θ j) ∧ ψ (Q.length+1) = θ (P.length+1) ∧
      Lined K (ψ 0) (m+1) (ψ 1) (ψ 2) ∧
      q = .dot (.dot J l) prev ∧
      depth (θ (P.length+1)) q < depth (θ (P.length+1)) (.dot J l) ∧
      depth (θ (P.length+1)) (.dot J l) < depth (θ (P.length+1)) J := by
  obtain ⟨Y,a,e,a3,aY⟩ := limit_node v lim
  subst P
  have sz : 2 < (Y++[nodeRow a (Y.length+1)]).length := by simp; omega
  have vY : Valid Y := by simpa only [List.dropLast_concat] using v.dropLast sz
  let H := Y.take (a-1)
  let B := Y.drop (a-1)
  have split : H++B=Y := List.take_append_drop ..
  have hp : H.length+1=a := by simp [H,List.length_take]; omega
  have hY : 2 ≤ (H++B).length+1 := by rw [split]; omega
  obtain ⟨r,hr,row⟩ := R.last lastP
  have er : r = nodeRow a (Y.length+1) := by simpa using hr.symm
  subst r
  have row' : Row K J ([0,1,2,a,Y.length+1,Y.length+2].map θ) 3 := by
    simpa [nodeRow,show a≠0 by omega,Nat.add_assoc] using row
  obtain ⟨⟨_,jcrit⟩,acts⟩ := row'
  have hc : sigN K J = θ 0 := jcrit
  have ju : actN K J (θ 0) = θ a := acts 0 (by simp)
  have jv : actN K J (θ 1) = θ (Y.length+1) := acts 1 (by simp)
  have jw : actN K J (θ 2) = θ (Y.length+2) := acts 2 (by simp)
  obtain ⟨RY,_⟩ := R.split
  let wy := words.take Y.length
  have RY' : Rows K θ (H++B) wy := split.symm ▸ RY
  obtain ⟨LH,LB⟩ := RY'.split
  let s := wy.take H.length
  let t := wy.drop H.length
  have eT : t ≠ [] := by
    intro zz
    have p := LB.length_eq
    change B.length = t.length at p
    rw [zz,List.length_nil] at p
    simp [B] at p
    omega
  obtain ⟨last,elast⟩ : ∃ last, t.getLast? = some last := by
    cases h : t.getLast? with
    | none => exact (eT (List.getLast?_eq_none_iff.mp h)).elim
    | some last => exact ⟨last,rfl⟩
  have jc : actN K J (θ 0) = θ (H.length+1) := by simpa only [hp] using ju
  have jx : actN K J (θ 1) = θ ((H++B).length+1) := by simpa only [split] using jv
  have small : (H++B).length+1 ≤ (Y++[nodeRow a (Y.length+1)]).length+1 := by
    rw [split]; simp
  have hAct : actN K J (θ 2) < K := by
    rw [jw]
    simpa [Nat.add_assoc] using g.active
  obtain ⟨ψ,w,q,mp,keep,RH,RT,vq,cape,lw,steps⟩ :=
    realize_copies LH LB (split.symm ▸ vY) (g.restrict small) elast jc jx lining hAct
  obtain ⟨l,prev,appq,crit_h⟩ := steps (Nat.succ_pos _)
  let Q := H++copies (H.length+1) B (2^(m+1))
  have call : rawStep (Y++[nodeRow a (Y.length+1)]) m = some Q := by
    have e := node_step v a3 aY m
    simpa only [Q,hp,H,B] using e
  have rQ := RH.append RT
  have lastQ : (s++w).getLast? = some q := by
    rw [List.getLast?_append_of_ne_nil _ (by intro e; simp [e] at lw),lw]
  have eqcap : ψ (Q.length+1) = θ (Y.length+2) := cape.trans jw
  have low : ∀ j≤2, ψ j = θ j := fun j h => keep j (h.trans hY)
  let top := θ ((Y++[nodeRow a (Y.length+1)]).length+1)
  have cJ : sigN K J < top := last_active R v g lastP
  have cb : sigN K (.dot J l) < top := by
    rw [crit_h,hp]
    exact g.mono (by simp; omega) le_rfl
  have d₁ : depth top q < depth top (.dot J l) := appq.symm ▸ depth_drop cb g.active.le prev
  have d₂ : depth top (.dot J l) < depth top J := depth_drop cJ g.active.le l
  refine ⟨Q,ψ,s++w,q,l,prev,call,mp,vq,rQ,lastQ,?_,?_,?_,appq,d₁,d₂⟩
  · simpa only [split,List.length_append,List.length_singleton] using keep
  · simpa [Nat.add_assoc] using eqcap
  · rwa [low 0 (by decide),low 1 (by decide),low 2 (by decide)]

end LogicUnity.CrossRepo.AppFiniteLimitTransport

#print axioms LogicUnity.CrossRepo.AppFiniteLimitTransport.seam_good
#print axioms LogicUnity.CrossRepo.AppFiniteLimitTransport.glue
#print axioms LogicUnity.CrossRepo.AppFiniteLimitTransport.realize_copies
#print axioms LogicUnity.CrossRepo.AppFiniteLimitTransport.realize_limit_step

