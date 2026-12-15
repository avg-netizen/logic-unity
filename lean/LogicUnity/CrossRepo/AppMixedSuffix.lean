import LogicUnity.CrossRepo.AppRibbonCopy
import LogicUnity.CrossRepo.RawTransientClosure

/-! Exact semantic seam for mixed-width literal suffixes. The embedding
chart glues on the actual raw name shift, and every old witness is
retained while each copied witness is transported by application. -/
namespace LogicUnity.CrossRepo.AppMixedSuffix

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppRibbonCopy
open RawBLPWellFormed RawTransientClosure RawCallOrder

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}

def Rows (E : EmbeddingAlgebra α) (θ : ℕ → α) (P : Pat) (words : List E.A) : Prop :=
  List.Forall₂ (fun r w => RowActs E w (r.1.map θ) r.2) P words

def Bounded (P : Pat) (N : ℕ) : Prop := ∀ r ∈ P, ∀ x ∈ r.1, x ≤ N

theorem valid_bounded {P : Pat} (v : Valid P) : Bounded P (P.length+1) := by
  intro r hr x hx
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hr
  exact ((v.rows i hi).entry_le hx).trans (by omega)

theorem Rows.append {θ : ℕ → α} {P Q : Pat} {s t : List E.A}
    (R : Rows E θ P s) (T : Rows E θ Q t) : Rows E θ (P++Q) (s++t) := by
  induction R with
  | nil => exact T
  | cons h _ ih => exact .cons h ih

theorem Rows.agree {θ ψ : ℕ → α} {P : Pat} {s : List E.A} {N : ℕ}
    (R : Rows E θ P s) (bd : Bounded P N) (agree : ∀ i≤N, ψ i = θ i) :
    Rows E ψ P s := by
  induction R with
  | nil => exact .nil
  | @cons r u P s hr _ ih =>
    have e : r.1.map ψ = r.1.map θ :=
      List.map_congr_left (fun x hx => agree x (bd r (by simp) x hx))
    exact .cons (by rw [e]; exact hr) (ih (fun a ha => bd a (by simp [ha])))

def seam (E : EmbeddingAlgebra α) (θ : ℕ → α) (h : E.A) (a N j : ℕ) : α :=
  if j ≤ N then θ j else E.act h (θ (j-(N-a)))

theorem seam_old {θ : ℕ → α} {h : E.A} {a N j : ℕ} (hj : j ≤ N) :
    seam E θ h a N j = θ j := if_pos hj

theorem seam_after {θ : ℕ → α} {h : E.A} {a N j : ℕ} (hj : N < j) :
    seam E θ h a N j = E.act h (θ (j-(N-a))) := if_neg (not_le.mpr hj)

theorem seam_mono {θ : ℕ → α} {h : E.A} {a N : ℕ}
    (mono : StrictMono θ) (an : a≤N) (join : E.act h (θ a) = θ N) :
    StrictMono (seam E θ h a N) := by
  intro i j hij
  change i < j at hij
  by_cases hj : j≤N
  · rw [seam_old (by omega),seam_old hj]
    exact mono hij
  · rw [seam_after (j := j) (by omega)]
    by_cases hi : i≤N
    · rw [seam_old (j := i) hi]
      have hj' : a < j-(N-a) := by omega
      have h := E.act_strictMono h (mono hj')
      rw [join] at h
      exact (mono.monotone hi).trans_lt h
    · rw [seam_after (j := i) (by omega)]
      exact E.act_strictMono h (mono (show i-(N-a) < j-(N-a) by omega))

/-- On every raw name, shifting the occurrence and then reading its
new chart is exactly applying h to the original name. At the seam
it agrees with the old top; all lower old names stay fixed. -/
theorem seam_shift {θ : ℕ → α} {h : E.A} {a N : ℕ}
    (mono : StrictMono θ) (an : a≤N) (hc : E.crit h = θ a)
    (join : E.act h (θ a) = θ N) (j : ℕ) :
    seam E θ h a N (sh a (N-a) j) = E.act h (θ j) := by
  by_cases hj : j<a
  · rw [sh,if_pos hj,seam_old (by omega)]
    exact (E.crit_fix h _ (hc ▸ mono hj)).symm
  · rw [sh,if_neg hj]
    by_cases he : j=a
    · subst j
      rw [show a+(N-a)=N by omega,seam_old le_rfl,join]
    · rw [seam_after (by omega),Nat.add_sub_cancel]

theorem Rows.shift {θ ψ : ℕ → α} {P : Pat} {words : List E.A}
    {h : E.A} {a d : ℕ} (R : Rows E θ P words)
    (eq : ∀ j, ψ (sh a d j) = E.act h (θ j)) :
    Rows E ψ (P.map (mapRow (sh a d))) (words.map (E.app h)) := by
  induction R with
  | nil => exact .nil
  | @cons r u P words hr _ ih =>
    refine .cons ?_ ih
    have e : (r.1.map (sh a d)).map ψ = (r.1.map θ).map (E.act h) := by
      simp only [List.map_map]
      exact List.map_congr_left (fun j _ => eq j)
    change RowActs E (E.app h u) ((r.1.map (sh a d)).map ψ) r.2
    rw [e]
    exact rowActs_app E hr h

/-- Supported mixed-width suffix transport. Even an excess or non-root
row is copied as written; only the old chart and the seam matter. -/
theorem glue_suffix {H B : Pat} {s t : List E.A} {θ : ℕ → α} {h : E.A}
    (R : Rows E θ H s) (T : Rows E θ B t) (v : Valid (H++B)) (mono : StrictMono θ)
    (hc : E.crit h = θ (H.length+1))
    (join : E.act h (θ (H.length+1)) = θ ((H++B).length+1)) :
    ∃ ψ : ℕ → α, StrictMono ψ ∧
      (∀ j ≤ (H++B).length+1, ψ j = θ j) ∧
      (∀ j, ψ (sh (H.length+1) B.length j) = E.act h (θ j)) ∧
      Rows E ψ H s ∧
      Rows E ψ (B++B.map (mapRow (sh (H.length+1) B.length))) (t++t.map (E.app h)) ∧
      Rows E ψ (H++B++B.map (mapRow (sh (H.length+1) B.length)))
        (s++t++t.map (E.app h)) := by
  let a := H.length+1
  let N := (H++B).length+1
  let ψ := seam E θ h a N
  have an : a ≤ N := by simp [a,N]
  have ed : N-a = B.length := by simp [N,a]
  have old : ∀ j≤N, ψ j = θ j := fun _ hj => seam_old hj
  have move : ∀ j, ψ (sh a B.length j) = E.act h (θ j) := by
    intro j
    rw [← ed]
    exact seam_shift mono an hc join j
  have R' := R.agree (fun r hr => valid_bounded v r (List.mem_append_left _ hr)) old
  have T' := T.agree (fun r hr => valid_bounded v r (List.mem_append_right _ hr)) old
  exact ⟨ψ,seam_mono mono an join,old,move,R',T'.append (T.shift move),
    (R'.append T').append (T.shift move)⟩

theorem Rows.split {θ : ℕ → α} {H B : Pat} {w : List E.A}
    (R : Rows E θ (H++B) w) :
    Rows E θ H (w.take H.length) ∧ Rows E θ B (w.drop H.length) := by
  induction H generalizing w with
  | nil => exact ⟨.nil,R⟩
  | cons r H ih =>
    cases R with
    | cons hr hs =>
      obtain ⟨L,T⟩ := ih hs
      exact ⟨.cons hr L,T⟩

theorem Rows.last {θ : ℕ → α} {P : Pat} {words : List E.A} {w : E.A}
    (R : Rows E θ P words) (h : words.getLast? = some w) :
    ∃ r, P.getLast? = some r ∧ RowActs E w (r.1.map θ) r.2 := by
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

theorem rows_last_crit_lt {θ : ℕ → α} {P : Pat} {words : List E.A} {w : E.A}
    (R : Rows E θ P words) (valid : Valid P) (mono : StrictMono θ)
    (h : words.getLast? = some w) : E.crit w < θ (P.length+1) := by
  obtain ⟨r,hr,row⟩ := R.last h
  obtain ⟨pre,hp⟩ := List.getLast?_eq_some_iff.mp hr
  subst P
  have hi : pre.length < (pre++[r]).length := by simp
  have v := valid.rows pre.length hi
  have e : (pre++[r])[pre.length] = r := by simp
  rw [e] at v
  obtain ⟨⟨h0,crit⟩,_⟩ := row
  have lastidx : r.1.length-1 < r.1.length := by have := v.nontrivial; omega
  have firstidx : 0 < r.1.length := by have := v.nontrivial; omega
  have ord := (List.pairwise_iff_getElem.mp v.increasing) 0 (r.1.length-1) firstidx lastidx
    (by have := v.nontrivial; omega)
  have hn := v.next
  unfold fromEnd at hn
  rw [List.getD_eq_getElem _ _ lastidx] at hn
  have eqcrit : E.crit w = θ (r.1[0]'firstidx) := by simpa only [List.getElem_map] using crit
  rw [eqcrit]
  apply mono
  simp only [List.length_append,List.length_singleton]
  rwa [hn] at ord

theorem shift_comp (a x d e : ℕ) :
    sh a d (sh a e x) = sh a (e+d) x := by
  by_cases h : x<a
  · simp [sh,h]
  · have h' : ¬ x+e<a := by omega
    simp [sh,h,h',Nat.add_assoc]

/-- The actual raw copy list doubles by shifting the whole previous
list, not by padding it or selecting a new representative. -/
theorem copies_add (a : ℕ) (B : Pat) (k l : ℕ) :
    copies a B (k+l) = copies a B k ++ (copies a B l).map (mapRow (sh a (B.length*k))) := by
  induction l with
  | zero => simp [copies]
  | succ l ih =>
    rw [show k+(l+1)=(k+l)+1 by omega,copies,ih,copies]
    rw [List.map_append,List.append_assoc,List.map_map,Nat.mul_add]
    congr 2
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro x _
    rw [Function.comp_apply,shift_comp,Nat.add_comm]

/-- Lift every finite source lining to the literal (possibly mixed-width)
suffix it doubles. The first chart is not replaced at any old name. -/
theorem realize_copies {H B : Pat} {s t : List E.A} {θ : ℕ → α}
    {c x y : α} {J last : E.A} {m : ℕ}
    (R : Rows E θ H s) (T : Rows E θ B t)
    (v : Valid (H++B)) (mono : StrictMono θ) (ht : t.getLast? = some last)
    (jc : E.act J c = θ (H.length+1))
    (jx : E.act J x = θ ((H++B).length+1)) (lined : LinedC E c m x y) :
    ∃ ψ w q,
      StrictMono ψ ∧ (∀ j ≤ (H++B).length+1, ψ j = θ j) ∧
      Rows E ψ H s ∧ Rows E ψ (copies (H.length+1) B (2^m)) w ∧
      Valid (H++copies (H.length+1) B (2^m)) ∧
      ψ ((H++copies (H.length+1) B (2^m)).length+1) = E.act J y ∧
      w.getLast? = some q ∧
      (0 < m → ∃ l prev, q = E.app (E.app J l) prev ∧ E.crit (E.app J l) = θ (H.length+1)) := by
  induction m generalizing y with
  | zero =>
    obtain ⟨_,rfl⟩ := lined
    refine ⟨θ,t,last,mono,fun _ _ => rfl,R,?_,?_,?_,ht,by omega⟩
    · simpa [copies_one] using T
    · simpa [copies_one] using v
    · simpa [copies_one] using jx.symm
  | succ m ih =>
    obtain ⟨z,hz,l,lc,lx,ly⟩ := lined
    obtain ⟨ψ,w,q,mp,old,R',T',vp,cap,lastW,_⟩ := ih hz
    let a := H.length+1
    let B' := copies a B (2^m)
    let N := (H++B').length+1
    let h := E.app J l
    have aN : a≤N := by simp [a,N]
    have olda : ψ a = θ a := old a (by simp [a])
    have hc : E.crit h = ψ a := by dsimp [h]; rw [E.crit_app,lc,jc,olda]
    have join : E.act h (ψ a) = ψ N := by
      change ψ N = E.act J z at cap
      rw [olda,← jc,cap]
      change E.act (E.app J l) (E.act J c) = _
      rw [E.act_app,lx]
    obtain ⟨χ,mc,keep,move,R'',T'',_⟩ := glue_suffix R' T' vp mp hc join
    have eq : copies a B (2^(m+1)) = B' ++ B'.map (mapRow (sh a B'.length)) := by
      rw [pow_succ, Nat.mul_two, copies_add]
      simp [B',copies_len]
    have val := valid_concat vp vp
    have hn : sh a B'.length N = (H++copies a B (2^(m+1))).length+1 := by
      rw [eq,sh,if_neg (by omega)]
      simp only [N,List.length_append,List.length_map]
      omega
    have fin : χ ((H++copies a B (2^(m+1))).length+1) = E.act J y := by
      rw [← hn,move]
      change ψ N = E.act J z at cap
      rw [cap]
      change E.act (E.app J l) (E.act J z) = _
      rw [E.act_app,ly]
    have bw : w.map (E.app h) ≠ [] := by
      intro e
      have p := congrArg List.getLast? e
      simp [List.getLast?_map,lastW] at p
    have lw : (w++w.map (E.app h)).getLast? = some (E.app h q) := by
      rw [List.getLast?_append_of_ne_nil _ bw,List.getLast?_map,lastW]
      rfl
    have NN : (H++B).length+1 ≤ N := by
      dsimp [N,B']
      simp only [copies_len,List.length_append]
      have p : B.length*1 ≤ B.length*2^m := Nat.mul_le_mul_left _ Nat.one_le_two_pow
      simpa using Nat.add_le_add_right (Nat.add_le_add_left p H.length) 1
    refine ⟨χ,w++w.map (E.app h),E.app h q,mc,
      fun j hj => (keep j (hj.trans NN)).trans (old j hj),
      R'',?_,?_,fin,lw,fun _ => ⟨l,q,rfl,hc.trans olda⟩⟩
    · rw [eq]; exact T''
    · rw [eq,← List.append_assoc]; exact val

/-- Any valid literal limit, of any supported width. For the
chosen positive input, an actual raw E-call has a semantic realization
which keeps its cap and descends through two application words. The
same finite base lining survives on the child. -/
theorem realize_limit_step {P : Pat} {θ : ℕ → α} {words : List E.A} {J : E.A} {m : ℕ}
    (v : Valid P) (lim : LogicUnity.TrackA.Raw.case P = .limit)
    (R : Rows E θ P words) (mono : StrictMono θ) (lastP : words.getLast? = some J)
    (lining : LinedC E (θ 0) (m+1) (θ 1) (θ 2)) :
    ∃ (Q : Pat) (ψ : ℕ → α) (wo : List E.A) (parent bridge child : Capped E),
      rawStep P m = some Q ∧ StrictMono ψ ∧ Valid Q ∧ Rows E ψ Q wo ∧
      wo.getLast? = some child.word ∧
      parent.word = J ∧ parent.top = θ (P.length+1) ∧
      bridge.top = parent.top ∧ child.top = parent.top ∧ child.top = ψ (Q.length+1) ∧
      Capped.Below child bridge ∧ Capped.Below bridge parent ∧
      (∀ j≤2, ψ j = θ j) ∧ LinedC E (ψ 0) (m+1) (ψ 1) (ψ 2) := by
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
  have row' : RowActs E J ([0,1,2,a,Y.length+1,Y.length+2].map θ) 3 := by
    simpa [nodeRow,show a≠0 by omega,Nat.add_assoc] using row
  obtain ⟨⟨_,jcrit⟩,acts⟩ := row'
  have hc : E.crit J = θ 0 := jcrit
  have ju : E.act J (θ 0) = θ a := acts 0 (by simp)
  have jv : E.act J (θ 1) = θ (Y.length+1) := acts 1 (by simp)
  have jw : E.act J (θ 2) = θ (Y.length+2) := acts 2 (by simp)
  obtain ⟨RY,_⟩ := R.split
  let wy := words.take Y.length
  have RY' : Rows E θ (H++B) wy := split.symm ▸ RY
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
  have jc : E.act J (θ 0) = θ (H.length+1) := by simpa only [hp] using ju
  have jx : E.act J (θ 1) = θ ((H++B).length+1) := by simpa only [split] using jv
  obtain ⟨ψ,w,q,mp,keep,RH,RT,vq,cape,lw,steps⟩ :=
    realize_copies LH LB (split.symm ▸ vY) mono elast jc jx lining
  obtain ⟨l,prev,appq,crit_h⟩ := steps (Nat.succ_pos _)
  let Q := H++copies (H.length+1) B (2^(m+1))
  have call : rawStep (Y++[nodeRow a (Y.length+1)]) m = some Q := by
    have e := node_step v a3 aY m
    simpa only [Q,hp,H,B] using e
  have rQ := RH.append RT
  have lastQ : (s++w).getLast? = some q := by
    rw [List.getLast?_append_of_ne_nil _ (by intro e; simp [e] at lw),lw]
  have eqcap : ψ (Q.length+1) = θ (Y.length+2) := cape.trans jw
  have ca : E.crit J < θ (Y.length+2) := by rw [hc]; exact mono (by omega)
  have cb : E.crit (E.app J l) < θ (Y.length+2) := by rw [crit_h,hp]; exact mono (by omega)
  have cq : E.crit q < θ (Y.length+2) := by
    rw [← eqcap]
    exact rows_last_crit_lt rQ vq mp lastQ
  have low : ∀ j≤2, ψ j = θ j := fun j h => keep j (h.trans hY)
  refine ⟨Q,ψ,s++w,⟨_,J,ca⟩,⟨_,E.app J l,cb⟩,⟨_,q,cq⟩,call,mp,vq,rQ,lastQ,
    rfl,?_,rfl,rfl,eqcap.symm,Or.inr ⟨rfl,prev,appq⟩,Or.inr ⟨rfl,l,rfl⟩,low,?_⟩
  · simp [Nat.add_assoc]
  · rwa [low 0 (by decide),low 1 (by decide),low 2 (by decide)]

end LogicUnity.CrossRepo.AppMixedSuffix

#print axioms LogicUnity.CrossRepo.AppMixedSuffix.seam_shift
#print axioms LogicUnity.CrossRepo.AppMixedSuffix.Rows.shift
#print axioms LogicUnity.CrossRepo.AppMixedSuffix.glue_suffix

#print axioms LogicUnity.CrossRepo.AppMixedSuffix.copies_add
#print axioms LogicUnity.CrossRepo.AppMixedSuffix.realize_copies

#print axioms LogicUnity.CrossRepo.AppMixedSuffix.realize_limit_step
