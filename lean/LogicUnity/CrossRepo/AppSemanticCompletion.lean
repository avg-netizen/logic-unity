import LogicUnity.CrossRepo.AppPartialCopy
import LogicUnity.CrossRepo.ReflectionCompletion

/-! Completion only names genuine images of old points. Even temporary
rows and the final odd row retain the *same* original word. -/
namespace LogicUnity.CrossRepo.AppSemanticCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LaverFBridge AppMixedSuffix AppPartialCopy AppRibbonCopy
open RawBLPWellFormed RawOrderedCopy ReflectionCompletion

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}

theorem even_rowActs {w : E.A} (xs : List α) (nz : 0 < xs.length)
    (crit : E.crit w = xs[0]'nz) : RowActs E w (xs ++ xs.map (E.act w)) xs.length := by
  refine ⟨⟨by simp; omega,?_⟩,?_⟩
  · rw [List.getElem_append_left nz]
    exact crit
  · intro i hi
    have fit : i<xs.length := by simp at hi; omega
    rw [List.getElem_append_left fit,List.getElem_append_right (by omega),List.getElem_map]
    congr 2
    omega

theorem odd_rowActs {w : E.A} (xs : List α) (nz : 0 < xs.length)
    (crit : E.crit w = xs[0]'nz) :
    RowActs E w (xs ++ xs.map (E.act w) ++ [E.act w (E.act w (xs[0]'nz))]) xs.length := by
  refine ⟨⟨by simp,?_⟩,?_⟩
  · rw [List.getElem_append_left (by simp; omega),List.getElem_append_left nz]
    exact crit
  · intro i hi
    have le : i ≤ xs.length := by simp at hi; omega
    rcases le.lt_or_eq with lt | rfl
    · rw [List.getElem_append_left (by simp; omega),List.getElem_append_left lt,
        List.getElem_append_left (by simp; omega),List.getElem_append_right (by omega),
        List.getElem_map]
      congr 2
      omega
    · have e : xs.length + xs.length = (xs++xs.map (E.act w)).length := by simp
      rw [List.getElem_append_left (by simp; omega),List.getElem_append_right le_rfl,
        List.getElem_map,List.getElem_append_right (by omega)]
      simp

theorem image_head {w : E.A} {xs : List α} {l : ℕ}
    (h : RowActs E w xs l) (len : xs.length = 2*l+1) (pos : 0<l) :
    (xs.take l).map (E.act w) = (xs.drop l).dropLast := by
  apply List.ext_getElem
  · simp [len]; omega
  · intro i h1 h2
    have inx : i<l := by simp [len] at h1; omega
    rw [List.getElem_map,List.getElem_take,List.getElem_dropLast,List.getElem_drop]
    simpa only [Nat.add_comm l i] using h.2 i (by omega)

theorem image_last {w : E.A} {xs : List α} {l : ℕ}
    (h : RowActs E w xs l) (len : xs.length = 2*l+1) (pos : 0<l) :
    xs[2*l]'(by omega) = E.act w (E.act w (xs[0]'(by omega))) := by
  have e₀ := h.2 0 (by omega)
  have e₁ := h.2 l (by omega)
  simpa only [Nat.zero_add,two_mul,e₀] using e₁.symm

omit [WellFoundedLT α] in
theorem compPts_strict {θ : ℕ → α} {i : ℕ} {ys : List α}
    (mono : StrictMono θ) (ord : ys.Pairwise (· < ·))
    (bound : ∀ y ∈ ys, θ i < y ∧ y < θ (i+1)) :
    StrictMono (compPts θ i ys.length ys) := by
  intro a b ab
  change a<b at ab
  by_cases bi : b ≤ i
  · rw [compPts_low (by omega),compPts_low bi]
    exact mono ab
  by_cases bm : b ≤ i + ys.length
  · rw [compPts_mid rfl (by omega) bm]
    by_cases ai : a ≤ i
    · rw [compPts_low ai]
      exact (mono.monotone ai).trans_lt (bound _ (List.getElem_mem _)).1
    · rw [compPts_mid rfl (by omega) (by omega)]
      exact List.pairwise_iff_getElem.mp ord _ _ _ _ (by omega)
  · rw [compPts_high (y := b) (by omega)]
    have up : θ (i+1) ≤ θ (b-ys.length) := mono.monotone (by omega)
    by_cases ai : a ≤ i
    · rw [compPts_low ai]
      exact ((mono.monotone ai).trans_lt (mono (show i < i+1 by omega))).trans_le up
    by_cases am : a ≤ i+ys.length
    · rw [compPts_mid rfl (by omega) am]
      exact (bound _ (List.getElem_mem _)).2.trans_le up
    · rw [compPts_high (y := a) (by omega)]
      exact mono (by omega)

theorem rows_repeat {θ : ℕ → α} {P : Pat} {w : E.A}
    (H : ∀ r∈P, RowActs E w (r.1.map θ) r.2) :
    Rows E θ P (List.replicate P.length w) := by
  induction P with
  | nil => exact .nil
  | cons a P ih =>
    exact .cons (H a (by simp)) (ih (fun r hr => H r (by simp [hr])))

theorem rows_rename {θ ψ : ℕ → α} {P : Pat} {ws : List E.A} {i u : ℕ}
    (R : Rows E θ P ws) (eq : ∀ x, ψ (bump i u x) = θ x) :
    Rows E ψ (P.map (laterRow i u)) ws := by
  induction R with
  | nil => exact .nil
  | @cons r w P ws hr _ ih =>
    have e : (r.1.map (bump i u)).map ψ = r.1.map θ := by
      simp only [List.map_map]
      exact List.map_congr_left (fun x _ => eq x)
    refine .cons ?_ ih
    change RowActs E w ((r.1.map (bump i u)).map ψ) r.2
    rwa [e]

theorem comp_preserves_last {w : List E.A} {i u : ℕ}
    (h0 : 0 < i) (hi : i≤w.length) :
    (w.take (i-1) ++ List.replicate (u+1) (w[i-1]'(by omega)) ++ w.drop i).getLast? =
      w.getLast? := by
  by_cases ht : i<w.length
  · have nd : w.drop i ≠ [] := by
      intro e
      have d := congrArg List.length e
      simp at d
      omega
    rw [List.getLast?_append_of_ne_nil _ nd]
    conv_rhs => rw [← List.take_append_drop i w,List.getLast?_append_of_ne_nil _ nd]
  · have eq : i=w.length := by omega
    have ed : w.drop i=[] := by simp [eq]
    rw [ed,List.append_nil,List.getLast?_append_of_ne_nil _ (by simp)]
    simp [eq,List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega : w.length-1<w.length)]

/-- One completion, retaining the actual image list and repeating the
same label. This update also accepts labels before evaluation. -/
def compData {β : Type*} (act : β → α → α) (θ : ℕ → α) (words : List β)
    (i : ℕ) (T : Row) : (ℕ → α) × List β :=
  let U := T.insertionSort (·≤·)
  let u := U.length
  if u = 0 then (θ,words) else
    match words[i-1]? with
    | none => (θ,words)
    | some J =>
      (compPts θ i u ((U.map θ).map (act J)),
        words.take (i-1) ++ List.replicate (u+1) J ++ words.drop i)

theorem realize_comp_exact {P : Pat} {θ : ℕ → α} {words : List E.A}
    (v : Valid P) (R : Rows E θ P words) (mono : StrictMono θ)
    {i : ℕ} (pos : 0 < i) (inP : i≤P.length)
    {r : Row×ℕ} (er : P[i-1]'(by omega)=r) (suit : suitable r.1=true)
    (T : Row) (ord : Increasing (T.insertionSort (·≤·)))
    (bin : ∀ x∈T.insertionSort (·≤·), gapLo r<x ∧ x<gapHi r) :
    let data := compData E.act θ words i T
    let ψ := data.1
    let ws := data.2
    StrictMono ψ ∧ Valid (comp P i T) ∧ Rows E ψ (comp P i T) ws ∧
      ws.getLast? = words.getLast? ∧ ψ ((comp P i T).length+1) = θ (P.length+1) ∧
      (∀ j≤ i, ψ j=θ j) := by
  let U := T.insertionSort (·≤·)
  let u := U.length
  have valid' := (comp_post v pos inP er suit T ord bin).1
  by_cases empty : u=0
  · have simpC : comp P i T=P := by unfold comp; rw [if_pos empty]
    simp only [compData,if_pos (show (T.insertionSort (·≤·)).length = 0 from empty)]
    exact ⟨mono,simpC.symm ▸ v,simpC.symm ▸ R,trivial,by rw [simpC],fun _ _=>trivial⟩
  have hit : P[i-1]?=some r :=
    (List.getElem?_eq_getElem (by omega)).trans (congrArg some er)
  have shape : comp P i T=(P.take (i-1)++compBlock r i U)++(P.drop i).map (laterRow i u) := by
    unfold comp
    rw [if_neg empty,hit]
    simp only [compBlock,completedCore,List.append_assoc]
    rfl
  have eqLen : (comp P i T).length = P.length+u := by
    rw [shape]
    simp only [List.length_append,List.length_take,comp_block_length,List.length_map,List.length_drop]
    change min (i-1) P.length+(u+1)+(P.length-i)=P.length+u
    omega
  have lw := R.length_eq
  have wi : i-1<words.length := by omega
  let J := words[i-1]'wi
  have row : RowAt i r := by
    have e := v.rows (i-1) (by omega)
    rwa [er,show i-1+1=i by omega] at e
  have act : RowActs E J (r.1.map θ) r.2 := by
    have e := R.get (i := i-1) (by omega) wi
    change RowActs E J ((P[i-1]'(by omega)).1.map θ) (P[i-1]'(by omega)).2 at e
    rwa [er] at e
  obtain ⟨sz,l2⟩ := suitable_size row suit
  let l := r.2
  let xs := r.1.map θ
  let ys := (U.map θ).map (E.act J)
  let ψ := compPts θ i u ys
  have lenY : ys.length=u := by simp [ys,u]
  have lpos : 0<l := by omega
  have lenXs : xs.length=2*l+1 := by simpa [xs,l] using sz
  have hiEq : gapHi r = r.1[r.2]'(by omega) := List.getD_eq_getElem _ _ _
  have ownEq : r.1[r.1.length-2]'(by omega) = i := by
    have h := row.own
    unfold fromEnd at h
    rwa [List.getD_eq_getElem _ _ (by omega)] at h
  have nextEq : r.1[2*r.2]'(by omega) = i+1 := by
    have h := row.next
    unfold fromEnd at h
    rw [List.getD_eq_getElem _ _ (by omega)] at h
    rw [← h]
    congr 1
    omega
  have lowImg : E.act J (θ (gapLo r)) = θ i := by
    have e := row_image act (r.2-1) (by omega)
    change E.act J (θ (gapLo r)) = _ at e
    rw [show r.2-1+r.2=r.1.length-2 by omega,List.getD_eq_getElem _ _ (by omega),ownEq] at e
    exact e
  have highImg : E.act J (θ (gapHi r)) = θ (i+1) := by
    have e := row_image act r.2 (by omega)
    change E.act J (θ (gapHi r)) = _ at e
    rw [← two_mul,List.getD_eq_getElem _ _ (by omega),nextEq] at e
    exact e
  have yord : ys.Pairwise (· < ·) :=
    List.pairwise_map.mpr (List.pairwise_map.mpr (ord.imp fun h => E.act_strictMono J (mono h)))
  have ybound : ∀ y∈ys, θ i<y ∧ y<θ (i+1) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hx
    obtain ⟨hb,hc⟩ := bin t ht
    exact ⟨lowImg ▸ E.act_strictMono J (mono hb),highImg ▸ E.act_strictMono J (mono hc)⟩
  have mp : StrictMono ψ := by
    dsimp only [ψ]
    rw [← lenY]; exact compPts_strict mono yord ybound
  have before : Rows E ψ (P.take (i-1)) (words.take (i-1)) := by
    apply (take_rows R (by omega)).agree (N := i) _ (fun _ h => compPts_low h)
    intro r' hr x hx
    obtain ⟨k,hk,rfl⟩ := List.mem_iff_getElem.mp hr
    rw [List.getElem_take] at hx
    have lt : k< i-1 := by simp only [List.length_take] at hk; omega
    exact ((v.rows k (by omega)).entry_le hx).trans (by omega)
  have after := rows_rename (drop_rows R inP) (compPts_bump θ i u ys)
  have coreMap (W : Row) (bd : ∀ x∈completedCore r W, x≤ i) :
      (completedCore r W).map ψ = xs.take l ++ W.map θ ++ (xs.drop l).dropLast := by
    rw [List.map_congr_left (fun x hx => compPts_low (bd x hx))]
    simp only [completedCore,xs,l,List.map_append,List.map_take,List.map_drop,List.map_dropLast]
  have HH := image_head act lenXs lpos
  have hh : 0<xs.length := by omega
  have lastImg : E.act J (E.act J (xs[0]'hh)) = θ (i+1) := by
    rw [← image_last act lenXs lpos]
    simp only [List.getElem_map,nextEq]
  have ep (W : Row) : 0<(xs.take l ++ W.map θ).length := by simp [lenXs]; omega
  have ec (W : Row) : E.crit J = (xs.take l ++ W.map θ)[0]'(ep W) := by
    rw [List.getElem_append_left (by simp [lenXs]; omega),List.getElem_take]
    exact act.1.2
  have mid : Rows E ψ (compBlock r i U) (List.replicate (u+1) J) := by
    rw [← comp_block_length r i U]
    apply rows_repeat
    intro q hq
    unfold compBlock at hq
    rcases List.mem_append.mp hq with even | odd
    · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp even
      have ku : k< u := by simpa [u] using hk
      let W := U.take (k+1)
      have b : ∀ x∈W, gapLo r<x ∧ x<gapHi r :=
        fun x hx => bin x ((List.take_sublist ..).subset hx)
      have core := (core_order row suit ord.take b).2.1
      change RowActs E J ((completedCore r W ++ List.range' (i+1) (k+1)).map ψ) (l+k+1)
      rw [List.map_append,coreMap W core,compPts_range lenY _ (by omega),← HH]
      have e : ys.take (k+1) = (W.map θ).map (E.act J) := by simp [ys,W,List.map_take]
      rw [e]
      have len : (xs.take l ++ W.map θ).length = l+k+1 := by simp [W,lenXs]; omega
      simpa only [List.map_append,List.append_assoc,len] using
        even_rowActs (xs.take l ++ W.map θ) (ep W) (ec W)
    · obtain rfl := List.mem_singleton.mp odd
      have core := (core_order row suit ord bin).2.1
      change RowActs E J ((completedCore r U ++ List.range' (i+1) (u+1)).map ψ) (l+u)
      rw [List.map_append,coreMap _ core,← HH,List.range'_concat,List.map_append,
        compPts_range lenY _ le_rfl,List.take_of_length_le (l:=ys) lenY.le]
      have finalPt : ψ (i+1+1*u)=θ (i+1) := by
        change compPts θ i u ys (i+1+1*u)=θ (i+1)
        rw [compPts_high (by omega)]
        congr 1
        omega
      simp only [List.map_cons,List.map_nil,finalPt]
      have len : (xs.take l ++ U.map θ).length = l+u := by simp [lenXs,u]; omega
      have head : (xs.take l ++ U.map θ)[0]'(ep U) = xs[0]'hh := by
        rw [List.getElem_append_left (by simp [lenXs]; omega),List.getElem_take]
      simpa only [List.map_append,List.append_assoc,len,ys,head,lastImg] using
        odd_rowActs (xs.take l ++ U.map θ) (ep U) (ec U)
  simp only [compData,if_neg (show (T.insertionSort (·≤·)).length ≠ 0 from empty),
    List.getElem?_eq_getElem wi]
  refine ⟨mp,valid',?_,
    comp_preserves_last pos (by omega),?_,fun _ h=>compPts_low h⟩
  · rw [shape]
    exact (before.append mid).append after
  · rw [eqLen]
    change compPts θ i u ys (P.length+u+1) = _
    rw [compPts_high (by omega)]
    congr 1
    omega

theorem realize_comp {P : Pat} {θ : ℕ → α} {words : List E.A}
    (v : Valid P) (R : Rows E θ P words) (mono : StrictMono θ)
    {i : ℕ} (pos : 0 < i) (inP : i≤P.length)
    {r : Row×ℕ} (er : P[i-1]'(by omega)=r) (suit : suitable r.1=true)
    (T : Row) (ord : Increasing (T.insertionSort (·≤·)))
    (bin : ∀ x∈T.insertionSort (·≤·), gapLo r<x ∧ x<gapHi r) :
    ∃ ψ ws, StrictMono ψ ∧ Valid (comp P i T) ∧ Rows E ψ (comp P i T) ws ∧
      ws.getLast? = words.getLast? ∧ ψ ((comp P i T).length+1) = θ (P.length+1) ∧
      (∀ j≤ i, ψ j=θ j) := by
  exact ⟨_,_,realize_comp_exact v R mono pos inP er suit T ord bin⟩

theorem realize_fullcomp {P : Pat} {θ : ℕ → α} {words : List E.A}
    (v : Valid P) (R : Rows E θ P words) (mono : StrictMono θ)
    {k : ℕ} (idx : k<P.length) (suit : suitable P[k].1=true) :
    ∃ ψ ws, StrictMono ψ ∧ Valid (fullcomp P (k+1)) ∧ Rows E ψ (fullcomp P (k+1)) ws ∧
      ws.getLast? = words.getLast? ∧ ψ ((fullcomp P (k+1)).length+1) = θ (P.length+1) ∧
      (∀ j≤2, ψ j=θ j) := by
  let r := P[k]
  let T := inserted P (gapLo r) (gapHi r)
  have row : RowAt (k+1) r := v.rows k idx
  have bound : gapHi r≤P.length := by have := (gap_bounds row suit).2.1; omega
  have defn : fullcomp P (k+1)=comp P (k+1) T := by
    unfold fullcomp
    rw [Nat.add_sub_cancel,List.getElem?_eq_getElem idx]
    rfl
  have h := inserted_sort v (lo := gapLo r) bound
  rw [defn]
  obtain ⟨ψ,ws,mp,vc,rc,wc,top,lo⟩ :=
    realize_comp v R mono (i:=k+1) (by omega) (by omega) (r:=r) (by simp [r]) suit T h.1 h.2
  have hk := suitable_after_base v idx suit
  exact ⟨ψ,ws,mp,vc,rc,wc,top,fun j hj => lo j (by omega)⟩

theorem realize_completion_fold {Q : Pat} :
    ∀ is : List ℕ, ∀ {P : Pat} {θ : ℕ → α} {words : List E.A},
      Valid P → Rows E θ P words → StrictMono θ → List.Pairwise (· > ·) is →
      (∀ k∈is,∃ h : k<P.length,∃ g : k<Q.length,P[k]=Q[k] ∧ suitable Q[k].1=true) →
      ∃ ψ ws, StrictMono ψ ∧ Valid (is.foldl (fun X k=>fullcomp X (k+1)) P) ∧
        Rows E ψ (is.foldl (fun X k=>fullcomp X (k+1)) P) ws ∧
        ws.getLast? = words.getLast? ∧
        ψ ((is.foldl (fun X k=>fullcomp X (k+1)) P).length+1)=θ (P.length+1) ∧
        (∀ j≤2,ψ j=θ j) := by
  intro is
  induction is with
  | nil =>
    intro P θ words v R mono _ _
    exact ⟨θ,words,mono,v,R,rfl,rfl,fun _ _=>rfl⟩
  | cons k K ih =>
    intro P θ words v R mono order items
    obtain ⟨hk,hq,eq,suit⟩ := items k (List.mem_cons_self ..)
    have good : suitable P[k].1=true := by rwa [eq]
    obtain ⟨_,kept,len⟩ := fullcomp_post v hk good
    obtain ⟨φ,us,mp,vp,rp,wp,tp,lp⟩ := realize_fullcomp v R mono hk good
    have items' : ∀ j∈K, ∃ h : j<(fullcomp P (k+1)).length,
        ∃ g : j<Q.length,(fullcomp P (k+1))[j]=Q[j] ∧ suitable Q[j].1=true := by
      intro j hj
      obtain ⟨jp,jq,same,fit⟩ := items j (List.mem_cons_of_mem _ hj)
      have earlier := (List.pairwise_cons.mp order).1 j hj
      have jl : j<(P.take k).length := by rw [List.length_take]; omega
      have eq' := kept.getElem jl
      rw [List.getElem_take] at eq'
      exact ⟨jp.trans_le len,jq,eq'.symm.trans same,fit⟩
    obtain ⟨ψ,ws,mq,vq,rq,wq,tq,lq⟩ := ih vp rp mp (List.pairwise_cons.mp order).2 items'
    exact ⟨ψ,ws,mq,vq,rq,wq.trans wp,tq.trans tp,fun j h=>(lq j h).trans (lp j h)⟩

/-- The full actual M call, not just its partial-copy stage. The
completion schedule reuses all named witnesses and retains the
last word generated by the one genuine application of Copied. -/
theorem realize_M {P Q : Pat} {θ : ℕ → α} {words : List E.A}
    {J : E.A} {m : ℕ} (v : Valid P) (R : Rows E θ P words) (mono : StrictMono θ)
    (lastP : words.getLast? = some J) (run : M P = some Q)
    (lining : LinedC E (θ 0) m (θ 1) (θ 2)) :
    ∃ (ψ : ℕ → α) (ws : List E.A) (parent child : Capped E),
      StrictMono ψ ∧ Valid Q ∧ Rows E ψ Q ws ∧ ws.getLast? = some child.word ∧
      parent.word = J ∧ parent.top = θ (P.length+1) ∧ child.top = ψ (Q.length+1) ∧
      child.top = parent.top ∧ Capped.Below child parent ∧
      (∀ j≤2, ψ j=θ j) ∧ LinedC E (ψ 0) m (ψ 1) (ψ 2) := by
  unfold M at run
  obtain ⟨C,cp,rfl⟩ := Option.map_eq_some_iff.mp run
  obtain ⟨φ,us,parent,child,mp,vc,rc,wc,wp,tp,hc,ct,below,keep⟩ :=
    realize_copied v R mono lastP cp
  let is := (List.range C.length).reverse.filter (fun k => suitable (C.getD k ([],0)).1)
  have order : List.Pairwise (· > ·) is :=
    List.Pairwise.sublist (List.filter_sublist ..) List.pairwise_lt_range.reverse
  have items : ∀ k∈is,∃ h : k<C.length,∃ g : k<C.length,C[k]=C[k] ∧ suitable C[k].1=true := by
    intro k hk
    have mem := List.mem_filter.mp hk
    have b := List.mem_range.mp (List.mem_reverse.mp mem.1)
    exact ⟨b,b,rfl,by simpa only [List.getD_eq_getElem _ _ b] using mem.2⟩
  obtain ⟨ψ,ws,mq,vq,rq,wq,tq,lq⟩ := realize_completion_fold is vc rc mp order items
  have low : ∀ j≤2,ψ j=θ j := fun j h => (lq j h).trans (keep j (h.trans v.base_len))
  refine ⟨ψ,ws,parent,child,mq,vq,rq,wq.trans wc,wp,tp,ct.trans tq.symm,hc,below,low,?_⟩
  rwa [low 0 (by decide),low 1 (by decide),low 2 (by decide)]

end LogicUnity.CrossRepo.AppSemanticCompletion

#print axioms LogicUnity.CrossRepo.AppSemanticCompletion.even_rowActs
#print axioms LogicUnity.CrossRepo.AppSemanticCompletion.odd_rowActs
#print axioms LogicUnity.CrossRepo.AppSemanticCompletion.realize_comp

#print axioms LogicUnity.CrossRepo.AppSemanticCompletion.realize_fullcomp
#print axioms LogicUnity.CrossRepo.AppSemanticCompletion.realize_completion_fold
#print axioms LogicUnity.CrossRepo.AppSemanticCompletion.realize_M
