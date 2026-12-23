variable {P Q R U V X Y H A B C D T X₁ X₂ Y₁ Y₂ : Pat} {a b x y : O} {i j k l m n N : ℕ} {xs ys zs us vs ws : List ℕ}

/-! ## Walks that stay long -/

/-- `xs` leads from `P` to `T`, and all its tapes have at least `n` rows. -/
inductive Hi (n : ℕ) : Pat → List ℕ → Pat → Prop
  | nil {P : Pat} : n ≤ P.length → Hi n P [] P
  | cons {P Q T : Pat} {i : ℕ} {ys : List ℕ} : rawStep P i = some Q → n ≤ P.length → Hi n Q ys T → Hi n P (i::ys) T
theorem Hi.walk (h : Hi n P xs T) : RawCallOrder.walk rawStep P xs = some T := by
  induction h with
  | nil => rfl
  | cons e _ _ ih => simp [RawCallOrder.walk,e,ih]
theorem Hi.trans (h : Hi n P xs Q) (g : Hi n Q ys T) : Hi n P (xs++ys) T := by
  induction h with
  | nil => exact g
  | cons e l _ ih => exact .cons e l (ih g)
theorem Hi.mono (h : Hi n P xs T) (l : m ≤ n) : Hi m P xs T := by
  induction h with
  | nil g => exact .nil (l.trans g)
  | cons e g _ ih => exact .cons e (l.trans g) ih
/-- **A stable ranked tape goes down to each of its prefixes without a shorter tape before.** -/
theorem hi_prefix (v : Valid P) (s : Stable P) (r : Ranked P) (d : D <+: P) (two : 2 ≤ D.length) : ∃ xs, Hi D.length P xs D := by
  have w : Reaches P D := (List.prefix_iff_eq_take.mp d).symm ▸ RawStablePrefixAccess.complete_prefix_reached v s r two d.length_le
  clear r
  induction w with
  | refl => exact ⟨[],.nil le_rfl⟩
  | @tail Q P w e ih =>
    by_cases l : D.length = P.length
    · exact ⟨[],d.eq_of_length l ▸ .nil le_rfl⟩
    have le := d.length_le
    have g : D <+: P.dropLast := List.prefix_of_prefix_length_le d (List.dropLast_prefix P) (by rw [List.length_dropLast]; omega)
    obtain ⟨i,e'⟩ := id e
    obtain ⟨xs,h⟩ := ih (raw_call_valid v e') (raw_stable v s e) (g.trans (RawStablePrefixAccess.stable_step_prefix v s e))
    exact ⟨i::xs,.cons e' le h⟩
/-- If the first tape is shorter than all tapes of the second walk, the scan says "earlier", whatever the first address is. -/
theorem scan_high (h : Hi n B ys T) (l : A.length < n) : ∀ k, ys.length ≤ k → BOPath.scan k A B xs ys = true := by
  induction h with
  | nil g => intro k _; cases k <;> simp [BOPath.scan,l.trans_le g]
  | cons e g _ ih =>
    intro k q
    obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by simp only [List.length_cons] at q; omega⟩
    rw [BOPath.scan.eq_def]
    dsimp only
    rw [if_pos (l.trans_le g),e,Option.getD_some]
    exact ih k (by simp only [List.length_cons] at q; omega)
theorem walk_of_reaches (w : Reaches P Q) : ∃ xs, RawCallOrder.walk rawStep P xs = some Q := by
  induction w with
  | refl => exact ⟨[],rfl⟩
  | tail _ e ih => obtain ⟨i,e⟩ := e; obtain ⟨xs,h⟩ := ih; exact ⟨i::xs,by simp [RawCallOrder.walk,e,h]⟩
theorem names_of_reaches (r : Ranked P) (w : Reaches P Q) (c : Raw.case Q = .successor) : ∃ xs a, Names P xs a ∧ HasRankRaw Q.dropLast a := by
  obtain ⟨xs,h⟩ := walk_of_reaches w
  have e : rawStep Q 0 = some Q.dropLast := by simp [rawStep,c]
  obtain ⟨a,g⟩ := (w.trans (.call ⟨0,e⟩)).ranked r
  exact ⟨xs,a,⟨Q,h,c,g⟩,g⟩

/-! ## Two children of an unstable limit tape -/

/-- The data of a wrong answer: `A`, `B` are two children of `R` by rule 2, `X₁`, `X₂` their completed forms, and the successor tape `T`, longer than `A`, is met below both. -/
structure Clash (R A B X₁ X₂ Y₁ Y₂ T V : Pat) (i j n : ℕ) (ws : List ℕ) : Prop where
  goA : rawStep R i = some A
  goB : rawStep R j = some B
  caseA : Raw.case A = .M
  caseB : Raw.case B = .M
  doneA : M A = some X₁
  doneB : M B = some X₂
  size : 2 ≤ n ∧ n ≤ X₁.length ∧ n ≤ X₂.length ∧ A.length < n ∧ n ≤ B.length ∧ n ≤ T.length
  stepA : rawStep (X₁.take n) 0 = some Y₁
  stepB : rawStep (X₂.take n) 0 = some Y₂
  inA : T <+: Y₁
  inB : T <+: Y₂
  last : Raw.case T = .successor
  more : RawCallOrder.walk rawStep (X₁.take (n+1)) ws = some V ∧ n+1 ≤ X₁.length
  top : ∃ t, X₁.take n++[t] <+: V ∧ Raw.case (X₁.take n++[t]) = .successor
theorem reach_prefix (v : Valid P) (s : Stable P) (r : Ranked P) (d : D <+: P) (two : 2 ≤ D.length) : Reaches P D := by
  obtain ⟨_,h⟩ := hi_prefix v s r d two
  exact walk_reaches h.walk
/-- **What follows if the root has a rank.** There are two addresses of the same tape `T` for which the scan says "earlier";
and an address of a tape with a greater rank for which it also says "earlier" than an address of `T`. -/
theorem Clash.wrong (h : Clash R A B X₁ X₂ Y₁ Y₂ T V i j n ws) (v : Valid R) (r : Ranked R) :
    ∃ xs ys zs, ∃ a b : O, Names R xs a ∧ Names R ys a ∧ BOPath.earlier R xs ys = true ∧ Names R zs b ∧ a < b ∧ BOPath.earlier R zs ys = true := by
  obtain ⟨two,n1,n2,small,nB,nT⟩ := h.size
  have vA := raw_call_valid v h.goA
  have vB := raw_call_valid v h.goB
  have wA : Reaches R A := .call ⟨_,h.goA⟩
  have wB : Reaches R B := .call ⟨_,h.goB⟩
  have s1 := RawStableSweep.M_stabilizes vA h.doneA
  have s2 := RawStableSweep.M_stabilizes vB h.doneB
  have e1 : rawStep A 0 = some X₁ := by simp [rawStep,h.caseA,h.doneA]
  have e2 : rawStep B 0 = some X₂ := by simp [rawStep,h.caseB,h.doneB]
  have v1 := raw_call_valid vA e1
  have v2 := raw_call_valid vB e2
  have w1 : Reaches R X₁ := wA.trans (.call ⟨_,e1⟩)
  have w2 : Reaches R X₂ := wB.trans (.call ⟨_,e2⟩)
  -- the first `n` rows
  have p1 : (X₁.take n).length = n := by rw [List.length_take]; omega
  have p2 : (X₂.take n).length = n := by rw [List.length_take]; omega
  have u1 := reach_prefix v1 s1 (w1.ranked r) (List.take_prefix n X₁) (by omega)
  have vp1 := reaches_valid v1 u1
  have sp1 := stable_reaches v1 s1 u1
  have wy1 : Reaches (X₁.take n) T := (Reaches.call ⟨_,h.stepA⟩).trans
    (reach_prefix (raw_call_valid vp1 h.stepA) (raw_stable vp1 sp1 ⟨_,h.stepA⟩) (((w1.trans u1).trans (.call ⟨_,h.stepA⟩)).ranked r) h.inA (by omega))
  -- the address below `B`
  obtain ⟨us,g1⟩ := hi_prefix v2 s2 (w2.ranked r) (List.take_prefix n X₂) (by omega)
  have u2 := walk_reaches g1.walk
  have vp2 := reaches_valid v2 u2
  have sp2 := stable_reaches v2 s2 u2
  obtain ⟨vs,g2⟩ := hi_prefix (raw_call_valid vp2 h.stepB) (raw_stable vp2 sp2 ⟨_,h.stepB⟩) (((w2.trans u2).trans (.call ⟨_,h.stepB⟩)).ranked r) h.inB (by omega)
  have hi : Hi n B (0::(us++0::vs)) T := .cons e2 nB ((g1.mono (by omega)).trans (.cons h.stepB (by omega) (g2.mono nT)))
  -- the same tape below `A`
  obtain ⟨xs,x⟩ := walk_of_reaches (((.call ⟨_,e1⟩ : Reaches A X₁).trans u1).trans wy1)
  have eT : rawStep T 0 = some T.dropLast := by simp [rawStep,h.last]
  have wT : Reaches R T := (w1.trans u1).trans wy1
  obtain ⟨a,ha⟩ := (wT.trans (.call ⟨_,eT⟩)).ranked r
  -- a greater one below `A`
  obtain ⟨t,pre,ct⟩ := h.top
  have u3 := reach_prefix v1 s1 (w1.ranked r) (List.take_prefix (n+1) X₁) (by rw [List.length_take]; omega)
  have vp3 := reaches_valid v1 u3
  have sp3 := stable_reaches v1 s1 u3
  have u4 := walk_reaches h.more.1
  have wW := reach_prefix (reaches_valid vp3 u4) (stable_reaches vp3 sp3 u4) (((w1.trans u3).trans u4).ranked r) pre (by rw [List.length_append]; omega)
  obtain ⟨zs,z⟩ := walk_of_reaches ((((.call ⟨_,e1⟩ : Reaches A X₁).trans u3).trans u4).trans wW)
  have eW : rawStep (X₁.take n++[t]) 0 = some (X₁.take n) := by simp [rawStep,ct]
  obtain ⟨b,hb⟩ := (w1.trans u1).ranked r
  have less : a < b := by
    obtain ⟨ks,q⟩ := walk_of_reaches wy1
    obtain ⟨c,le,hc⟩ := DotConeDescent.rank_below_walk hb q
    have := hasRankRaw_unique hc (.succ h.last ha)
    rw [this] at le
    exact (Order.lt_succ a).trans_le le
  have cut : ∀ ts, BOPath.earlier R (i::ts) (j::(0::(us++0::vs))) = true := fun ts => by
    unfold BOPath.earlier
    rw [show (i::ts).length+(j::(0::(us++0::vs))).length = (ts.length+1+(0::(us++0::vs)).length)+1 by simp only [List.length_cons]; omega,BOPath.scan.eq_def]
    simp only [lt_irrefl,if_false,h.goA,h.goB,Option.getD_some]
    exact scan_high hi small _ (by omega)
  refine ⟨i::xs,j::(0::(us++0::vs)),i::zs,a,b,⟨T,by simp [RawCallOrder.walk,h.goA,x],h.last,ha⟩,⟨T,?_,h.last,ha⟩,cut xs,⟨X₁.take n++[t],by simp [RawCallOrder.walk,h.goA,z],ct,by rw [List.dropLast_concat]; exact hb⟩,less,cut zs⟩
  have := hi.walk
  simp only [RawCallOrder.walk,h.goB,Option.bind_some] at this ⊢
  exact this
theorem Clash.not_fit (h : Clash R A B X₁ X₂ Y₁ Y₂ T V i j n ws) (v : Valid R) : ¬ Fit R := by
  intro f
  obtain ⟨xs,ys,zs,a,b,p,q,s,_⟩ := h.wrong v f.ranked
  have key := f.lt (m:=number xs) (n:=number ys) (by rw [names,path_number]; exact p) (by rw [names,path_number]; exact q)
  rw [earlierAt,path_number,path_number] at key
  exact lt_irrefl _ (key.mp s)

/-! ## The two roots with five rows -/

def headF : Pat := base++[([0,1,2,3,4],2),([0,1,3,4,5],2)]
def rootF (c : ℕ) : Pat := headF++[([0,1,2,c,5,6],3)]
