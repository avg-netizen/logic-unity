import LogicUnity.Lanes.AstraA6.FirstLimitHeader

/-! # Copy under uniform header translation (A-R49 §2.1) -/

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.OpusA6

/-- The final row has valid application indices, is strictly increasing, and
starts its copy after the omitted row one. -/
def CopyWindow (p : Pat) : Prop :=
  3 ≤ p.length ∧
    let r := p.getLastD ([],0)
    r.2 + 2 ≤ r.1.length ∧ r.1.Pairwise (· < ·) ∧ 2 ≤ fromEnd r.1 (r.2 + 2)

instance (p : Pat) : Decidable (CopyWindow p) := by
  unfold CopyWindow
  infer_instance

private theorem getD_add (c : ℕ) {t : Row} {k : ℕ} (hk : k < t.length) :
    (t.map (· + c)).getD k 0 = t.getD k 0 + c := by
  rw [List.getD_eq_getElem (t.map (· + c)) 0 (by simpa using hk), List.getD_eq_getElem t 0 hk, List.getElem_map]

private theorem fromEnd_add (c : ℕ) {t : Row} {k : ℕ}
    (ht : 0 < t.length) (hk : 0 < k) :
    fromEnd (t.map (· + c)) k = fromEnd t k + c := by
  simp only [fromEnd, List.length_map]
  apply getD_add
  omega

private theorem idxOf_add (c x : ℕ) (t : Row) :
    (t.map (· + c)).idxOf (x+c) = t.idxOf x := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    by_cases ha : a = x
    · subst a; simp
    · simp only [List.map_cons, List.idxOf_cons_ne _ ha,
        List.idxOf_cons_ne _ (show a+c ≠ x+c by omega), ih]

private theorem idxOf_add_step_lt {t : Row} {x l : ℕ} (hs : t.Pairwise (· < ·))
    (hl : l+2 ≤ t.length) (hm : x ∈ t) (hx : x < fromEnd t (l+2)) :
    t.idxOf x + l < t.length := by
  have hi := List.idxOf_lt_length_of_mem hm
  have hj : t.length - (l+2) < t.length := by omega
  rw [fromEnd, List.getD_eq_getElem t 0 hj] at hx
  have hi' := List.getElem_idxOf hi
  by_contra! h
  have hji : t.length - (l+2) < t.idxOf x := by omega
  have hlt := List.pairwise_iff_getElem.mp hs _ _ hj hi hji
  omega

/-- The literal application rule commutes with addition, including failure. -/
theorem apEntry_headerShift (c : ℕ) {t : Row} {l : ℕ} (hl : l+2 ≤ t.length)
    (hs : t.Pairwise (· < ·)) (x : ℕ) :
    apEntry (t.map (· + c)) l (x+c) = (apEntry t l x).map (· + c) := by
  have ht : 0 < t.length := by omega
  have hh : (t.map (· + c)).headD 0 = t.headD 0 + c := by
    cases t <;> simp_all
  unfold apEntry
  rw [fromEnd_add c ht (by omega : 0 < l+1), fromEnd_add c ht (by omega : 0 < l+2),
    fromEnd_add c ht (by decide : 0 < 2), hh]
  have hmem : x+c ∈ t.map (· + c) ↔ x ∈ t := by simp
  simp only [Nat.add_lt_add_iff_right, hmem]
  split_ifs with h₁ h₂ h₃ hm
  all_goals try rfl
  · rw [idxOf_add, getD_add c (idxOf_add_step_lt hs hl hm h₃)]
    rfl
  · simp only [Option.map_some,Option.some.injEq]
    omega

private theorem optMap_shift {α β γ δ : Type} (f : α → Option β) (g : γ → Option δ)
    (u : α → γ) (v : β → δ) (comm : ∀ x, g (u x) = (f x).map v) (xs : List α) :
    optMap g (xs.map u) = (optMap f xs).map (List.map v) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,optMap,comm,ih]
    cases f x <;> cases optMap f xs <;> rfl

private theorem ap_add (c : ℕ) {t : Row} {l : ℕ} (hl : l+2 ≤ t.length)
    (hs : t.Pairwise (· < ·)) (ha : 2 ≤ fromEnd t (l+2)) (s : Row) :
    ap (s.map (· + c)) (t.map (· + c)) l = (ap s t l).map (List.map (· + c)) := by
  rw [ap, ap]
  simp only [List.length_map, fromEnd_add c (by omega : 0 < t.length) (by omega : 0 < l+2),
    if_neg (by omega : ¬(t.length < l+2 ∨ fromEnd t (l+2) + c = 0)),
    if_neg (by omega : ¬(t.length < l+2 ∨ fromEnd t (l+2) = 0))]
  exact optMap_shift _ _ _ _ (apEntry_headerShift c hl hs) _


private theorem exists_cons_snoc {p : Pat} (hp : 2 ≤ p.length) :
    ∃ z xs t l, p = (z :: xs) ++ [(t,l)] := by
  cases p with
  | nil => simp at hp
  | cons z ys =>
    have hys : ys ≠ [] := by rintro rfl; simp at hp
    obtain ⟨t,l,hl⟩ : ∃ t l, ys.getLast hys = (t,l) := ⟨_,_,(Prod.eta _).symm⟩
    refine ⟨z,ys.dropLast,t,l,?_⟩
    rw [← hl]
    exact congrArg (z :: ·) (List.dropLast_append_getLast hys).symm

private theorem header_cons_snoc (c : ℕ) (h : Pat) (z : Row × ℕ) (xs : Pat)
    (t : Row) (l : ℕ) :
    headerShift c h ((z :: xs) ++ [(t,l)]) =
      (h ++ xs.map (relRow c false)) ++ [(t.map (· + c),l)] := by
  simp [headerShift,List.append_assoc]

theorem CopyWindow.headerShift {c : ℕ} {h p : Pat} (hw : CopyWindow p)
    (hh : h.length = c+1) : CopyWindow (headerShift c h p) := by
  obtain ⟨z,xs,t,l,rfl⟩ := exists_cons_snoc (p := p) (by have := hw.1; omega)
  simp only [CopyWindow, List.getLastD_concat] at hw
  rw [header_cons_snoc]
  simp only [CopyWindow,List.getLastD_concat,List.length_append,List.length_singleton,
    List.length_map,hh,List.pairwise_map,fromEnd_add c (by have := hw.2.1; omega : 0<t.length)
      (by omega : 0<l+2)]
  have hlen := hw.1
  simp only [List.length_append,List.length_cons,List.length_nil] at hlen
  exact ⟨by omega,hw.2.1,by simpa using hw.2.2.1,by have := hw.2.2.2; omega⟩

private theorem mapCopy_add (c : ℕ) {t : Row} {l : ℕ} (hl : l+2 ≤ t.length)
    (hs : t.Pairwise (· < ·)) (ha : 2 ≤ fromEnd t (l+2)) (blk : Pat) :
    optMap (fun r : Row × ℕ => (ap r.1 (t.map (· + c)) l).map (fun s => (s,r.2)))
      (blk.map (relRow c false)) =
    (optMap (fun r : Row × ℕ => (ap r.1 t l).map (fun s => (s,r.2))) blk).map
      (List.map (relRow c false)) := by
  apply optMap_shift
  intro r
  simp only [relRow_false,ap_add c hl hs ha]
  cases ap r.1 t l <;> simp only [Option.map_none,Option.map_some,relRow_false]

private theorem copyBlock_headerShift (c : ℕ) {h p : Pat} (hh : h.length = c+1)
    {a : ℕ} (ha : 2 ≤ a) (b : ℕ) :
    ((headerShift c h p).drop (a+c-1)).take (b+c-(a+c)) =
      (((p.drop (a-1)).take (b-a)).map (relRow c false)) := by
  have hi : a+c-1 = h.length+(a-2) := by omega
  rw [headerShift,hi,List.drop_length_add_append,← List.map_drop,List.drop_drop]
  rw [show 1+(a-2) = a-1 by omega, show b+c-(a+c)=b-a by omega,List.map_take]

/-- Copy commutes with header translation even when the literal copy fails. -/
theorem copied_headerShift {c : ℕ} {h p : Pat} (hh : h.length = c+1) (hw : CopyWindow p) :
    copied (headerShift c h p) = (copied p).map (headerShift c h) := by
  obtain ⟨z,xs,t,l,rfl⟩ := exists_cons_snoc (p := p) (by have := hw.1; omega)
  simp only [CopyWindow, List.getLastD_concat] at hw
  obtain ⟨hlen,hl,hs,ha⟩ := hw
  simp only [List.length_append,List.length_cons,List.length_nil] at hlen
  let p := (z :: xs) ++ [(t,l)]
  let pre := h ++ xs.map (relRow c false)
  have he : headerShift c h p = pre ++ [(t.map (· + c),l)] := header_cons_snoc ..
  have hpre : pre.length ≠ 1 := by simp only [pre,List.length_append,List.length_map,hh]; omega
  have ht : 0 < t.length := by omega
  change copied (headerShift c h p) = (copied p).map _
  rw [he,copied_concat hpre,copied_concat (by simp only [List.length_cons]; omega)]
  simp only [copiedWith, List.length_map, fromEnd_add c ht (by omega : 0<l+2),
    fromEnd_add c ht (by omega : 0<l+1),
    if_neg (by omega : ¬(t.length < l+2 ∨ fromEnd t (l+2)+c < 1)),
    if_neg (by omega : ¬(t.length < l+2 ∨ fromEnd t (l+2) < 1)),
    List.dropLast_concat]
  rw [← he, copyBlock_headerShift c hh ha, mapCopy_add c hl hs ha]
  cases optMap (fun r : Row × ℕ => (ap r.1 t l).map (fun s => (s,r.2)))
      ((p.drop (fromEnd t (l+2)-1)).take (fromEnd t (l+1)-fromEnd t (l+2))) with
  | none => rfl
  | some ys => simp [headerShift,pre,List.append_assoc]

/-- A successful copy under a positive translation passes the transient case test. -/
theorem case_headerShift {c : ℕ} {h p : Pat} (hc : 0<c) (hp : 2 ≤ p.length)
    (hcopy : copied (headerShift c h p) ≠ none) : Raw.case (headerShift c h p) = .M := by
  obtain ⟨z,xs,t,l,rfl⟩ := exists_cons_snoc hp
  rw [header_cons_snoc] at hcopy ⊢
  let pre := h ++ xs.map (relRow c false)
  let row := t.map (· + c)
  change copied (pre ++ [(row,l)]) ≠ none at hcopy
  change Raw.case (pre ++ [(row,l)]) = .M
  have hn : (pre ++ [(row,l)]).length ≠ 2 := by
    intro hlen
    exact hcopy (by simp [copied,hlen])
  have hn' : pre.length ≠ 1 := by
    simp only [List.length_append,List.length_singleton] at hn
    omega
  have hrow : row.take 3 ≠ [0,1,2] := by
    cases t with
    | nil => simp [row]
    | cons a t =>
      intro h
      have hzero := congrArg (List.headD · 0) h
      change a+c = 0 at hzero
      omega
  rw [Raw.case,if_neg hn,if_neg hcopy,kind_concat hn']
  simp [hrow]

end LogicUnity.Lanes.AstraA6
