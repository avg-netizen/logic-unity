import LogicUnity.Lanes.AstraA6.FirstLimitHeader

/-!
# Completion under uniform header translation

Completion chains follow only earlier addresses. The last header row supplies the
translated parent of source row one. Descending completion order keeps earlier
scheduled rows and their chain lookups in the untouched prefix.
-/

namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.OpusA6

/-- The row facts needed for translating the completion phase after a copy. -/
structure CompletionReady (p : Pat) : Prop where
  first : p[0]? = some ([0,1,2],1)
  row {k : ℕ} {r : Row × ℕ} (hr : p[k]? = some r) :
    r.1 ≠ [] ∧ fromEnd r.1 3 < k+1 ∧
      (suitable r.1 = true → r.2 < r.1.length ∧ r.1.getD r.2 0 < k+1)

private theorem getD_add_map {s : Row} {j c : ℕ} (hj : j < s.length) :
    (s.map (· + c)).getD j 0 = s.getD j 0 + c := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

private theorem fromEnd_add_map {s : Row} {c k : ℕ} (hs : s ≠ []) (hk : 0 < k) :
    fromEnd (s.map (· + c)) k = fromEnd s k + c := by
  simp only [fromEnd, List.length_map]
  apply getD_add_map
  have := List.length_pos_iff.mpr hs
  omega

theorem getElem?_headerShift {c : ℕ} {h p : Pat} (hh : h.length = c+1)
    {k : ℕ} (hk : 0 < k) :
    (headerShift c h p)[k+c]? = p[k]?.map (relRow c false) := by
  rw [headerShift, List.getElem?_append_right (by omega), List.getElem?_map,
    List.getElem?_drop]
  congr 2
  omega

private theorem suitable_relRow (c : ℕ) (r : Row × ℕ) :
    suitable (relRow c false r).1 = suitable r.1 := by simp [suitable]

/-- The row facts needed for completion also transport to the translated pattern. -/
theorem CompletionReady.headerShift {c : ℕ} {h p : Pat} (hh : h.length = c+1)
    (hH : CompletionReady h) (hP : CompletionReady p) :
    CompletionReady (AstraA6.headerShift c h p) := by
  constructor
  · rw [AstraA6.headerShift, List.getElem?_append_left (by omega)]
    exact hH.first
  · intro k r hk
    by_cases hlt : k < h.length
    · rw [AstraA6.headerShift, List.getElem?_append_left hlt] at hk
      exact hH.row hk
    · have hk' : 0 < k-c := by omega
      rw [show k = (k-c)+c by omega, getElem?_headerShift hh hk'] at hk
      obtain ⟨s,hs,he⟩ := Option.map_eq_some_iff.mp hk
      subst r
      obtain ⟨hn,hf,hl⟩ := hP.row hs
      simp only [relRow_false, List.length_map, fromEnd_add_map hn (by decide : 0 < 3)]
      refine ⟨by simpa using hn, by omega, ?_⟩
      intro su
      have ⟨hstep, hidx⟩ := hl (by simpa [suitable] using su)
      rw [getD_add_map hstep]
      exact ⟨hstep, by omega⟩

private theorem chainXs_translate {p q : Pat} {c lo x f g : ℕ}
    (hp : ∀ y, 0 < y → y ≤ x → fromEnd (p.getD (y-1) ([],0)).1 3 < y)
    (hq : ∀ y, 0 < y → y ≤ x →
      fromEnd (q.getD (y+c-1) ([],0)).1 3 = fromEnd (p.getD (y-1) ([],0)).1 3 + c)
    (hf : x ≤ f) (hg : x ≤ g) :
    chainXs q (lo+c) g (x+c) = (chainXs p lo f x).map (· + c) := by
  induction x using Nat.strong_induction_on generalizing f g with
  | h x ih =>
    by_cases hx : lo < x
    · cases f with
      | zero => omega
      | succ f =>
        cases g with
        | zero => omega
        | succ g =>
          have hx' : lo+c < x+c := by omega
          have hxp := hp x (by omega) le_rfl
          rw [chainXs, if_pos hx', chainXs, if_pos hx, hq x (by omega) le_rfl,
            List.map_cons]
          congr 1
          exact ih _ hxp
            (fun y hy hyx => hp y hy (by omega))
            (fun y hy hyx => hq y hy (by omega)) (by omega) (by omega)
    · rw [chainXs_stop p hx, chainXs_stop q (by omega)]
      rfl

/-- Every chain whose source addresses lie in the original prefix translates by adding
`c`. Both sides may have arbitrary extra rows. -/
theorem chainXs_headerShift {c lo x f g : ℕ} {h p : Pat} (srcTail dstTail : Pat)
    (hh : h.length = c+1)
    (hroot : fromEnd (h.getD c ([],0)).1 3 = c)
    (hfirst : p[0]? = some ([0,1,2],1))
    (hx : x ≤ p.length)
    (hp : ∀ k r, k < x → p[k]? = some r → r.1 ≠ [] ∧ fromEnd r.1 3 < k+1)
    (hf : x ≤ f) (hg : x ≤ g) :
    chainXs (headerShift c h p ++ dstTail) (lo+c) g (x+c) =
      (chainXs (p ++ srcTail) lo f x).map (· + c) := by
  apply chainXs_translate (f := f) (g := g) _ _ hf hg
  · intro y hy hyx
    have hidx : y-1 < p.length := by omega
    have hget := List.getElem?_eq_getElem (l := p) hidx
    rw [List.getD_append p srcTail _ _ hidx, List.getD_eq_getElem?_getD, hget]
    have hd := (hp (y-1) _ (by omega) hget).2
    simpa [show y-1+1 = y by omega] using hd
  · intro y hy hyx
    have hidx : y-1 < p.length := by omega
    have hget := List.getElem?_eq_getElem (l := p) hidx
    have hdst : y+c-1 < (headerShift c h p).length := by
      simp only [headerShift, List.length_append, List.length_map, List.length_drop, hh]
      omega
    rw [List.getD_append _ _ _ _ hdst, List.getD_append p srcTail _ _ hidx]
    by_cases hy1 : y = 1
    · subst y
      simp only [Nat.sub_self]
      rw [show 1+c-1 = c by omega, headerShift, List.getD_append _ _ _ _ (by omega),
        hroot, List.getD_eq_getElem?_getD, hfirst]
      exact (Nat.zero_add c).symm
    · rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, hget,
        show y+c-1 = (y-1)+c by omega, getElem?_headerShift (p := p) hh (k := y-1) (by omega),
        hget]
      simpa only [Option.map_some, Option.getD_some, relRow_false] using
        fromEnd_add_map (c := c) (k := 3) (hp (y-1) _ (by omega) hget).1 (by decide)

private def completionEntries (p : Pat) (r : Row × ℕ) : List ℕ :=
  ((chainXs p (r.1.getD (r.2-1) 0) (r.1.getD r.2 0) (r.1.getD r.2 0)).drop 1).dropLast

private theorem completionEntries_headerShift {c : ℕ} {h p : Pat} (srcTail dstTail : Pat)
    {r : Row × ℕ} (hh : h.length = c+1)
    (hroot : fromEnd (h.getD c ([],0)).1 3 = c)
    (hfirst : p[0]? = some ([0,1,2],1))
    (hl : r.2 < r.1.length) (hx : r.1.getD r.2 0 ≤ p.length)
    (hp : ∀ k s, k < r.1.getD r.2 0 → p[k]? = some s →
      s.1 ≠ [] ∧ fromEnd s.1 3 < k+1) :
    completionEntries (headerShift c h p ++ dstTail) (relRow c false r) =
      (completionEntries (p ++ srcTail) r).map (· + c) := by
  simp only [completionEntries, relRow_false, getD_add_map hl,
    getD_add_map (show r.2-1 < r.1.length by omega)]
  rw [chainXs_headerShift srcTail dstTail hh hroot hfirst hx hp le_rfl (by omega : r.1.getD r.2 0 ≤ r.1.getD r.2 0 + c)]
  simp

/-- Completion stability survives uniform translation even with an arbitrary appended tail. -/
theorem stable_headerShift {c : ℕ} {h p : Pat} (hh : h.length = c+1)
    (hroot : fromEnd (h.getD c ([],0)).1 3 = c)
    (hhStable : Stable h) (hpStable : Stable p) (hp : CompletionReady p) :
    Stable (headerShift c h p) := by
  intro tail r hr hs
  rcases List.mem_append.mp hr with hr | hr
  · rw [headerShift, List.append_assoc]
    exact hhStable _ r hr hs
  · obtain ⟨s, hdrop, rfl⟩ := List.mem_map.mp hr
    have hmem := List.mem_of_mem_drop hdrop
    have hsu : suitable s.1 = true := by simpa only [suitable_relRow] using hs
    obtain ⟨k,hk,he⟩ := List.mem_iff_getElem.mp hmem
    have hsget : p[k]? = some s := by rw [List.getElem?_eq_getElem hk, he]
    obtain ⟨hl,hx⟩ := (hp.row hsget).2.2 hsu
    have hc := completionEntries_headerShift [] tail hh hroot hp.first hl
      (by omega : s.1.getD s.2 0 ≤ p.length)
      (fun _ _ _ hr => ⟨(hp.row hr).1, (hp.row hr).2.1⟩)
    change completionEntries (headerShift c h p ++ tail) (relRow c false s) = []
    rw [hc]
    have ht : completionEntries (p ++ []) s = [] := hpStable [] s hmem hsu
    rw [ht, List.map_nil]

private theorem headerShift_append {c : ℕ} {h p tail : Pat} (hp : p ≠ []) :
    headerShift c h (p ++ tail) = headerShift c h p ++ tail.map (relRow c false) := by
  cases p with
  | nil => contradiction
  | cons r p => simp [headerShift, List.append_assoc]

private theorem map_add_range' (a n c : ℕ) :
    (List.range' a n).map (· + c) = List.range' (a+c) n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [List.range'_succ, List.map_cons, ih]
    congr 2
    omega

/-- The explicit insertion formula commutes with uniform translation at every retained row. -/
theorem comp_headerShift {c k : ℕ} {h p : Pat} {r : Row × ℕ}
    (hh : h.length = c+1) (hk : 0 < k) (hr : p[k]? = some r) (T : List ℕ) :
    comp (headerShift c h p) (k+c+1) (T.map (· + c)) =
      headerShift c h (comp p (k+1) T) := by
  have hkn := (List.getElem?_eq_some_iff.mp hr).1
  have htake : (headerShift c h p).take (k+c) = headerShift c h (p.take k) := by
    rcases p with _ | ⟨first, p⟩
    · simp at hkn
    rcases k with _ | k
    · omega
    simp only [headerShift, List.drop_succ_cons, List.drop_zero, List.take_succ_cons,
      List.take_append, hh, show k+1+c-(c+1) = k by omega, ← List.map_take]
    rw [List.take_of_length_le (by omega : h.length ≤ k+1+c)]
  have hdrop : (headerShift c h p).drop (k+c+1) = (p.drop (k+1)).map (relRow c false) := by
    rw [headerShift, List.drop_append, List.drop_eq_nil_of_le (by omega : h.length ≤ k+c+1),
      List.nil_append, hh, show k+c+1-(c+1)=k by omega, ← List.map_drop, List.drop_drop]
    rw [Nat.add_comm 1 k]
  have hpre : p.take k ≠ [] := by
    have hlen : (p.take k).length = k := by simp [Nat.min_eq_left (by omega : k ≤ p.length)]
    intro e
    rw [e] at hlen
    exact (Nat.ne_of_gt hk) hlen.symm
  have hs := getElem?_headerShift (p := p) hh hk
  rw [hr] at hs
  have hsort := List.map_insertionSort (α := ℕ) (β := ℕ) (· ≤ ·) (· ≤ ·) (· + c) T
    (by intro a _ b _; omega)
  rcases r with ⟨s,l⟩
  unfold comp
  simp only [← hsort, List.length_map, Nat.add_sub_cancel, hs, hr, Option.map_some, relRow_false]
  split
  · rfl
  · rw [htake, hdrop]
    simp only [List.append_assoc]
    rw [headerShift_append hpre]
    simp only [List.map_append, List.map_cons, List.map_nil, List.map_map,
      relRow_false, ← List.map_take, ← List.map_drop, ← List.map_dropLast, map_add_range']
    have hstart : k+c+1+1 = k+1+1+c := by omega
    congr 1
    · congr 1
      · apply List.map_congr_left
        intro j _
        simp [map_add_range', hstart]
      · congr 1
        · simp [hstart]
        · apply List.map_congr_left
          intro row _
          simp only [Function.comp_apply, relRow_false, List.map_map, Prod.mk.injEq, and_true]
          apply List.map_congr_left
          intro x _
          by_cases hx : k+1 < x
          · simp [hx, show k+c+1 < x+c by omega, Nat.add_right_comm]
          · simp [hx, show ¬ k+c+1 < x+c by omega]

private theorem fullcomp_preserves_prefix (q : Pat) (k : ℕ) :
    q.take k <+: fullcomp q (k+1) := by
  unfold fullcomp
  simp only [Nat.add_sub_cancel]
  split
  · exact List.take_prefix ..
  · unfold comp
    simp only [Nat.add_sub_cancel]
    split
    · exact List.take_prefix ..
    split
    · exact List.take_prefix ..
    · exact ((List.prefix_append ..).trans (List.prefix_append ..)).trans
        (List.prefix_append ..)

/-- A scheduled completion commutes with translation as long as its original prefix is
still present. Later rows can already have been completed. -/
theorem fullcomp_headerShift {c k : ℕ} {h p q : Pat} {r : Row × ℕ}
    (hh : h.length = c+1) (hroot : fromEnd (h.getD c ([],0)).1 3 = c)
    (hp : CompletionReady p) (hk : 0 < k) (hr : p[k]? = some r)
    (hsuit : suitable r.1 = true) (hq : p.take (k+1) <+: q) :
    fullcomp (headerShift c h q) (k+c+1) = headerShift c h (fullcomp q (k+1)) := by
  have hkn := (List.getElem?_eq_some_iff.mp hr).1
  have hlen : (p.take (k+1)).length = k+1 := by
    simp [Nat.min_eq_left (by omega : k+1 ≤ p.length)]
  obtain ⟨tail,rfl⟩ := hq
  let u := p.take (k+1)
  have hu : u.length = k+1 := hlen
  have hqget : (u ++ tail)[k]? = some r := by
    rw [List.getElem?_append_left (by omega : k < u.length)]
    change (p.take (k+1))[k]? = some r
    rw [List.getElem?_take, if_pos (by omega), hr]
  have hug : (headerShift c h (u ++ tail))[k+c]? = some (relRow c false r) := by
    rw [getElem?_headerShift hh hk, hqget, Option.map_some]
  have hfirst : u[0]? = some ([0,1,2],1) := by simp [u, hp.first]
  have ⟨hl,hx⟩ := (hp.row hr).2.2 hsuit
  have he := completionEntries_headerShift tail (tail.map (relRow c false)) hh hroot
    hfirst hl (show r.1.getD r.2 0 ≤ u.length by omega) (by
      intro j s hj hget
      change (p.take (k+1))[j]? = some s at hget
      rw [List.getElem?_take, if_pos (by omega)] at hget
      exact ⟨(hp.row hget).1, (hp.row hget).2.1⟩)
  have hne : u ≠ [] := by
    intro e
    simp [e] at hu
  rw [← headerShift_append hne] at he
  rcases r with ⟨s,l⟩
  change fullcomp (headerShift c h (u ++ tail)) (k+c+1) =
    headerShift c h (fullcomp (u ++ tail) (k+1))
  unfold fullcomp
  simp only [Nat.add_sub_cancel, hug, hqget]
  change comp (headerShift c h (u ++ tail)) (k+c+1)
      (completionEntries (headerShift c h (u ++ tail)) (relRow c false (s,l))) =
    headerShift c h (comp (u ++ tail) (k+1) (completionEntries (u ++ tail) (s,l)))
  rw [he]
  exact comp_headerShift hh hk hqget _

private def completionSchedule (p : Pat) : List ℕ :=
  (List.range p.length).reverse.filter (fun k => suitable (p.getD k ([],0)).1)

/-- The completion phase in `Raw.M`, with its descending schedule fixed before insertion. -/
def completeCopied (p : Pat) : Pat :=
  (completionSchedule p).foldl (fun q k => fullcomp q (k+1)) p

private theorem mem_completionSchedule {p : Pat} {k : ℕ} :
    k ∈ completionSchedule p ↔ k < p.length ∧ suitable (p.getD k ([],0)).1 = true := by
  simp [completionSchedule]

private theorem completionSchedule_headerShift {c : ℕ} {h p : Pat} (hh : h.length = c+1)
    (hp : CompletionReady p) :
    completionSchedule (headerShift c h p) =
      (completionSchedule p).map (· + c) ++ completionSchedule h := by
  let n := p.length-1
  have hnp : p.length = 1+n := by
    have := (List.getElem?_eq_some_iff.mp hp.first).1
    dsimp [n]
    omega
  have hht : (headerShift c h p).length = h.length+n := by simp [headerShift, n]
  have hsrc : List.range p.length = 0 :: List.range' 1 n := by
    rw [List.range_eq_range', hnp, Nat.add_comm 1 n, List.range'_succ]
  have hdst : List.range (headerShift c h p).length =
      List.range h.length ++ (List.range' 1 n).map (· + c) := by
    rw [List.range_eq_range', hht, List.range_eq_range', map_add_range',
      show 1+c = h.length by omega]
    simpa using (List.range'_append (s := 0) (m := h.length) (n := n) (step := 1)).symm
  have hz : suitable (p.getD 0 ([],0)).1 = false := by
    rw [List.getD_eq_getElem?_getD, hp.first]
    rfl
  simp only [completionSchedule, hsrc, hdst, List.reverse_cons, List.reverse_append,
    List.filter_append, List.filter_cons, hz, List.filter_nil, Bool.false_eq_true,
    if_false, List.append_nil, ← List.map_reverse, List.filter_map]
  congr 1
  · congr 1
    apply List.filter_congr
    intro k hk
    rw [List.mem_reverse, List.mem_range'] at hk
    have hk0 : 0 < k := by omega
    simp only [Function.comp_apply, List.getD_eq_getElem?_getD, getElem?_headerShift hh hk0]
    cases p[k]? with
    | none => rfl
    | some row => exact suitable_relRow c row
  · apply List.filter_congr
    intro k hk
    rw [List.mem_reverse, List.mem_range] at hk
    rw [headerShift, List.getD_append _ _ _ _ hk]

private theorem shifted_fold {c : ℕ} {h p q : Pat} (hh : h.length = c+1)
    (hroot : fromEnd (h.getD c ([],0)).1 3 = c) (hp : CompletionReady p)
    (ks : List ℕ) (hdesc : ks.Pairwise (fun a b => b < a))
    (hks : ∀ k ∈ ks, k ∈ completionSchedule p)
    (hpre : ∀ k ∈ ks, p.take (k+1) <+: q) :
    (ks.map (· + c)).foldl (fun acc k => fullcomp acc (k+1)) (headerShift c h q) =
      headerShift c h (ks.foldl (fun acc k => fullcomp acc (k+1)) q) := by
  induction ks generalizing q with
  | nil => rfl
  | cons k ks ih =>
    have hmem : k ∈ k :: ks := List.mem_cons_self ..
    obtain ⟨hk,hfit⟩ := mem_completionSchedule.mp (hks k hmem)
    have hk0 : 0 < k := by
      by_contra h0
      have e : k = 0 := by omega
      subst k
      simp [List.getD_eq_getElem?_getD, hp.first, suitable] at hfit
    have hr : p[k]? = some (p.getD k ([],0)) := by
      rw [List.getElem?_eq_getElem hk]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    simp only [List.map_cons, List.foldl_cons]
    rw [fullcomp_headerShift hh hroot hp hk0 hr hfit (hpre k hmem)]
    apply ih (List.pairwise_cons.mp hdesc).2 (fun j hj => hks j (List.mem_cons_of_mem _ hj))
    intro j hj
    have hjk := (List.pairwise_cons.mp hdesc).1 j hj
    have hpref : p.take (j+1) <+: q :=
      hpre j (List.mem_cons_of_mem _ hj)
    exact (List.prefix_take_iff.mpr ⟨hpref, by simp; omega⟩).trans (fullcomp_preserves_prefix q k)

private theorem header_fold_triv {h : Pat} (hs : Stable h) (tail : Pat) (ks : List ℕ)
    (hks : ∀ k ∈ ks, k ∈ completionSchedule h) :
    ks.foldl (fun acc k => fullcomp acc (k+1)) (h ++ tail) = h ++ tail := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨hk,hfit⟩ := mem_completionSchedule.mp (hks k (List.mem_cons_self ..))
    have hr : h[k]? = some (h.getD k ([],0)) := by
      rw [List.getElem?_eq_getElem hk]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]
    have hget : (h ++ tail)[k]? = some (h.getD k ([],0)) := by
      rw [List.getElem?_append_left hk, hr]
    rw [List.foldl_cons, fullcomp_triv hget (hs tail _ (List.mem_of_getElem? hr) hfit)]
    exact ih (fun j hj => hks j (List.mem_cons_of_mem _ hj))

/-- Completion after a copy commutes with translation. The stable header supplies the
substitute first-row pointer, and its own scheduled completions are trivial. -/
theorem completionFold_headerShift {c : ℕ} {h q : Pat} (hh : h.length = c+1)
    (hroot : fromEnd (h.getD c ([],0)).1 3 = c)
    (hStable : Stable h) (hq : CompletionReady q) :
    completeCopied (headerShift c h q) = headerShift c h (completeCopied q) := by
  unfold completeCopied
  rw [completionSchedule_headerShift hh hq, List.foldl_append]
  have hdesc : (completionSchedule q).Pairwise (fun a b => b < a) :=
    List.Pairwise.filter _ (List.pairwise_reverse.mpr List.pairwise_lt_range)
  rw [shifted_fold hh hroot hq _ hdesc (fun _ hk => hk) (fun k _ => List.take_prefix (k+1) q)]
  exact header_fold_triv hStable _ _ (fun _ hk => hk)

end LogicUnity.Lanes.AstraA6
