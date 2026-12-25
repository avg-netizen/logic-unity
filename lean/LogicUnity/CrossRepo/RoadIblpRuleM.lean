import LogicUnity.CrossRepo.RoadIblpOrder

/-! Rule M of raw tapes is `callM`; settled tapes stay settled. -/
namespace LogicUnity.CrossRepo.RoadIblpRuleM

open Finset RoadIblpRows RoadIblpDiagram RoadIblpMarks RoadIblpNative RoadIblpScan RoadIblpFacts RoadIblpWays
  RoadIblpRungs RoadIblpCover RoadIblpCopy RoadIblpCall RoadIblpLimit RoadIblpRank RoadIblpD RoadIblpRaw RoadIblpOrder
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy

theorem chain_between {P : Pat} (v : Valid P) (lo : ℕ) : ∀ f x, x ≤ f → x ≤ P.length → lo < x →
    ∃ c, chainXs P lo f x = x :: c ∧ c ≠ [] ∧ c.dropLast.toFinset = between (dg P) lo f x := by
  intro f
  induction f with
  | zero => intro x a _ b; omega
  | succ f ih =>
    intro x a b l
    have e : Row.father (row (dg P) x) = predecessor P x := by
      have h : x - 1 < P.length := by omega
      have R := v.rows (x - 1) h
      have := row_dg h; rw [show x - 1 + 1 = x by omega] at this
      rw [this, ent_father R]; unfold predecessor; rw [List.getD_eq_getElem _ _ h]
    have c0 : chainXs P lo (f + 1) x = x :: chainXs P lo f (predecessor P x) := by
      rw [chainXs, if_pos l]; rfl
    refine ⟨_, c0, chain_nonempty P lo f (predecessor P x), ?_⟩
    simp only [between]
    rw [e]
    have pl := predecessor_lt v (by omega) b
    by_cases h : predecessor P x ≤ lo
    · rw [if_pos h]
      have : chainXs P lo f (predecessor P x) = [predecessor P x] := by
        cases f with
        | zero => rfl
        | succ f => rw [chainXs, if_neg (by omega)]
      rw [this]; rfl
    · rw [if_neg h]
      obtain ⟨c, h1, h2, h3⟩ := ih (predecessor P x) (by omega) (by omega) (by omega)
      rw [h1, List.dropLast_cons_of_ne_nil h2, List.toFinset_cons, h3]

theorem suit_native {P : Pat} (v : Valid P) {k : ℕ} (h : k < P.length) (s : suitable P[k].1 = true) :
    ((inserted P (gapLo P[k]) (gapHi P[k])).insertionSort (· ≤ ·)).toFinset = nativeT (dg P) (ent P[k]) := by
  have R := v.rows k h
  have sz := suitable_size R s
  have c := ent_card R
  have ep := ent_pivot R
  have el := ent_lim R
  have e1 : fromEnd P[k].1 (P[k].2 + 2) = gapLo P[k] := by unfold fromEnd gapLo; congr 1; omega
  have e2 : fromEnd P[k].1 (P[k].2 + 1) = gapHi P[k] := by unfold fromEnd gapHi; congr 1; omega
  rw [e1] at ep; rw [e2] at el
  have gb := gap_bounds R s
  have two : 2 ≤ P[k].2 := by omega
  unfold nativeT native
  rw [if_pos (by rw [c]; change _ = 2 * P[k].2; omega), if_neg (by rw [c]; change ¬(P[k].2 = 1 ∨ 2 * P[k].2 < _); omega), ep, el]
  obtain ⟨d, h1, _, h3⟩ := chain_between v (gapLo P[k]) (gapHi P[k]) (gapHi P[k]) le_rfl (by have := gb.2.1; omega) gb.1
  rw [← h3, ← List.toFinset_eq_of_perm _ _ (List.perm_insertionSort (· ≤ ·) _).symm]
  unfold inserted; rw [h1]; rfl

theorem not_suit {P : Pat} (v : Valid P) {k : ℕ} (h : k < P.length) (s : ¬ suitable P[k].1 = true) :
    nativeT (dg P) (ent P[k]) = ∅ := by
  have R := v.rows k h
  have c := ent_card R
  have n3 := R.nontrivial
  unfold nativeT
  split
  · next e =>
    rw [c] at e
    have e : P[k].1.length - 1 = 2 * P[k].2 := e
    refine if_pos (.inl ?_)
    change P[k].2 = 1
    by_contra q
    apply s
    unfold suitable
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    omega
  · rfl

theorem inc_place {S : List ℕ} (o : Increasing S) {m : ℕ} (h : m < S.length) :
    (S.toFinset.filter (· < S[m])).card = m := by
  have ord := List.pairwise_iff_getElem.mp o
  have : S.toFinset.filter (· < S[m]) = (S.take m).toFinset := by
    ext x; simp only [mem_filter, List.mem_toFinset, List.mem_iff_getElem, List.length_take, List.getElem_take]
    constructor
    · rintro ⟨⟨j, hj, rfl⟩, l⟩
      refine ⟨j, ?_, rfl⟩
      by_contra b
      rcases Nat.eq_or_lt_of_le (show m ≤ j by omega) with e | q
      · subst e; omega
      · have := ord m j h hj q; omega
    · rintro ⟨j, hj, rfl⟩; exact ⟨⟨j, by omega, rfl⟩, ord j m (by omega) h (by omega)⟩
  rw [this, List.toFinset_card_of_nodup, List.length_take]
  · omega
  · exact (o.imp fun h => ne_of_lt h).sublist (List.take_sublist _ _)

theorem inc_lowest {S : List ℕ} (o : Increasing S) (i : ℕ) : lowest S.toFinset i = (S.take i).toFinset := by
  ext x; simp only [lowest, mem_filter, List.mem_toFinset]
  constructor
  · rintro ⟨hx, l⟩
    obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hx
    rw [inc_place o hm] at l
    exact List.mem_iff_getElem.mpr ⟨m, by rw [List.length_take]; omega, List.getElem_take⟩
  · intro hx
    obtain ⟨m, hm, e⟩ := List.getElem_of_mem hx
    rw [List.length_take] at hm
    rw [List.getElem_take] at e
    subst e
    exact ⟨List.getElem_mem _, by rw [inc_place o]; omega⟩

theorem ent_later (i u : ℕ) (r : Raw.Row × ℕ) : ent (laterRow i u r) = raise i u (ent r) := by
  unfold ent laterRow raise
  simp only [← List.map_dropLast, image_empty]
  congr 1
  ext x; simp only [List.mem_toFinset, List.mem_map, mem_image]; rfl

theorem ent_block {i : ℕ} {r : Raw.Row × ℕ} (R : RowAt i r) (s : suitable r.1 = true) {S : List ℕ} (o : Increasing S) :
    (compBlock r i S).map ent = fam i (ent r) S.toFinset := by
  have sz := suitable_size R s
  have c := ent_card R
  have cS : S.toFinset.card = S.length := List.toFinset_card_of_nodup (o.imp fun h => ne_of_lt h)
  have med : ¬ (ent r).pts.card < 2 * (ent r).step := by rw [c]; change ¬ _ < 2 * r.2; omega
  have core : ∀ (U : List ℕ) (a : ℕ), (completedCore r U ++ List.range' (i + 1) (a + 1)).dropLast.toFinset =
      (ent r).pts ∪ U.toFinset ∪ Ioc i (i + a) := by
    intro U a
    have e : List.range' (i + 1) (a + 1) = List.range' (i + 1) a ++ [i + 1 + a] := by
      rw [List.range'_concat]; simp
    rw [e, ← List.append_assoc, List.dropLast_concat]
    unfold completedCore ent
    have d : r.1.dropLast = r.1.take r.2 ++ (r.1.drop r.2).dropLast := by
      conv_lhs => rw [← List.take_append_drop r.2 r.1]
      rw [List.dropLast_append_of_ne_nil]
      intro k; have := congrArg List.length k; simp at this; omega
    rw [d]
    ext x
    simp only [List.toFinset_append, mem_union, List.mem_toFinset, List.mem_range'_1, mem_Ioc]
    constructor
    · rintro (((a | a) | a) | a)
      · exact .inl (.inl (.inl a))
      · exact .inl (.inr a)
      · exact .inl (.inl (.inr a))
      · exact .inr (by omega)
    · rintro (((a | a) | a) | a)
      · exact .inl (.inl (.inl a))
      · exact .inl (.inr a)
      · exact .inl (.inl (.inr a))
      · exact .inr (by omega)
  have full : ent (completedCore r S ++ List.range' (i + 1) (S.length + 1), r.2 + S.length) =
      ⟨(member i (ent r) S.toFinset S.length).pts, (member i (ent r) S.toFinset S.length).step, ∅⟩ := by
    change (⟨_, _, ∅⟩ : DRow) = _
    rw [core]
    simp only [member, cS, med, false_and, if_false, or_true, if_true]
    rw [lowest_all _ (by omega)]; rfl
  unfold fam family strip
  by_cases z : S = []
  · subst z
    rw [if_pos (by simp)]
    have : compBlock r i [] = [(completedCore r [] ++ List.range' (i + 1) (([] : List ℕ).length + 1), r.2 + ([] : List ℕ).length)] := by
      simp [compBlock]
    rw [this, List.map_singleton, full, List.map_singleton]
    have : member i (ent r) ([] : List ℕ).toFinset ([] : List ℕ).length = ent r := member_empty i (ent r)
    rw [this]
  · rw [if_neg (by simpa using z), cS, List.range_succ, List.map_append, List.map_append]
    unfold compBlock
    rw [List.map_append, List.map_singleton, List.map_singleton, List.map_singleton, full, List.map_map, List.map_map]
    congr 1
    refine List.map_congr_left fun k hk => ?_
    have hk := List.mem_range.mp hk
    change (⟨_, _, ∅⟩ : DRow) = _
    rw [core]
    simp only [Function.comp, member, cS, med, false_and, if_false, false_or, if_neg (show ¬ k = S.length by omega)]
    rw [inc_lowest o]
    congr 1
    change r.2 + k + 1 = r.2 + 1 + k; omega

theorem raise_zero (N : ℕ) (r : DRow) : raise N 0 r = r := by
  rw [raise_eq]; exact mapR_id (fun x _ => by simp) (fun x _ => by simp)

theorem fill_none {X : Diagram} (m : ∀ v, (row X v).marks = ∅) {k : ℕ} (h : k < X.length) (e : nativeT X (row X (k + 1)) = ∅) :
    fill X (k + 1) = X := by
  unfold fill
  rw [e]
  have f : fam (k + 1) (row X (k + 1)) ∅ = [row X (k + 1)] := by
    unfold fam family strip; rw [if_pos rfl, List.map_singleton, strip_none (m _)]
  have g : (X.drop (k + 1)).map (raise (k + 1) (∅ : Finset ℕ).card) = X.drop (k + 1) := by
    conv_rhs => rw [← List.map_id (X.drop (k + 1))]
    exact List.map_congr_left fun r _ => raise_zero _ r
  rw [f, g]
  have : row X (k + 1) = X[k] := by unfold row; exact List.getD_eq_getElem _ _ h
  rw [this, Nat.add_sub_cancel, List.append_assoc, List.singleton_append, ← List.drop_eq_getElem_cons h, List.take_append_drop]

theorem dg_marks (P : Pat) (v : ℕ) : (row (dg P) v).marks = ∅ := by
  refine marks_fine (fun w a b => ?_) v
  rw [dg_length] at b
  have := row_dg (P := P) (i := w - 1) (by omega)
  rw [show w - 1 + 1 = w by omega] at this
  rw [this]; rfl

theorem fullcomp_dg {P : Pat} (v : Valid P) {k : ℕ} (h : k < P.length) (s : suitable P[k].1 = true) :
    dg (fullcomp P (k + 1)) = fill (dg P) (k + 1) := by
  have R := v.rows k h
  have nt := suit_native v h s
  have srt := inserted_sort v (lo := gapLo P[k]) (hi := gapHi P[k]) (by have := (gap_bounds R s).2.1; omega)
  have defn : fullcomp P (k + 1) = comp P (k + 1) (inserted P (gapLo P[k]) (gapHi P[k])) := by
    unfold fullcomp
    rw [Nat.add_sub_cancel, List.getElem?_eq_getElem h]
    rfl
  set S := (inserted P (gapLo P[k]) (gapHi P[k])).insertionSort (· ≤ ·) with hS
  rw [defn]
  have cS : S.toFinset.card = S.length := List.toFinset_card_of_nodup (srt.1.imp fun h => ne_of_lt h)
  by_cases z : S.length = 0
  · have e : comp P (k + 1) (inserted P (gapLo P[k]) (gapHi P[k])) = P := by unfold comp; rw [if_pos z]
    rw [e]
    refine (fill_none (dg_marks P) (by rw [dg_length]; exact h) ?_).symm
    rw [row_dg h, ← nt, List.length_eq_zero_iff.mp z]; rfl
  · have e : comp P (k + 1) (inserted P (gapLo P[k]) (gapHi P[k])) =
        (P.take k ++ compBlock P[k] (k + 1) S) ++ (P.drop (k + 1)).map (laterRow (k + 1) S.length) := by
      unfold comp
      rw [if_neg z, Nat.add_sub_cancel, List.getElem?_eq_getElem h]
      simp only [compBlock, completedCore, List.append_assoc]
      rfl
    rw [e]
    unfold fill
    rw [row_dg h, ← nt, cS]
    simp only [dg, List.map_append, List.map_take, List.map_drop, Nat.add_sub_cancel]
    rw [ent_block R s srt.1]
    congr 1
    simp only [List.map_map, List.map_drop]
    congr 1
    exact List.map_congr_left fun r _ => ent_later _ _ r

/-! ### The fold -/

def stepM (k : ℕ) (acc : Pat) : Pat := if suitable (acc.getD k ([], 0)).1 = true then fullcomp acc (k + 1) else acc

theorem fold_dg : ∀ (S A : Pat), Valid (A ++ S) →
    Valid ((List.range' A.length S.length).foldr (fun k acc => if suitable ((A ++ S).getD k ([], 0)).1 = true then fullcomp acc (k + 1) else acc) (A ++ S)) ∧
    A <+: ((List.range' A.length S.length).foldr (fun k acc => if suitable ((A ++ S).getD k ([], 0)).1 = true then fullcomp acc (k + 1) else acc) (A ++ S)) ∧
    dg ((List.range' A.length S.length).foldr (fun k acc => if suitable ((A ++ S).getD k ([], 0)).1 = true then fullcomp acc (k + 1) else acc) (A ++ S)) = Fd (dg S) (dg A) := by
  intro S
  induction S with
  | nil => intro A v; simp only [List.length_nil, List.range'_zero, List.foldr_nil]; exact ⟨v, List.prefix_append _ _, by simp [dg, Fd]⟩
  | cons r S ih =>
    intro A v
    have e0 : A ++ r :: S = (A ++ [r]) ++ S := by simp
    have := ih (A ++ [r]) (by rwa [← e0])
    rw [← e0] at this
    rw [List.length_cons, List.range'_succ, List.foldr_cons]
    rw [show (A ++ [r]).length = A.length + 1 by simp] at this
    set Z := (List.range' (A.length + 1) S.length).foldr (fun k acc => if suitable ((A ++ r :: S).getD k ([], 0)).1 = true then fullcomp acc (k + 1) else acc) (A ++ r :: S) with hZ
    obtain ⟨vZ, pZ, dZ⟩ := this
    have hk : A.length < Z.length := by have := pZ.length_le; simp at this; omega
    have zr : Z[A.length] = r := by
      have := pZ.getElem (i := A.length) (by simp)
      exact this.symm.trans (by simp)
    have ar : (A ++ r :: S).getD A.length ([], 0) = r := by simp
    have dr : dg (r :: S) = ent r :: dg S := rfl
    have da : dg (A ++ [r]) = dg A ++ [ent r] := by simp [dg]
    rw [ar]
    have FdE : Fd (dg (r :: S)) (dg A) = fill (dg Z) (A.length + 1) := by
      rw [dr, Fd, ← da, ← dZ, dg_length]
    rw [FdE]
    by_cases s : suitable r.1 = true
    · rw [if_pos s]
      have s' : suitable Z[A.length].1 = true := by rw [zr]; exact s
      have post := fullcomp_post vZ hk s'
      refine ⟨post.1, ?_, fullcomp_dg vZ hk s'⟩
      have : Z.take A.length = A := by
        have := (List.prefix_append A [r]).trans pZ
        exact (List.prefix_iff_eq_take.mp this).symm
      have q := post.2.1; rw [this] at q; exact q
    · rw [if_neg s]
      refine ⟨vZ, (List.prefix_append A [r]).trans pZ, ?_⟩
      refine (fill_none (dg_marks Z) (by rw [dg_length]; exact hk) ?_).symm
      rw [row_dg hk]
      exact not_suit vZ hk (by rw [zr]; exact s)

/-! ### Settled tapes -/

/-- (a): no old row is left to complete -/
def Settled (X : Diagram) : Prop := ∀ v, 0 < v → v ≤ X.length → nativeT X (row X v) = ∅

theorem first_none {r : DRow} (f : Fine r 1) (X : Diagram) : nativeT X r = ∅ := by
  have sub : r.pts ⊆ {0, 1} := fun x hx => by
    have := f.shape.top.2 x hx; simp only [mem_insert, mem_singleton]; omega
  have c2 : r.pts.card ≤ 2 := (card_le_card sub).trans (by rw [card_pair (by omega)])
  unfold nativeT; split
  · refine if_pos (.inl ?_); have := f.shape.pos; omega
  · rfl

/-- a row is completed by looking at the rows before it only -/
theorem native_prefix {A Z : Diagram} (tA : Tape A) (p : A <+: Z) {r : DRow} (f : Fine r (A.length + 1)) : nativeT Z r = nativeT A r := by
  by_cases ne : A = []
  · subst ne; rw [first_none f, first_none f]
  · exact steady_nativeT p ne (fun v a b => (tA.fine v a b).shape.top) f.shape.top f.shape.pos

theorem tape_prefix {A Z : Diagram} (t : Tape Z) (p : A <+: Z) : Tape A := by
  obtain ⟨B, rfl⟩ := p
  have key : ∀ v, 0 < v → v ≤ A.length → Fine (row A v) v ∧ (row A v).marks = ∅ := fun v a b => by
    rw [← row_append_left (Y := B) a b]; exact ⟨t.fine v a (by rw [List.length_append]; omega), t.marks v⟩
  exact ⟨fun v a b => (key v a b).1, marks_fine fun v a b => (key v a b).2⟩

theorem Fd_skip (S : Diagram) : ∀ (L A : Diagram), Tape (A ++ L) → Rows ((A ++ L).length + 1) S → Settled (A ++ L) →
    Fd (L ++ S) A = Fd S (A ++ L) := by
  intro L
  induction L with
  | nil => intro A _ _ _; simp
  | cons r L ih =>
    intro A t hS st
    have e : A ++ r :: L = (A ++ [r]) ++ L := by simp
    have h := ih (A ++ [r]) (by rwa [← e]) (by rwa [← e]) (by rwa [← e])
    rw [List.cons_append, Fd, h, ← e, Fd_eq S _ (by simp) t hS]
    have tA : Tape A := tape_prefix t (List.prefix_append _ _)
    have rN : ∀ B, row (A ++ r :: L ++ B) (A.length + 1) = r := fun B => by
      have := row_append_right (X := A) (Y := r :: L ++ B) 0
      rw [← List.append_assoc] at this; exact this
    have rN0 : row (A ++ r :: L) (A.length + 1) = r := by have := rN []; rwa [List.append_nil] at this
    have fr : Fine r (A.length + 1) := by
      have := t.fine (A.length + 1) (by omega) (by simp); rwa [rN0] at this
    have z := st (A.length + 1) (by omega) (by simp)
    rw [rN0, native_prefix tA (List.prefix_append _ _) fr] at z
    refine fill_none (fun v => ?_) (by simp) ?_
    · have g := grow S.length S rfl _ t hS
      exact g.1.marks v
    · rw [rN, native_prefix tA (by rw [List.append_assoc]; exact List.prefix_append _ _) fr, z]
where
  /-- the scan makes tapes -/
  grow : ∀ (n : ℕ) (S : List DRow), S.length = n → ∀ A : Diagram, Tape A → Rows (A.length + 1) S →
      Tape (A ++ Gw n A S) ∧ (Settled A → Settled (A ++ Gw n A S)) := by
    intro n
    induction n with
    | zero => intro S _ A t _; simp only [Gw, List.append_nil]; exact ⟨t, id⟩
    | succ n ih =>
      intro S hS A t hR
      obtain _ | ⟨r, S⟩ := S
      · simp at hS
      obtain ⟨m, f⟩ := hR.head
      have t' := tape_grow t f
      simp only [Gw]
      rw [← List.append_assoc]
      set T := nativeT A r with hT
      have := ih (S.map (raise (A.length + 1) T.card)) (by simpa using hS) _ t' (by
        rw [List.length_append, fam_length, show A.length + (T.card + 1) + 1 = A.length + 1 + T.card + 1 by omega]
        exact Rows.raise hR.tail)
      refine ⟨this.1, fun st => this.2 fun v a b => ?_⟩
      -- one family is settled
      have tt : Tops A := fun v a b => (t.fine v a b).shape.top
      have tt' : Tops (A ++ fam (A.length + 1) r T) := fun v a b => (t'.fine v a b).shape.top
      by_cases o : v ≤ A.length
      · rw [row_append_left a o]
        have fv := t.fine v a o
        have tk : Tape (A.take (v - 1)) := tape_prefix t (List.take_prefix _ _)
        have lk : (A.take (v - 1)).length + 1 = v := by rw [List.length_take]; omega
        rw [← lk] at fv
        have q := st v a o
        rw [show row A v = row A ((A.take (v - 1)).length + 1) by rw [lk]] at q ⊢
        rw [native_prefix tk (List.take_prefix _ _) fv] at q
        rw [native_prefix tk ((List.take_prefix _ _).trans (List.prefix_append _ _)) fv, q]
      · rw [List.length_append, fam_length] at b
        obtain ⟨j, rfl, hj⟩ : ∃ j, v = A.length + 1 + j ∧ j ≤ T.card := ⟨v - (A.length + 1), by omega, by omega⟩
        rw [row_fam hj]
        by_cases z : T = ∅
        · have j0 : j = 0 := by rw [z] at hj; simpa using hj
          subst j0
          rw [z, member_empty, strip_none m, native_prefix t (List.prefix_append _ _) f]; exact z
        have med : r.pts.card = 2 * r.step := by by_contra k; exact z (if_neg k)
        have two : 2 ≤ r.step := by
          by_contra k
          have one : r.step = 1 := by have := f.shape.pos; omega
          exact z ((if_pos med).trans (if_pos (.inl one)))
        have en : T = native A r := if_pos med
        have mem := mem_native tt f.shape two le_rfl
        rw [← en] at mem
        have s : Site (A.length + 1) r T (Row.pivot r) (Row.lim r) :=
          ⟨f.shape.top, two, by omega, f.shape.pivot, f.shape.lim, fun x hx => ⟨((mem x).mp hx).1, ((mem x).mp hx).2.1⟩⟩
        have cm := s.card_member hj
        by_cases last : j = T.card
        swap
        · refine if_neg ?_
          rw [if_pos ⟨med, last⟩] at cm
          change ¬ (member (A.length + 1) r T j).pts.card = 2 * (member (A.length + 1) r T j).step; omega
        obtain ⟨t0, ht⟩ := s.exists_pivot hj
        have ep := s.pivotEq hj ht
        have nx := s.member_next hj ht (.inl ⟨last, rfl⟩)
        have el : Row.lim (member (A.length + 1) r T j) = Row.lim r := nth_eq nx.1 nx.2
        have fj := t'.fine (A.length + 1 + j) (by omega) (by rw [List.length_append, fam_length]; omega)
        rw [row_fam hj] at fj
        rw [eq_empty_iff_forall_notMem]
        intro y hy
        have ln := f.shape.lim_lt two
        have pl := f.shape.pivot_lim
        have hy : y ∈ native (A ++ fam (A.length + 1) r T) ⟨(member (A.length + 1) r T j).pts, (member (A.length + 1) r T j).step, ∅⟩ := by
          unfold nativeT at hy; split at hy
          · exact hy
          · exact absurd hy (notMem_empty _)
        have two' : 2 ≤ (member (A.length + 1) r T j).step := by
          change 2 ≤ (if _ then r.step else r.step + 1) + j
          split
          · exact two.trans (Nat.le_add_right _ _)
          · exact (two.trans (Nat.le_succ _)).trans (Nat.le_add_right _ _)
        have q := (mem_native tt' fj.shape two' (by rw [List.length_append, fam_length]; omega) y).mp hy
        have e1 : Row.pivot (⟨(member (A.length + 1) r T j).pts, (member (A.length + 1) r T j).step, ∅⟩ : DRow) = t0 := ep
        have e2 : Row.lim (⟨(member (A.length + 1) r T j).pts, (member (A.length + 1) r T j).step, ∅⟩ : DRow) = Row.lim r := el
        rw [e1, e2] at q
        have pt : Row.pivot r ≤ t0 := by
          rcases ht with ⟨_, e⟩ | ⟨_, _, h, _⟩
          · omega
          · exact (s.mid t0 h).1.le
        have yT := (mem y).mpr ⟨by omega, q.2.1, q.2.2.restrict tt (by omega)⟩
        have h2 : (T.filter (· < y)).card < T.card := by
          refine card_lt_card ⟨filter_subset _ _, fun k => ?_⟩
          have := k yT; rw [mem_filter] at this; omega
        rcases ht with ⟨e0, _⟩ | ⟨i, ei, mt, pl'⟩
        · omega
        · have h1 := place_lt mt q.1; omega

theorem strip_tape {A : Diagram} (t : Tape A) : strip A = A := by
  unfold strip
  conv_rhs => rw [← List.map_id A]
  refine List.map_congr_left fun r hr => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
  have := t.marks (i + 1)
  unfold row at this
  rw [List.getD_eq_getElem _ _ (by simpa using hi)] at this
  exact strip_none this

theorem between_strip (X : Diagram) (stop : ℕ) : ∀ f x, between (strip X) stop f x = between X stop f x := by
  intro f
  induction f with
  | zero => intro x; rfl
  | succ f ih =>
    intro x
    simp only [between]
    rw [row_strip, ih]; rfl

theorem nativeT_strip (X : Diagram) (r : DRow) : nativeT (strip X) r = nativeT X r := by
  unfold nativeT native; rw [between_strip]

/-- the scan of a tape, without marks -/
theorem scan_Gw : ∀ (n : ℕ) (S : List DRow), S.length = n → ∀ (A : Diagram) (book : List (Finset ℕ)),
    (∀ r ∈ S, r.marks = ∅) → strip (scanG nativeT n A book S) = strip A ++ Gw n (strip A) S := by
  intro n
  induction n with
  | zero => intro S _ A book _; simp [scanG, Gw]
  | succ n ih =>
    intro S hS A book m
    obtain _ | ⟨r, S⟩ := S
    · simp at hS
    have mr := m r (by simp)
    have la : (strip A).length = A.length := by simp [strip]
    simp only [scanG, Gw]
    rw [markC_none mr, nativeT_strip, la, ih _ (by simpa using hS)]
    · have : strip (A ++ family (A.length + 1) r (nativeT A r)) = strip A ++ fam (A.length + 1) r (nativeT A r) := by
        unfold fam strip; rw [List.map_append]
      rw [this, List.append_assoc]
    · intro q hq
      obtain ⟨q', h', rfl⟩ := List.mem_map.mp hq
      change q'.marks.image _ = ∅
      rw [m q' (by simp [h'])]; rfl

theorem settled_prefix {A Z : Diagram} (t : Tape Z) (p : A <+: Z) (st : Settled Z) : Settled A := by
  intro v a b
  have tA := tape_prefix t p
  have tk : Tape (A.take (v - 1)) := tape_prefix tA (List.take_prefix _ _)
  have lk : (A.take (v - 1)).length + 1 = v := by rw [List.length_take]; omega
  have fv := tA.fine v a b
  have q := st v a (b.trans p.length_le)
  have e : row Z v = row A v := by obtain ⟨B, rfl⟩ := p; exact row_append_left a b
  rw [e] at q
  rw [← lk] at fv
  rw [show row A v = row A ((A.take (v - 1)).length + 1) by rw [lk]] at q ⊢
  rw [native_prefix tk ((List.take_prefix _ _).trans p) fv] at q
  rw [native_prefix tk (List.take_prefix _ _) fv, q]

theorem rows_of {L S : Diagram} (t : Tape (L ++ S)) : Rows (L.length + 1) S := fun k hk => by
  have e : row (L ++ S) (L.length + 1 + k) = src_ S k := row_append_right k
  rw [← e]
  exact ⟨t.marks _, t.fine _ (by omega) (by rw [List.length_append]; omega)⟩

theorem slim_copied {P C : Pat} (s : Slim P) (size : 2 < P.length) (h : copied P = some C) : Slim C := by
  have L : P.length - 1 < P.length := by omega
  unfold copied at h
  rw [if_neg (by omega), List.getLast?_eq_getElem?, List.getElem?_eq_getElem L] at h
  set t := P[P.length - 1] with ht
  change (if t.1.length < t.2 + 2 ∨ cutLo t < 1 then none else
    (optMap (remap t) (spanRows P t)).map (P.dropLast ++ ·)) = some C at h
  split at h
  · contradiction
  obtain ⟨E, hE, rfl⟩ := Option.map_eq_some_iff.mp h
  have rel := optMap_rel _ hE
  intro r hr
  rcases List.mem_append.mp hr with k | k
  · exact s r (List.mem_of_mem_dropLast k)
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem k
    have hj' : j < (spanRows P t).length := by rw [rel.length_eq]; exact hj
    have g := rel.get hj' hj
    simp only [List.get_eq_getElem] at g
    have mem : (spanRows P t)[j] ∈ P := List.mem_of_mem_drop (List.mem_of_mem_take (List.getElem_mem hj'))
    have q := s _ mem
    unfold remap at g
    obtain ⟨u, hu, e⟩ := Option.map_eq_some_iff.mp g
    unfold ap at hu
    split at hu
    · contradiction
    have len := (optMap_rel _ hu).length_eq
    rw [← e]; simp only; rw [← len]; exact q

/-- **Rule M of raw tapes.** -/
theorem M_dg {P Q : Pat} (v : Valid P) (sl : Slim P) (size : 2 < P.length) (st : Settled (dg P)) (h : M P = some Q) :
    Copyable (dg P) ∧ dg Q = callM (dg P) ∧ Tape (dg Q) ∧ Settled (dg Q) := by
  unfold M at h
  obtain ⟨C, hC, hQ⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨cp, eC⟩ := copied_dg v size hC
  have vC := copied_valid v hC
  have tC := dg_tape vC (slim_copied sl size hC)
  have tP := dg_tape v sl
  refine ⟨cp, ?_⟩
  set L := (dg P).dropLast with hL
  set src := (bareCopy (dg P) (span (dg P))).drop ((dg P).length - 1) with hsrc
  have split' : L ++ src = dg C := by rw [eC]; exact bareCopy_split _ _
  rw [← split'] at tC
  have lP := dg_length P
  have neL : L ≠ [] := by
    intro k; have := congrArg List.length k; rw [hL, List.length_dropLast, List.length_nil] at this; omega
  have tL := tape_prefix tC (List.prefix_append _ _)
  have sL := settled_prefix tP (List.dropLast_prefix _) st
  have rS := rows_of tC
  have f := fold_dg C [] (by simpa using vC)
  have e : (List.range' ([] : Pat).length C.length).foldr (fun k acc => if suitable (([] ++ C).getD k ([], 0)).1 = true then fullcomp acc (k + 1) else acc) ([] ++ C) = Q := by
    rw [← hQ, ← List.filter_reverse.symm, List.foldl_reverse, List.foldr_filter, List.range_eq_range']; rfl
  rw [e] at f
  have d : dg Q = L ++ Gw src.length L src := by
    rw [f.2.2, ← split']
    have := Fd_skip src L [] tL rS sL
    change Fd (L ++ src) [] = _
    rw [this, List.nil_append]; exact Fd_eq src L neL tL rS
  have ls : src.length = span (dg P) := by
    have sC := (tP.fine _ (by omega) le_rfl).shape
    have h1 : Row.pivot (last (dg P)) < Row.lim (last (dg P)) := sC.pivot_lim
    have h2 : Row.lim (last (dg P)) ≤ (dg P).length := sC.top.2 _ sC.lim.1
    rw [hsrc, List.length_drop, bare_length (by unfold span; omega) cp.pos]; omega
  have g := Fd_skip.grow src.length src rfl L tL rS
  refine ⟨?_, d ▸ g.1, d ▸ g.2 sL⟩
  unfold callM
  rw [scan_Gw _ src ls, strip_tape tL, d, ls]
  intro r hr
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hr
  have := (rS j hj).1
  unfold src_ at this; rwa [List.getD_eq_getElem _ _ hj] at this

end LogicUnity.CrossRepo.RoadIblpRuleM
