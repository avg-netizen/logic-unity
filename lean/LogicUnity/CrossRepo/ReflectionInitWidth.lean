import LogicUnity.CrossRepo.ReflectionInitPrefix

/-! Completion cannot introduce the exact seven-row Named.init prefix.
An insertion starting at row 5 either gives the wrong next step
or introduces a new name which no later retained row may read. -/

namespace LogicUnity.CrossRepo.ReflectionCompletion.InitWidth
open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open RawBLPWellFormed RawOrderedCopy RawCallOrder RawMacroLeaves RawTransientClosure
open LogicUnity.TrackA Relation

theorem comp_middle {r : Row × ℕ} (i : ℕ) (T : Row) {j : ℕ} (hj : j < T.length) :
    (compBlock r i T)[j]? =
      some (completedCore r (T.take (j+1)) ++ List.range' (i+1) (j+1), r.2+j+1) := by
  unfold compBlock
  rw [List.getElem?_append_left (by simpa using hj), List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hj), List.getElem_range]
  rfl

theorem init_first_written {k l : ℕ} {n : Row} (hk : k < Named.init.length)
    (eq : Named.init[k]? = some (n,l)) (even : n.length = 2*l) (large : 3 ≤ l) :
    k = 4 ∧ l = 3 := by
  have sz : Named.init.length = 7 := by decide
  have h : k < 7 := by simpa [sz] using hk
  interval_cases k <;> simp [Named.init, Named.prefix4, Named.fourth, base, nodeRow] at eq
  all_goals (obtain ⟨rfl, rfl⟩ := eq; simp at even large ⊢)

theorem fullcomp_prefix_back {P : Pat} (v : Valid P) {k : ℕ} (hk : k < P.length)
    (suit : suitable P[k].1 = true) (pre : Named.init <+: fullcomp P (k+1)) :
    Named.init <+: P := by
  classical
  have ilen : Named.init.length = 7 := by decide
  have lp : (P.take k).length = k := by simp [List.length_take, hk.le]
  by_cases high : 7 ≤ k
  · have pp := (fullcomp_post v hk suit).2.1
    exact (List.prefix_of_prefix_length_le pre pp (by simpa [ilen, lp] using high)).trans
      (List.take_prefix ..)
  let r := P[k]
  let Ts := inserted P (gapLo r) (gapHi r)
  let T := Ts.insertionSort (· ≤ ·)
  have er : P[k]? = some r := List.getElem?_eq_getElem hk
  have row : RowAt (k+1) r := v.rows k hk
  have defn : fullcomp P (k+1) = comp P (k+1) Ts := by
    unfold fullcomp
    rw [Nat.add_sub_cancel, er]
    rfl
  by_cases empty : T.length = 0
  · have same : fullcomp P (k+1) = P := by
      rw [defn]; unfold comp
      exact if_pos empty
    simpa [same] using pre
  have bound : gapHi r ≤ P.length := by have := (gap_bounds row suit).2.1; omega
  obtain ⟨ord, gap⟩ := inserted_sort v (lo := gapLo r) bound
  have u0 : 0 < T.length := by omega
  have shape : fullcomp P (k+1) = (P.take k ++ compBlock r (k+1) T) ++
      (P.drop (k+1)).map (laterRow (k+1) T.length) := by
    rw [defn]
    unfold comp
    rw [if_neg empty, Nat.add_sub_cancel, er]
    simp only [compBlock, completedCore, List.append_assoc]
    rfl
  have lenC := comp_block_length r (k+1) T
  have atMid {j : ℕ} (hj : j < T.length) :
      (fullcomp P (k+1))[k+j]? = (compBlock r (k+1) T)[j]? := by
    rw [shape, List.getElem?_append_left (by simp only [List.length_append, lp, lenC]; omega),
      List.getElem?_append_right (by omega), lp]
    simp
  have atPre {j : ℕ} (hj : j < Named.init.length) :
      (fullcomp P (k+1))[j]? = Named.init[j]? :=
    (List.prefix_iff_getElem?.mp pre j hj).trans (List.getElem?_eq_getElem hj).symm
  have e0 : Named.init[k]? = some (completedCore r (T.take (0+1)) ++
      List.range' (k+1+1) (0+1), r.2+0+1) := by
    simpa only [Nat.add_zero] using
      (atPre (j := k) (by rw [ilen]; omega)).symm.trans
        ((atMid (j := 0) u0).trans (comp_middle (k+1) T u0))
  have ordT : Increasing T := ord
  have gapT : ∀ x ∈ T, gapLo r < x ∧ x < gapHi r := gap
  have coreLen := (core_order row suit (T := T.take 1) ordT.take
    (fun x hx => gapT x ((List.take_sublist ..).subset hx))).2.2
  have eLen : (completedCore r (T.take (0+1)) ++ List.range' (k+1+1) (0+1)).length =
      2*(r.2+0+1) := by
    simp only [List.length_append, List.length_range', Nat.zero_add, Nat.add_zero, coreLen]
    simp [List.length_take, show 1 ≤ T.length by omega]
    omega
  have large : 3 ≤ r.2 + 0 + 1 := by have := (suitable_size row suit).2; omega
  obtain ⟨ik, step⟩ := init_first_written (by rw [ilen]; omega) e0 eLen large
  have u1 : T.length = 1 := by
    by_contra hn
    have u2 : 1 < T.length := by omega
    have e1 := (atPre (j := k+1) (by rw [ilen]; omega)).symm.trans
      ((atMid u2).trans (comp_middle (k+1) T u2))
    rw [ik] at e1
    have eps : Named.init[4+1]? = some ([0,1,2,3,5,6,7],3) := rfl
    rw [eps] at e1
    have clash := congrArg Prod.snd (Option.some.inj e1)
    simp at clash
    omega
  have bodyLen : (P.take k ++ compBlock r (k+1) T).length = 6 := by
    rw [List.length_append, lp, lenC, u1, ik]
  have e2 := atPre (j := 6) (by decide)
  have last : Named.init[6]? = some ([0,1,2,3,5,6,7,8],3) := rfl
  rw [shape, List.getElem?_append_right (by rw [bodyLen]), bodyLen, Nat.sub_self,
    List.getElem?_map, ik, u1, last] at e2
  cases h : (P.drop (4+1))[0]? with
  | none => simp [h] at e2
  | some t =>
    simp only [h, Option.map_some, Option.some.injEq] at e2
    have p : 6 ∈ (laterRow (4+1) 1 t).1 := by rw [e2]; simp
    obtain ⟨n, _, en⟩ := List.mem_map.mp p
    unfold bump at en
    split at en <;> omega

theorem init_early_width {k : ℕ} (hk : k < 6) :
    (Named.init[k]'(by exact hk.trans_le (by decide))).1.length < 8 := by
  interval_cases k <;> simp [Named.init, Named.prefix4, Named.fourth, base, nodeRow]

/-- Copying cannot create the first width-eight row of this prefix. Every
copied row preserves the width of a row in the retained input prefix. -/
theorem copied_prefix_back {P Q : Pat} (v : Valid P) (go : copied P = some Q)
    (pre : Named.init <+: Q) : Named.init <+: P.dropLast := by
  classical
  have plen : 2 < P.length := by
    have := v.base_len
    by_contra! e
    have h : P.length = 2 := by omega
    simp [copied, h] at go
  unfold copied at go
  rw [if_neg (by omega)] at go
  have last := List.getLast?_eq_getElem? (l := P)
  have idx : P.length - 1 < P.length := by omega
  rw [last, List.getElem?_eq_getElem idx] at go
  let t := P[P.length-1]
  have tag : RowAt P.length t := by
    simpa only [Nat.sub_add_cancel (show 1 ≤ P.length by omega)] using v.rows (P.length-1) idx
  have cut := cuts tag
  change (if t.1.length < t.2+2 ∨ cutLo t < 1 then none else
    (optMap (remap t) (spanRows P t)).map (P.dropLast ++ ·)) = some Q at go
  split at go
  · contradiction
  rename_i ok
  have pos : 0 < cutLo t := by omega
  obtain ⟨C, mapE, e⟩ := Option.map_eq_some_iff.mp go
  subst Q
  have ilen : Named.init.length = 7 := by decide
  have lp := List.length_dropLast (xs := P)
  by_cases enough : 7 ≤ P.dropLast.length
  · exact List.prefix_of_prefix_length_le pre (List.prefix_append ..) (by simpa [ilen] using enough)
  have hQ : 6 < (P.dropLast ++ C).length := by have := pre.length_le; omega
  have tail : P.dropLast.length ≤ 6 := by omega
  have hc : 6-P.dropLast.length < C.length := by simp only [List.length_append] at hQ; omega
  let j := 6-P.dropLast.length
  have wC : C[j].1.length = 8 := by
    have e₇ := pre.getElem (i := 6) (by decide)
    rw [List.getElem_append_right tail] at e₇
    exact congrArg (fun r : Row × ℕ => r.1.length) e₇.symm
  have rel := optMap_rel _ mapE
  have hs : j < (spanRows P t).length := rel.length_eq.symm ▸ hc
  obtain ⟨inP, eSpan⟩ := span_get j hs
  let a := cutLo t-1+j
  have la : a < P.dropLast.length := by
    dsimp [a]
    rw [span_length pos cut.2] at hs
    omega
  have ea := rel.get hs hc
  change remap t (spanRows P t)[j] = some C[j] at ea
  rw [eSpan] at ea
  have rem : remap t P[a] = some C[j] := ea
  obtain ⟨s, aps, es⟩ := Option.map_eq_some_iff.mp rem
  have oldWidth : P[a].1.length = 8 := by
    have eq := ap_length aps
    have eq' := congrArg (fun r : Row × ℕ => r.1.length) es
    exact eq.trans (eq'.trans wC)
  have ha : a < 6 := by omega
  have eP := pre.getElem (i := a) (by omega)
  rw [List.getElem_append_left la, List.getElem_dropLast] at eP
  have nWidth := init_early_width ha
  rw [eP, oldWidth] at nWidth
  omega

theorem complete_prefix_back {Q P : Pat} (v : Valid P) :
    ∀ is : List ℕ, is.Pairwise (· > ·) →
      (∀ k ∈ is, ∃ h : k < P.length, ∃ g : k < Q.length, P[k] = Q[k] ∧ suitable Q[k].1 = true) →
      Named.init <+: is.foldl (fun X k => fullcomp X (k+1)) P → Named.init <+: P := by
  intro is
  induction is generalizing P with
  | nil => exact fun _ _ h => h
  | cons k K ih =>
    intro ord items pre
    obtain ⟨hk,hq,same,suit⟩ := items k (List.mem_cons_self ..)
    have good : suitable P[k].1 = true := by rwa [same]
    obtain ⟨new,keep,len⟩ := fullcomp_post v hk good
    apply fullcomp_prefix_back v hk good
    apply ih new (List.pairwise_cons.mp ord).2 _ pre
    intro j hj
    obtain ⟨jp,jq,eq,fit⟩ := items j (List.mem_cons_of_mem _ hj)
    have earlier := (List.pairwise_cons.mp ord).1 j hj
    have jl : j < (P.take k).length := by rw [List.length_take]; omega
    have eq' := keep.getElem jl
    rw [List.getElem_take] at eq'
    exact ⟨jp.trans_le len, jq, eq'.symm.trans eq, fit⟩

theorem M_prefix_back {P Q : Pat} (v : Valid P) (run : M P = some Q)
    (pre : Named.init <+: Q) : Named.init <+: P.dropLast := by
  unfold M at run
  obtain ⟨C, cp, rfl⟩ := Option.map_eq_some_iff.mp run
  apply copied_prefix_back v cp
  apply complete_prefix_back (Q := C) (copied_valid v cp) _
    (List.Pairwise.sublist (List.filter_sublist ..) List.pairwise_lt_range.reverse) _ pre
  intro k hk
  have mem := List.mem_filter.mp hk
  have bound := List.mem_range.mp (List.mem_reverse.mp mem.1)
  exact ⟨bound,bound,rfl,by simpa only [List.getD_eq_getElem _ _ bound] using mem.2⟩

theorem eiter_prefix_back {a : ℕ} (pos : 0 < a) :
    ∀ m {P Q : Pat}, Valid P → a ≤ P.length → Eiter a m P = some Q →
      Named.init <+: Q → Named.init <+: P
  | 0, _, _, _, _, run, h => by cases run; exact h
  | m+1, P, Q, v, le, run, h => by
    obtain ⟨U, e, vu, lu⟩ := estep_total v pos le
    have go : Eiter a m U = some Q := by simpa [Eiter, e] using run
    have iu := eiter_prefix_back pos m vu (by omega) go h
    have ex : Valid (P ++ [expansionTag a P.length]) := valid_snoc v (expansionTag_at le)
    have back := copied_prefix_back ex e iu
    simpa using back

theorem call_prefix_back {P Q : Pat} (v : Valid P) (step : StepR rawStep Q P)
    (pre : Named.init <+: Q) : Named.init <+: P := by
  obtain ⟨m,hm⟩ := step
  cases c : Raw.case P with
  | zero => exact (step_zero c hm).elim
  | del => exact (step_del c hm ▸ pre).trans (List.dropLast_prefix ..)
  | successor => exact (step_succ c hm ▸ pre).trans (List.dropLast_prefix ..)
  | M =>
    have run : M P = some Q :=
      (show m = 0 ∧ M P = some Q by simpa [rawStep, c] using hm).2
    exact (M_prefix_back v run pre).trans (List.dropLast_prefix ..)
  | limit =>
    obtain ⟨Y,a,rfl,pa,le⟩ := limit_node v c
    have got : E (Y ++ [nodeRow a (Y.length+1)]) (m+1) = some Q := by
      simpa [rawStep,c] using hm
    rw [show nodeRow a (Y.length+1) = ([0,1,2,a,Y.length+1,Y.length+2],3) by
      simp [nodeRow, show a ≠ 0 by omega, Nat.add_assoc], E_concat] at got
    change Eiter a (m+1) Y = some Q at got
    have vy : Valid Y := by simpa using v.dropLast (by have := v.base_len; simp at this ⊢; omega)
    exact (eiter_prefix_back (by omega) _ vy le got pre).trans (List.prefix_append ..)

theorem reachable_prefix_back {P Q : Pat} (v : Valid P) (path : ReflTransGen (StepR rawStep) Q P)
    (pre : Named.init <+: Q) : Named.init <+: P := by
  induction path with
  | refl => exact pre
  | tail _ edge ih =>
    have w := call_prefix_back v edge (ih (raw_call_valid v (Classical.choose_spec edge)))
    exact w

/-- A call from a valid pattern, or passage to an ordinary prefix. -/
def CallOrPrefix (Q P : Pat) : Prop := (Valid P ∧ StepR rawStep Q P) ∨ Q <+: P

theorem call_or_prefix_back {P Q : Pat} (h : ReflTransGen CallOrPrefix Q P)
    (pre : Named.init <+: Q) : Named.init <+: P := by
  induction h with
  | refl => exact pre
  | tail _ e ih =>
    rcases e with ⟨v,step⟩ | sub
    · exact call_prefix_back v step ih
    · exact ih.trans sub

/-- The obstruction is stronger than lack of an affine chart at the target:
the full Named.init prefix is outside the closure of all affine seeds
under interleaved valid calls and prefix cuts. -/
theorem no_affine_ancestor {P Q : Pat} {n : ℕ → ℕ} (mono : StrictMono n)
    (rows : ∀ r ∈ P, ReflectionOrbitIndex.Affine n r)
    (path : ReflTransGen CallOrPrefix Q P) (pre : Named.init <+: Q) : False := by
  have p := call_or_prefix_back path pre
  exact ReflectionOrbitIndex.not_init_affine mono (fun r hr => rows r (p.sublist.subset hr))

end LogicUnity.CrossRepo.ReflectionCompletion.InitWidth

#print axioms LogicUnity.CrossRepo.ReflectionCompletion.InitWidth.fullcomp_prefix_back

#print axioms LogicUnity.CrossRepo.ReflectionCompletion.InitWidth.reachable_prefix_back

#print axioms LogicUnity.CrossRepo.ReflectionCompletion.InitWidth.no_affine_ancestor
