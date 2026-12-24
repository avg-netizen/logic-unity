import LogicUnity.CrossRepo.RoadCrossRootMainBenchForgetIff
import LogicUnity.CrossRepo.RoadCrossRootMainBenchLabName
import LogicUnity.CrossRepo.RoadCrossRootMainBenchSumRec

/-!
# Forgetting names, for one measure

Three raw levels over levels with decomposed patterns.

* `lab_refines`: `fin` refines `lab` (all patterns of the finite language) by the list `rfn`; this is `names_forgotten` in the present terms. The list is found by way of the minimal copies along ω.
* `allx`: the worlds, points and facts of `decomp` (order, sums, **all** maps x·ω^(ω^j)), but all finite sets of signed facts. `allx_refines`: `decomp` refines it by `refD`, which is the list `closings`.
  **This list is not found by way of minimal copies**: it contains the closures of all copies in a bounded set of tuples of names. That these are enough (`closing_below`) is the lemma that every copy can be
  pressed down to a bounded one, for every linear order of the indices.
* `sums` (`BenchSum`): order and sums only, one θ. `sums_refines`: `decomp` refines it too.

What passes:
* `allx_front`, `sums_front_all`: **the second score for `allx` in every world, and for `sums` along every well-order** (`sums_front`: along ω).
* `allx_minima`: in all worlds with infinite index orders the same references give the minimal copies.
What does not pass:
* `not_first_score`: `decomp` passes the whole test and refines `sums`, but there Least, Compare, Agree and Recover fail along all well-orders.
* `allx_recover`: Recover holds for `allx`. It does not come from `refD`, but from the fact that each of the two levels refines the other one *exactly*, by infinitely many references (`exact_down`, `exact_up`).
* `not_exact`: no finite list gives all copies of the pattern with one point as projections, for `lab` (`not_exhausted`).
-/

namespace LogicUnity.CrossRepo.MainBench
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainCoitPart hiding most generic
open LogicUnity.CrossRepo.MainMeasCalc (Nm ren nf nlt)
open LogicUnity.CrossRepo.MainMeasSum LogicUnity.CrossRepo.MainMeasPat LogicUnity.CrossRepo.MainMeasExp LogicUnity.CrossRepo.MainMeasFin
open LogicUnity.CrossRepo.MainMeasLab
open RoadCrossRoot.Comp Level

set_option autoImplicit false

universe u v w

/-! ### Closed patterns below a copy, along every order -/

theorem pull_in {I : Type v} {J : Type w} {σ : J → I} : ∀ L : Tm I, (∀ t ∈ L, ∀ i, t.1 = some i → ∃ j, σ j = i) → ∃ L' : Tm J, L'.map (ren σ) = L
  | [], _ => ⟨[], rfl⟩
  | (o, k) :: L, H => by
    obtain ⟨L', e⟩ := pull_in L fun t ht => H t (List.mem_cons_of_mem _ ht)
    cases o with
    | none => exact ⟨(none, k) :: L', by rw [List.map_cons, e]; rfl⟩
    | some i =>
      obtain ⟨j, rfl⟩ := H _ List.mem_cons_self i rfl
      exact ⟨(some j, k) :: L', by rw [List.map_cons, e]; rfl⟩

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- **Below each copy of D, along every linear order, lies the restriction of a copy of one of the patterns `closings D`.** -/
theorem closing_below (D : Dat) {I : Type v} [LinearOrder I] (x : Fin D.1 → (plus r h).Iter I) (hx : Cop r h (patx D) x) :
    ∃ Q ∈ closings D, ∃ (le : D.1 ≤ Q.1) (Z : Fin Q.1 → (plus r h).Iter I), Cop r h (patx Q) Z ∧ ∀ a, Z (Fin.castLE le a) ≤ x a := by
  classical
  choose L hL using fun a => all_named r h (x a)
  obtain rfl : (fun a => pt r h (L a)) = x := funext hL
  -- the finitely many seeds, as an order with m elements
  let A : Finset I := Finset.univ.biUnion fun a => ((L a).filterMap Prod.fst).toFinset
  let m := A.card
  let σ : Fin m → I := A.orderEmbOfFin rfl
  have hσ : StrictMono σ := (A.orderEmbOfFin rfl).strictMono
  have hv : StrictMono (Fin.val : Fin m → ℕ) := fun _ _ l => l
  have ex (a) : ∃ M : Tm (Fin m), M.map (ren σ) = L a := pull_in _ fun t ht i hi => by
    have : i ∈ A := Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, List.mem_toFinset.mpr (List.mem_filterMap.mpr ⟨t, ht, hi⟩)⟩
    have : i ∈ Set.range (A.orderEmbOfFin rfl) := by rw [Finset.range_orderEmbOfFin]; exact this
    exact this
  choose M hM using ex
  have hx : Cop r h (patx D) fun a => pt r h ((M a).map (ren σ)) := by simpa only [hM] using hx
  have hx := (cop_map r h r h hv M _).mpr ((cop_map r h r h hσ M _).mp hx)
  obtain ⟨v, hv1, hv2, hv3⟩ := cop_cnd r h D hx
  have lv : v.length = D.1 := (mem_words.mp hv1).1
  have low (a : ℕ) (ha : a < v.length) : pt r h v[a] ≤ pt r h ((M ⟨a, lv ▸ ha⟩).map (ren Fin.val)) := by
    have := hv3 ⟨a, lv ▸ ha⟩
    rwa [pts, nmA, List.getD_eq_getElem _ _ ha] at this
  -- the names in v use the first m seeds only
  have sd (K) (hK : K ∈ v) : ∀ t ∈ nrm K, ∀ i, t.1 = some i → i < m := by
    obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem hK
    refine (before_iff r h _ m).mp ?_
    rw [show pt r h (nrm v[a]) = pt r h v[a] from (pt_eq_iff r h _ _).mpr (nrm_idem _)]
    refine (low a ha).trans_lt ((before_iff r h _ m).mpr fun t ht i hi => ?_)
    obtain ⟨⟨_ | j, l⟩, -, rfl⟩ := List.mem_map.mp ht
    · exact absurd hi (by simp [ren])
    · rw [← Option.some.inj hi]; exact j.2
  have sd' (K) (hK : K ∈ clo v) : ∀ t ∈ nrm K, ∀ i, t.1 = some i → i < m := by
    rcases mem_clo.mp hK with hK | ⟨K₀, hK₀, K', e⟩ | ⟨K₀, hK₀, t, ht, l, l', e, rfl⟩
    · exact sd K hK
    · rw [nrm_end e]; exact fun t ht => sd K₀ hK₀ t (by rw [e]; exact List.mem_append_right _ ht)
    · rw [nrm_beg ht e]
      intro t' ht' i hi
      rw [List.mem_singleton.mp ht'] at hi
      exact sd K₀ hK₀ t ht i hi
  choose W hW using fun a : Fin (clo v).length => pull (m := m) (nrm (clo v)[a]) (sd' _ (List.getElem_mem _))
  have eW : (fun a => pt r h ((W a).map (ren Fin.val))) = ptl r h (clo v) := funext fun a => by
    rw [hW]; exact (pt_eq_iff r h _ _).mpr (nrm_idem _)
  have cW := (cop_map r h r h hσ W _).mpr ((cop_map r h r h hv W _).mp ((iff_of_eq (congrArg (Cop r h (patx (tyN (bdN D) v))) eW)).mpr (tyN_full r h (bdN D) v).2))
  have le : D.1 ≤ (clo v).length := by rw [← lv]; simp [clo]
  refine ⟨tyN (bdN D) v, List.mem_map_of_mem (List.mem_filter.mpr ⟨hv1, decide_eq_true hv2⟩), le, _, cW, fun a => ?_⟩
  have ha : a.1 < v.length := a.2.trans_eq lv.symm
  change _ ≤ pt r h (L a)
  rw [← hM a, ← not_lt]
  refine (lt_ren r h r h hσ _ _).not.mpr ((lt_ren r h r h hv _ _).not.mp (not_lt.mpr ?_))
  refine le_trans (le_of_eq ((congrFun eW (Fin.castLE le a)).trans ?_)) (low a.1 ha)
  change pt r h ((clo v)[a.1]'_) = _
  congr 1
  rw [List.getElem_of_eq (show clo v = v ++ _ from rfl), List.getElem_append_left ha]
end

/-! ### The program -/

/-- The elements of a list that lie in a decidable set of codes. -/
def packed {α : Type} [Primcodable α] {P : α → Prop} [DecidablePred P] (hP : PrimrecPred P) (l : List α) : List {a // P a} :=
  letI := Primcodable.subtype hP
  l.filterMap fun a => Encodable.decode (α := {a // P a}) (Encodable.encode a)

theorem packed_primrec {α : Type} [Primcodable α] {P : α → Prop} [DecidablePred P] (hP : PrimrecPred P) :
    letI := Primcodable.subtype hP
    Primrec (packed hP) := by
  let _ := Primcodable.subtype hP
  exact Primrec.listFilterMap Primrec.id (Primrec.decode.comp (Primrec.encode.comp Primrec.snd)).to₂

theorem mem_packed {α : Type} [Primcodable α] {P : α → Prop} [DecidablePred P] (hP : PrimrecPred P) {l : List α} (hl : ∀ a ∈ l, P a) (b : {a // P a}) : b ∈ packed hP l ↔ b.1 ∈ l := by
  let _ := Primcodable.subtype hP
  have e (b : {a // P a}) : Encodable.decode (α := {a // P a}) (Encodable.encode b.1) = some b := Encodable.encodek b
  constructor
  · intro h
    obtain ⟨a, ha, k⟩ := List.mem_filterMap.mp h
    have := (e ⟨a, hl a ha⟩).symm.trans k
    rw [← Option.some.inj this]; exact ha
  · exact fun h => List.mem_filterMap.mpr ⟨b.1, h, e b⟩

/-- The references for D: the patterns `closings D`; the points of D are their first points. -/
def refD (D : Dat) : List (DPat × List ℕ) := (packed isFull_primrec (closings D)).map fun Q => (Q, List.range D.1)

theorem refD_primrec : Primrec refD :=
  Primrec.list_map ((packed_primrec isFull_primrec).comp closings_primrec) (Primrec.snd.pair (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)))

theorem closings_full {D Q : Dat} (hQ : Q ∈ closings D) : IsFull Q :=
  (isFull_iff Q).mpr ((closings_spec isRegular_aleph_one.{0} aleph0_lt_aleph_one.{0} D).1 Q hQ).1

theorem mem_refD {D : Dat} {q : DPat × List ℕ} : q ∈ refD D ↔ q.1.1 ∈ closings D ∧ q.2 = List.range D.1 := by
  constructor
  · intro h
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp h
    exact ⟨(mem_packed _ (fun _ => closings_full) Q).mp hQ, rfl⟩
  · rintro ⟨h, e⟩
    exact List.mem_map.mpr ⟨q.1, (mem_packed _ (fun _ => closings_full) q.1).mpr h, Prod.ext rfl e.symm⟩

/-! ### All patterns, with all maps -/

set_option linter.checkUnivs false in
/-- **All finite sets of signed facts** about order, sums and all maps x ↦ x·ω^(ω^j). -/
noncomputable def allx : Level.{max (u+1) (v+1), max (u+1) v} where
  Pat := Dat
  size D := D.1
  size_comp := Computable.fst
  World := Iterate.{u, v}
  Pt w := (plus w.reg w.unc).Iter w.I
  Copy D w x := Cop w.reg w.unc (patx D) x
  Emb w w' g := ∃ σ : w.I → w'.I, StrictMono σ ∧ ∀ L, g (pt w.reg w.unc L) = pt w'.reg w'.unc (L.map (ren σ))

/-- The first places. -/
theorem proj_range {X : Type u} {n m : ℕ} (le : m ≤ n) (c : Fin n → X) (d : Fin m → X) : Proj id (List.range m) c d ↔ c ∘ Fin.castLE le = d := by
  constructor
  · refine fun h => funext fun a => ?_
    obtain ⟨i, e, k⟩ := h.2 a
    rw [List.getElem?_range a.2] at e
    obtain rfl : Fin.castLE le a = i := Fin.ext (Option.some.inj e)
    exact k
  · rintro rfl
    exact ⟨List.length_range, fun a => ⟨Fin.castLE le a, List.getElem?_range a.2, rfl⟩⟩

theorem fits_range {n m : ℕ} (le : m ≤ n) : Fits (List.range m) n m := ⟨List.length_range, fun _ hi => (List.mem_range.mp hi).trans_le le⟩

theorem refD_size {D : Dat} {q : DPat × List ℕ} (hq : q ∈ refD D) : D.1 ≤ q.1.1.1 :=
  ((closings_spec isRegular_aleph_one.{0} aleph0_lt_aleph_one.{0} D).1 _ (mem_refD.mp hq).1).2.2.1

theorem refD_sound {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {D : Dat} {q : DPat × List ℕ} (hq : q ∈ refD D) {c : Fin q.1.1.1 → (plus r h).Iter I}
    {d : Fin D.1 → (plus r h).Iter I} (hc : Cop r h (patx q.1.1) c) (k : Proj id q.2 c d) : Cop r h (patx D) d := by
  obtain ⟨le, sub⟩ := ((closings_spec isRegular_aleph_one.{0} aleph0_lt_aleph_one.{0} D).1 _ (mem_refD.mp hq).1).2.2
  rw [(mem_refD.mp hq).2] at k
  obtain rfl := (proj_range le c d).mp k
  exact fun f hf => (fholds_map r h (Fin.castLE le) c f.1).symm.trans (hc _ (sub f hf))

theorem refD_exhaust {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] {D : Dat} {d : Fin D.1 → (plus r h).Iter I} (hd : Cop r h (patx D) d) :
    ∃ q ∈ refD D, ∃ (c : Fin q.1.1.1 → (plus r h).Iter I) (d' : Fin D.1 → (plus r h).Iter I), Cop r h (patx q.1.1) c ∧ Proj id q.2 c d' ∧ d' ≤ d := by
  obtain ⟨Q, hQ, le, Z, hZ, l⟩ := closing_below r h D d hd
  exact ⟨(⟨Q, closings_full hQ⟩, List.range D.1), mem_refD.mpr ⟨hQ, rfl⟩, Z, _, hZ, (proj_range le Z _).mpr rfl, l⟩

/-- **`decomp` refines `allx` in every world, by one program.** -/
theorem allx_refines (w : Iterate.{u, v}) : Refines (N := decomp) (R := allx) refD w w (RelEmbedding.refl _) :=
  ⟨fun _ _ hq => by rw [(mem_refD.mp hq).2]; exact fits_range (refD_size hq), fun _ _ hq _ _ hc k => refD_sound w.reg w.unc hq hc k, fun _ _ hd => refD_exhaust w.reg w.unc hd⟩

/-- **The second score for all patterns with all maps, in every world.** -/
theorem allx_front (w : Iterate.{u, v}) : allx.Front w := (allx_refines w).front_passes refD_primrec.to_comp decomp_passes

/-- In all worlds with infinite index orders the same references give the minimal copies. -/
theorem allx_minima (w w' : Iterate.{u, v}) [Infinite w.I] [Infinite w'.I] {D : Dat} {q : DPat × List ℕ} (hq : q ∈ refD D) {c c' d d'} (hc : decomp.LeastCopy q.1 w c)
    (hc' : decomp.LeastCopy q.1 w' c') (hd : Proj id q.2 c d) (hd' : Proj id q.2 c' d') : Minimal (allx.Copy D w) d ↔ Minimal (allx.Copy D w') d' :=
  (allx_refines w).agree_minimal (allx_refines w') (decomp_passes.2.2.2.1 w w') (decomp_passes.2.1 w) (decomp_passes.2.1 w') (fun q _ => decomp_occurs_eq w w' q.1) hq hc hc' hd hd'

/-! ### Recovery: exact references, both ways -/

/-- Every copy of any pattern is a projection of a copy of a decomposed one; the pattern depends on the copy. -/
theorem exact_down (w w' : Iterate.{u, v}) : Level.Exact decomp allx (w := w) (v := w') (w' := w) (v' := w') id id := by
  intro D d hd
  choose L hL using fun a => all_named w.reg w.unc (d a)
  let v := List.ofFn L
  have le : D.1 ≤ (clo v).length := by simp [clo, v, show allx.size D = D.1 from rfl]
  have e : ptl w.reg w.unc (clo v) ∘ Fin.castLE le = d := funext fun a => by
    rw [← hL a]
    change pt w.reg w.unc ((clo v)[a.1]'_) = _
    congr 1
    rw [List.getElem_of_eq (show clo v = v ++ _ from rfl), List.getElem_append_left (by rw [List.length_ofFn]; exact a.2)]
    simp [v]
  refine ⟨tyP w.reg w.unc (bdN D) v, List.range D.1, ptl w.reg w.unc (clo v), (cop_ty w.reg w.unc w.reg w.unc _).mpr fun _ _ => Iff.rfl, (proj_range le _ _).mpr e, fits_range le, fun c' d' hc k => ?_⟩
  obtain rfl := (proj_range le c' d').mp k
  have al := (cop_ty w.reg w.unc w'.reg w'.unc c').mp hc
  intro f hf
  refine (fholds_map w'.reg w'.unc (Fin.castLE le) c' f.1).symm.trans ((al _ (in_map _ (within_bdN D f hf))).symm.trans ?_)
  refine (fholds_map w.reg w.unc (Fin.castLE le) _ f.1).trans ?_
  rw [e]; exact hd f hf

theorem exact_up (w w' : Iterate.{u, v}) : Level.Exact allx decomp (w := w) (v := w') (w' := w) (v' := w') id id := fun D d hd =>
  ⟨D.1, List.range D.1.1, d, hd, (proj_range le_rfl _ _).mpr rfl, fits_range le_rfl, fun c' d' hc k => by obtain rfl := (proj_range le_rfl c' d').mp k; exact hc⟩

/-- **Recovery passes to all patterns.** -/
theorem allx_recover (w w' : Iterate.{u, v}) : allx.Recover w w' :=
  (Recover.iff_exact (N := decomp) (R := allx) (w := w) (v := w') (w' := w) (v' := w') (Equiv.refl _) (Equiv.refl _) (exact_down w w') (exact_up w w') fun _ => Iff.rfl).mp (decomp_recover w w')

/-! ### Order and sums only -/

/-- The fact of kind `min k 3`: codes of `pat` as codes of `patx`. -/
def lowD (D : Dat) : Dat := (D.1, D.2.map fun f => ((min f.1.1 3, f.1.2), f.2))

theorem lowD_primrec : Primrec lowD :=
  Primrec.fst.pair (Primrec.list_map Primrec.snd (((Primrec.nat_min.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) (Primrec.const 3)).pair
    (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))).pair (Primrec.snd.comp Primrec.snd)))

theorem factx_low {n : ℕ} (c : Cd) (hc : In n c) : factx (min c.1 3, c.2) hc = .base (fact c hc) := by
  obtain ⟨k, a, b, d⟩ := c
  rw [factx, if_pos (show min k 3 < 4 by omega)]
  congr 1
  simp only [fact]
  rcases Nat.lt_or_ge k 3 with l | l
  · simp only [min_eq_left l.le]
  · simp only [min_eq_right l]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]

theorem low_copy {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {I : Type v} [LinearOrder I] (D : Dat) (x : Fin D.1 → (plus r h).Iter I) :
    Cop r h (patx (lowD D)) x ↔ Copy r h (pat D) x := by
  constructor
  · intro H g hg
    obtain ⟨f, hf, hc, rfl⟩ := mem_pat.mp hg
    have := H (factx (min f.1.1 3, f.1.2) hc, f.2) (mem_patx.mpr ⟨_, List.mem_map_of_mem hf, hc, rfl⟩)
    rwa [factx_low] at this
  · intro H g hg
    obtain ⟨f', hf', hc, rfl⟩ := mem_patx.mp hg
    obtain ⟨f, hf, rfl⟩ := List.mem_map.mp hf'
    have := H _ (mem_pat.mpr ⟨f, hf, hc, rfl⟩)
    rwa [show factx (min f.1.1 3, f.1.2) hc = _ from factx_low f.1 hc]

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- **`decomp` refines the level with order and sums, along every well-order.** -/
theorem sums_refines (w : Idx) [wf : WellFoundedLT w.I] :
    Refines (N := decomp.{u, 0}) (R := sums r h) (fun D => refD (lowD D)) ⟨θ, r, h, w.I⟩ w (RelEmbedding.refl (α := (plus r h).Iter w.I) (· ≤ ·)) := by
  refine ⟨fun D q hq => ?_, fun D q hq c d hc k => (low_copy r h D d).mp (refD_sound r h hq hc k), fun D d hd => refD_exhaust r h (D := lowD D) ((low_copy r h D d).mpr hd)⟩
  rw [(mem_refD.mp hq).2]; exact fits_range (refD_size hq)

/-- **The second score for order and sums, along every well-order.** -/
theorem sums_front_all (w : Idx) [WellFoundedLT w.I] : (sums r h).Front w :=
  (sums_refines r h w).front_passes (refD_primrec.comp lowD_primrec).to_comp decomp_passes

/-- **What does not pass.** The level above passes the whole test and refines the level below by a program, along every well-order; below, Least, Compare, Agree and Recover all fail. -/
theorem not_first_score : (decomp.{u, 0}).Passes ∧ (Computable fun D => refD (lowD D)) ∧ ∀ (w : Idx) [WellFoundedLT w.I],
    Refines (N := decomp.{u, 0}) (R := sums r h) (fun D => refD (lowD D)) ⟨θ, r, h, w.I⟩ w (RelEmbedding.refl (α := (plus r h).Iter w.I) (· ≤ ·)) ∧ (sums r h).Occ w ∧ (sums r h).Front w ∧
      ¬ (sums r h).Least w ∧ ¬ (sums r h).Compare w ∧ ¬ (sums r h).Agree w w ∧ ¬ (sums r h).Recover w w :=
  ⟨decomp_passes, (refD_primrec.comp lowD_primrec).to_comp, fun w _ => ⟨sums_refines r h w, (sums_front_all r h w).occ, sums_front_all r h w, sums_not_least r h w, sums_not_compare r h w,
    sums_not_agree r h w w, sums_not_recover_self r h w⟩⟩
end

/-! ### The level `lab` -/

/-- The references of `names_forgotten`: the points of D are the points 1, …, n. -/
def refL (D : Dat) : List (FinPat × List ℕ) := (packed good_primrec (rfn D)).map fun Q => (Q, (List.range D.1).map Nat.succ)

theorem refL_primrec : Primrec refL :=
  Primrec.list_map ((packed_primrec good_primrec).comp rfn_primrec) (Primrec.snd.pair (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) (Primrec.succ.comp Primrec.snd)))

theorem proj_succ {X : Type u} {D E : Dat} (l : D.1 + 1 ≤ E.1) (c : Fin E.1 → X) (d : Fin D.1 → X) : Proj id ((List.range D.1).map Nat.succ) c d ↔ c ∘ pl l = d := by
  have g (a : Fin D.1) : ((List.range D.1).map Nat.succ)[a.1]? = some (pl l a).1 := by rw [List.getElem?_map, List.getElem?_range a.2]; rfl
  constructor
  · refine fun h => funext fun a => ?_
    obtain ⟨i, e, k⟩ := h.2 a
    obtain rfl : pl l a = i := Fin.ext (Option.some.inj ((g a).symm.trans e))
    exact k
  · rintro rfl
    exact ⟨by simp, fun a => ⟨pl l a, g a, rfl⟩⟩

/-- **`fin` refines `lab`**, from `names_forgotten` and `exhaust_iff`. -/
theorem lab_refines (w : Iterate.{u, v}) : Refines (N := fin) (R := lab) refL w w (RelEmbedding.refl _) := by
  have mem {D : Dat} {q : FinPat × List ℕ} (hq : q ∈ refL D) : q.1.1 ∈ rfn D ∧ q.2 = (List.range D.1).map Nat.succ := by
    obtain ⟨Q, hQ, rfl⟩ := List.mem_map.mp hq
    exact ⟨(mem_packed _ (fun E hE => ((names_forgotten.{u, v} D).1 E hE).1) Q).mp hQ, rfl⟩
  refine (Refines.exhaust_iff (lab_front w).below (fun D q hq => ?_) fun D q hq c d hc k => ?_).mpr fun D d m => ?_
  · rw [(mem hq).2]
    refine ⟨by simp [lab], fun i hi => ?_⟩
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hi
    exact (Nat.succ_le_succ (List.mem_range.mp hj)).trans ((names_forgotten.{u, v} D).1 _ (mem hq).1).2
  · have l := ((names_forgotten.{u, v} D).1 _ (mem hq).1).2
    rw [(mem hq).2] at k
    obtain rfl := (proj_succ l c d).mp k
    exact ((names_forgotten D).2 w).1 _ (mem hq).1 l c hc
  · obtain ⟨E, hE, l, X, hX, rfl⟩ := (((names_forgotten D).2 w).2 d).mp m
    exact ⟨(⟨E, ((names_forgotten.{u, v} D).1 E hE).1⟩, _), List.mem_map_of_mem ((mem_packed good_primrec (fun E hE => ((names_forgotten.{u, v} D).1 E hE).1) _).mpr hE), X, hX.1, (proj_succ l X _).mpr rfl⟩

/-- **Exhausting all copies would be too much**: no finite list of references to `fin` gives all copies of the pattern with one point as projections. -/
theorem not_exact (w : Iterate.{u, v}) (l : List (FinPat × List ℕ)) : ∃ d, lab.Copy (1, []) w d ∧ ∀ q ∈ l, ∀ c, fin.Copy q.1 w c → ¬ Proj id q.2 c d := by
  let R : List (Σ E : FinPat, Fin E.1.1) := l.filterMap fun q => (q.2[0]?).bind fun i => if h : i < q.1.1.1 then some ⟨q.1, i, h⟩ else none
  obtain ⟨p, hp, H⟩ := not_exhausted w R
  refine ⟨fun _ => p, hp, fun q hq c hc k => ?_⟩
  obtain ⟨i, e, k⟩ := k.2 ⟨0, Nat.one_pos⟩
  exact H ⟨q.1, i⟩ (List.mem_filterMap.mpr ⟨q, hq, by rw [show q.2[0]? = some i.1 from e]; exact dif_pos i.2⟩) c hc k

end LogicUnity.CrossRepo.MainBench
