import LogicUnity.CrossRepo.SubtleReflection

/-! Reflection from type inclusion.

`SubtleReflection.refl_of_homog` proves the reflection clause of a chart list from
regressive homogeneity.  The proof uses one consequence only: every finite
configuration realized over the upper half `zs.drop l` of the list, with parameters
below `zs[0]`, is also realized over the lower half `zs.take (zs.length - l)`.  Here
that consequence is the hypothesis, for an arbitrary increasing list `zs`, chart or
not.  This is what a completion request needs, because its new lists contain request
points that are not chart points.

The top `c` may be lowered below the last entry `d`, as long as it stays above the
last entry of the lower half. -/

namespace LogicUnity.CrossRepo.SubtleCompletion

open LogicUnity.CrossRepo.SubtleReflection

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Every configuration over `b` with parameters below `x₀` is one over `a`. -/
def Incl (x₀ : Ω) (b a : List Ω) : Prop :=
  ∀ p n, (∀ x ∈ p, x < x₀) → (p, n) ∈ types b → (p, n) ∈ types a

/-- **Type inclusion gives reflection.** -/
theorem refl_of_incl {zs : List Ω} {l : ℕ} (lp : 0 < l)
    (fit : l < zs.length) {c d : Ω} (top : zs.getLast? = some d) (cd : c ≤ d)
    (cap : zs[zs.length - l - 1]'(by omega) < c)
    (incl : Incl (zs[0]'(by omega)) (zs.drop l) (zs.take (zs.length - l))) :
    Refl (Below c) zs.dropLast c l := by
  classical
  intro F lt
  set r := zs.length - l with hr
  have rp : 0 < r := by omega
  let A := zs.take r
  let B := zs.drop l
  have lenA : A.length = r := by simp [A]; omega
  have lenB : B.length = r := by simp [B, hr]
  have zero : 0 < zs.length := by omega
  have topB : B.getLast? = some d := by
    rw [← top, List.getLast?_drop, if_neg (by omega)]
  let Y := F.sort (· ≤ ·)
  have incY : Y.Pairwise (· < ·) := (F.sortedLT_sort).pairwise
  have memY (x : Ω) : x ∈ Y ↔ x ∈ F := Finset.mem_sort _
  let x₀ := zs[0]
  let y (j : ℕ) : Ω := Y.getD j x₀
  have yget (j : ℕ) (hj : j < Y.length) : y j = Y[j] := List.getD_eq_getElem _ _ hj
  let ix (x : Ω) : ℕ := Y.idxOf x
  have ixlt (x : Ω) (hx : x ∈ F) : ix x < Y.length :=
    List.idxOf_lt_length_of_mem ((memY x).2 hx)
  have yix (x : Ω) (hx : x ∈ F) : y (ix x) = x := by
    rw [yget _ (ixlt x hx)]
    exact List.getElem_idxOf (ixlt x hx)
  have ymono (i j : ℕ) (ij : i < j) (hj : j < Y.length) : y i < y j := by
    rw [yget _ (ij.trans hj), yget _ hj]
    exact List.pairwise_iff_getElem.mp incY _ _ _ hj ij
  have ixmono (a b : Ω) (ha : a ∈ F) (hb : b ∈ F) (ab : a < b) : ix a < ix b := by
    by_contra! no
    rcases eq_or_lt_of_le no with e | g
    · have := yix b hb
      rw [e, yix a ha] at this
      exact ab.ne this
    · have := ymono _ _ g (ixlt a ha)
      rw [yix a ha, yix b hb] at this
      exact lt_asymm ab this
  let p := Y.takeWhile (fun x => decide (x < x₀))
  have ppre : p <+: Y := List.takeWhile_prefix _
  have plow : ∀ x ∈ p, x < x₀ := fun x hx => by
    simpa using List.mem_takeWhile_imp hx
  let pos : List (ℕ × ℕ) := ((List.range r).product (List.range Y.length)).filter
    (fun q => decide (B[q.1]? = some (y q.2)))
  let facts : List (List ℕ × ℕ) :=
    ((List.range Y.length).sublists.product (List.range (Y.length + 1))).filter
      (fun q => decide (Act (q.1.map y) q.2))
  let k : Code := (Y.length, pos, facts)
  have real : Realizes B p k y := by
    refine ⟨fun i j ij hj => ymono i j ij hj, ?_, ?_, ?_, ?_⟩
    · intro j x hx
      obtain ⟨hj, e⟩ := List.getElem?_eq_some_iff.mp hx
      rw [yget _ (hj.trans_le ppre.length_le), ← e]
      exact (ppre.getElem hj).symm
    · intro q hq
      simpa using (List.mem_filter.mp hq).2
    · intro t ht j hj
      rw [topB] at ht
      cases ht
      rw [yget _ hj]
      exact lt_of_lt_of_le (lt _ ((memY _).1 (List.getElem_mem _))) cd
    · intro q hq
      simpa using (List.mem_filter.mp hq).2
  obtain ⟨k', ek, y', real'⟩ := incl p (Encodable.encode k) plow ⟨k, rfl, y, real⟩
  obtain rfl : k' = k := Encodable.encode_injective ek
  have capA : ∃ e, A.getLast? = some e ∧ e < c := by
    refine ⟨zs[zs.length - l - 1]'(by omega), ?_, cap⟩
    rw [List.getLast?_eq_getElem?, lenA, List.getElem?_take_of_lt (by omega)]
    exact List.getElem?_eq_getElem (by omega)
  obtain ⟨e, eA, ec⟩ := capA
  refine ⟨fun x => y' (ix x), ?_, ?_, ?_, ?_⟩
  · intro a ha b hb ab
    exact real'.mono _ _ (ixmono a b ha hb ab) (ixlt b hb)
  · intro a ha low
    have a0 : a < x₀ := by
      apply low
      have : zs.dropLast[0]'(by simp; omega) ∈ zs.dropLast := List.getElem_mem _
      simpa [x₀] using this
    have hit : p[ix a]? = some a := by
      have inY := ixlt a ha
      have Ya : Y[ix a] = a := List.getElem_idxOf inY
      have inp : ix a < p.length := by
        by_contra! no
        have pl : p.length < Y.length := lt_of_le_of_lt no inY
        have bad : ¬ (Y[p.length] < x₀) := by
          intro h
          have := List.takeWhile_append_dropWhile (p := fun x => decide (x < x₀)) (l := Y)
          have ne : Y.dropWhile (fun x => decide (x < x₀)) ≠ [] := by
            intro z
            rw [z, List.append_nil] at this
            exact pl.ne (congrArg List.length this)
          have hd := List.head_dropWhile_not (fun x => decide (x < x₀)) ne
          have eq : (Y.dropWhile (fun x => decide (x < x₀))).head ne = Y[p.length] := by
            have q : Y[p.length]? = (p ++ Y.dropWhile (fun x => decide (x < x₀)))[p.length]? := by
              rw [this]
            rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_eq_getElem pl,
              ← List.head?_eq_getElem?, List.head?_eq_some_head ne] at q
            exact (Option.some.inj q).symm
          rw [eq] at hd
          simp [h] at hd
        apply bad
        rcases eq_or_lt_of_le no with q | q
        · have : Y[p.length] = Y[ix a] := by congr 1
          exact lt_of_eq_of_lt (this.trans Ya) a0
        · exact (List.pairwise_iff_getElem.mp incY _ _ pl inY q).trans (lt_of_eq_of_lt Ya a0)
      rw [List.getElem?_eq_getElem inp]
      exact congrArg some ((ppre.getElem inp).trans Ya)
    exact real'.param _ _ hit
  · intro i a b ha hb inF
    have bi := (List.getElem?_eq_some_iff.mp hb).1
    have ai := (List.getElem?_eq_some_iff.mp ha).1
    simp only [List.length_dropLast] at ai bi
    have eb : b = zs[i + l]'(by omega) := by
      have := (List.getElem?_eq_some_iff.mp hb).2
      rw [← this, List.getElem_dropLast]
    have ea : a = zs[i]'(by omega) := by
      have := (List.getElem?_eq_some_iff.mp ha).2
      rw [← this, List.getElem_dropLast]
    have ir : i < r := by omega
    have inpos : (i, ix b) ∈ pos := by
      refine List.mem_filter.mpr ⟨List.mem_product.mpr
        ⟨List.mem_range.mpr ir, List.mem_range.mpr (ixlt b inF)⟩, ?_⟩
      simp only [decide_eq_true_eq]
      rw [yix b inF, eb, List.getElem?_eq_getElem (by rw [lenB]; exact ir)]
      simp [B, Nat.add_comm]
    have out := real'.pos _ inpos
    simp only at out
    rw [List.getElem?_eq_getElem (by rw [lenA]; exact ir)] at out
    have := Option.some.inj out
    simp only [List.getElem_take] at this
    rw [ea]
    exact this.symm
  · intro ys m ⟨f, _⟩ inF
    have sh := act_shape f
    have eqy : (ys.map ix).map y = ys := by
      rw [List.map_map]
      calc ys.map (y ∘ ix) = ys.map id := List.map_congr_left (fun x hx => yix x (inF x hx))
        _ = ys := List.map_id _
    have incw : (ys.map ix).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact sh.1.imp_of_mem (fun {a b} ha hb ab => ixmono a b (inF a ha) (inF b hb) ab)
    have ltw : ∀ x ∈ ys.map ix, x < Y.length := by
      intro x hx
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
      exact ixlt z (inF z hz)
    have sub := sublist_range incw ltw
    have infacts : (ys.map ix, m) ∈ facts := by
      refine List.mem_filter.mpr ⟨List.mem_product.mpr
        ⟨List.mem_sublists.mpr sub, List.mem_range.mpr ?_⟩, ?_⟩
      · have a := sh.2.2
        have b := sub.length_le
        simp only [List.length_map, List.length_range] at b
        omega
      · simp only [decide_eq_true_eq]
        rw [eqy]
        exact f
    have out := real'.facts _ infacts
    have eqm : (ys.map ix).map y' = ys.map (fun x => y' (ix x)) := by rw [List.map_map]; rfl
    simp only [eqm] at out
    refine ⟨out, ?_⟩
    intro d hd
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hd)
    exact (real'.cap e eA _ (ixlt z (inF z hz))).trans ec

/-- **Type inclusion gives a fact.**  The pointer clause is supplied separately. -/
theorem act_of_incl {zs : List Ω} {l : ℕ} (inc : zs.Pairwise (· < ·)) (lp : 0 < l)
    (fit : l < zs.length) {c : Ω} (top : zs.getLast? = some c) {x₀ : Ω}
    (head : zs.head? = some x₀) (incl : Incl x₀ (zs.drop l) (zs.take (zs.length - l)))
    (ptr : l = 3 → zs.length = 6 → Refl (Below c) (zs.drop 3).dropLast c 1) :
    Act zs l := by
  have cap : zs[zs.length - l - 1]'(by omega) < c := by
    have ne : zs ≠ [] := by intro h; simp [h] at fit
    have ec : zs.getLast ne = c := Option.some.inj ((List.getLast?_eq_some_getLast ne).symm.trans top)
    rw [← ec, List.getLast_eq_getElem]
    exact List.pairwise_iff_getElem.mp inc _ _ _ _ (by omega)
  have e0 : zs[0]'(by omega) = x₀ := by
    rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)] at head
    exact Option.some.inj head
  refine (act_iff top).2 ⟨⟨⟨inc, lp, fit⟩, refl_of_incl lp fit top le_rfl cap (e0 ▸ incl)⟩, ?_⟩
  intro h3 h6
  refine ⟨⟨inc.sublist (List.drop_sublist _ _), by omega, by simp; omega⟩, ptr h3 h6⟩

end LogicUnity.CrossRepo.SubtleCompletion

#print axioms LogicUnity.CrossRepo.SubtleCompletion.refl_of_incl
#print axioms LogicUnity.CrossRepo.SubtleCompletion.act_of_incl
