import LogicUnity.CrossRepo.RnUnmarkedCore313
import LogicUnity.CrossRepo.RnGeneralCoreHierarchy

/-! A finite computation on the input pattern recovers the first
unmarked Carlson value above a marked coordinate. -/
namespace LogicUnity.CrossRepo.DotPointedWallProjection

open OriginalProblems.Patterns Proofs.N61 Ordinal
open RnCarlson313 RnUnmarkedCore313

set_option maxHeartbeats 380000

def rowBit (c k i j : ℕ) : Bool := c.unpair.2.testBit (Nat.pair k (Nat.pair i j))

theorem rowBit_iff {c k i j : ℕ} (hk : k ≠ 0) : rowBit c k i j = true ↔ rel c k i j := by
  simp [rowBit, rel, hk]

def prefixCode (c j : ℕ) : ℕ :=
  encodeMatrix 2 (j+1) (rowBit c)

theorem prefix_size (c j : ℕ) : size (prefixCode c j) = j+1 := size_encodeMatrix _ _ _

theorem prefix_rel {c j k x y : ℕ} (hk : k ≤ 2) (hx : x < j+1) (hy : y < j+1) :
    rel (prefixCode c j) k x y ↔ rel c k x y := by
  cases k with
  | zero => simp [rel]
  | succ k =>
    rw [prefixCode, rel_encodeMatrix _ _ _ (by omega) hk hx hy]
    exact rowBit_iff (by omega)

theorem prefix_pattern {c j : ℕ} (hc : pattern 2 c) (hj : j < size c) :
    pattern 2 (prefixCode c j) := by
  refine ⟨by rw [prefix_size]; omega,?_⟩
  intro k hk x hx y hy z hz
  rw [prefix_size] at hx hy hz
  simpa only [prefix_rel (show k ≤ 2 by omega) hx hy, prefix_rel (show k ≤ 2 by omega) hy hz,
    prefix_rel (show k+1 ≤ 2 by omega) hx hy, prefix_rel (show k+1 ≤ 2 by omega) hy hz,
    prefix_rel (show k+1 ≤ 2 by omega) hx hz, prefix_rel (show k+1 ≤ 2 by omega) hx hx] using
    hc.2 k hk x (by omega) y (by omega) z (by omega)

private theorem root_refl {c i : ℕ} (hc : pattern 2 c) (hi : i < size c) : rel c 1 i i :=
  (hc.2 0 (by decide) i hi i hi i hi).1

def preds (c i : ℕ) : Finset ℕ := (Finset.range (i+1)).filter (rowBit c 1 · i)

theorem mem_preds {c i r : ℕ} : r ∈ preds c i ↔ r ≤ i ∧ rel c 1 r i := by
  simp [preds, rowBit_iff (by decide : (1 : ℕ) ≠ 0)]

def rowRoot (c i : ℕ) : ℕ :=
  if h : (preds c i).Nonempty then (preds c i).min' h else i

theorem rowRoot_spec {c i : ℕ} (hc : pattern 2 c) (hi : i < size c) :
    rowRoot c i ≤ i ∧ rel c 1 (rowRoot c i) i ∧
      ∀ j ≤ i, rel c 1 j i → rowRoot c i ≤ j := by
  have hmem : i ∈ preds c i := mem_preds.mpr ⟨le_rfl,root_refl hc hi⟩
  have hne : (preds c i).Nonempty := ⟨i,hmem⟩
  have eq : rowRoot c i = (preds c i).min' hne := by
    simp [rowRoot, hne]
  rw [eq]
  have h := mem_preds.mp (Finset.min'_mem _ hne)
  exact ⟨h.1,h.2,fun j hj hr => Finset.min'_le _ _ (mem_preds.mpr ⟨hj,hr⟩)⟩

def targets (c r : ℕ) : Finset ℕ := (Finset.range (size c)).filter (fun k => rowBit c 1 r k = true)

theorem mem_targets {c r k : ℕ} : k ∈ targets c r ↔ k < size c ∧ rel c 1 r k := by
  simp [targets, rowBit_iff (by decide : (1 : ℕ) ≠ 0)]

def endSlot (c i : ℕ) : ℕ :=
  if h : (targets c (rowRoot c i)).Nonempty then (targets c (rowRoot c i)).max' h else i

theorem endSlot_spec {c i : ℕ} (hc : pattern 2 c) (hi : i < size c) :
    endSlot c i < size c ∧ i ≤ endSlot c i ∧ rel c 1 (rowRoot c i) (endSlot c i) ∧
      ∀ k < size c, rel c 1 (rowRoot c i) k → k ≤ endSlot c i := by
  have hm : i ∈ targets c (rowRoot c i) := mem_targets.mpr ⟨hi,(rowRoot_spec hc hi).2.1⟩
  have hn : (targets c (rowRoot c i)).Nonempty := ⟨i,hm⟩
  have eq : endSlot c i = (targets c (rowRoot c i)).max' hn := by
    simp [endSlot, hn]
  rw [eq]
  have h := mem_targets.mp (Finset.max'_mem _ hn)
  exact ⟨h.1,Finset.le_max' _ _ hm,h.2,fun k hk hr => Finset.le_max' _ _ (mem_targets.mpr ⟨hk,hr⟩)⟩

theorem no_cross {c i x y : ℕ} (hc : pattern 2 c) (hi : i < size c)
    (hx : x ≤ endSlot c i) (hy : endSlot c i < y) (hys : y < size c)
    {k : ℕ} (hkp : 1 ≤ k) (hk : k ≤ 2) : ¬ rel c k x y := by
  let a := rowRoot c i
  let j := endSlot c i
  have ah := rowRoot_spec hc hi
  have jh := endSlot_spec hc hi
  have hax : a < size c := ah.1.trans_lt hi
  have hxs : x < size c := hx.trans_lt jh.1
  have line {p q s : ℕ} (hp : p < size c) (hq : q < size c) (hs : s < size c)
      (hpq : p ≤ q) (hqs : q ≤ s) (r : rel c 1 p s) : rel c 1 p q :=
    (hc.2 0 (by decide) p hp q hq s hs).2.2.2 (by simpa [rel] using hpq)
      (by simpa [rel] using hqs) r
  have tr {p q s : ℕ} (hp : p < size c) (hq : q < size c) (hs : s < size c)
      (hpq : rel c 1 p q) (hqs : rel c 1 q s) : rel c 1 p s :=
    (hc.2 0 (by decide) p hp q hq s hs).2.2.1 hpq hqs
  intro h
  have hxy : rel c 1 x y := by
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · exact h
    · exact (hc.2 1 (by decide) x hxs y hys y hys).2.1 h
  by_cases hxa : x < a
  · have hxr := line hxs hax hys hxa.le ((ah.1.trans jh.2.1).trans hy.le) hxy
    have hxi : rel c 1 x i := tr hxs hax hi hxr ah.2.1
    exact hxa.not_ge (ah.2.2 x (hxa.le.trans ah.1) hxi)
  · have hra : rel c 1 a x := line hax hxs jh.1 (le_of_not_gt hxa) hx jh.2.2.1
    exact hy.not_ge (jh.2.2.2 y hys (tr hax hxs hys hra hxy))

def project (c i : ℕ) : ℕ := prefixCode c (endSlot c i)

theorem project_pattern {c i : ℕ} (hc : pattern 2 c) (hi : i < size c) :
    pattern 2 (project c i) := prefix_pattern hc (endSlot_spec hc hi).1

theorem project_size (c i : ℕ) : size (project c i) = endSlot c i + 1 := prefix_size _ _

attribute [irreducible] project

theorem project_rel {c i k x y : ℕ} (hk : k ≤ 2) (hx : x < size (project c i))
    (hy : y < size (project c i)) :
    rel (project c i) k x y ↔ rel c k x y := by
  simpa only [project] using (prefix_rel hk (by simpa only [project_size] using hx)
    (by simpa only [project_size] using hy) : rel (prefixCode c (endSlot c i)) k x y ↔ _)

def embedSlot {c i : ℕ} (hc : pattern 2 c) (hi : i < size c)
    (x : Fin (size (project c i))) : Fin (size c) :=
  ⟨x.val, by
    have h : x.val < endSlot c i + 1 := by simpa only [project_size] using x.isLt
    exact h.trans_le (Nat.succ_le_of_lt (endSlot_spec hc hi).1)⟩

/-- The full least vector on this prefix is inherited from the original,
not merely the least value of its top. -/
theorem project_coords {c i : ℕ} (hc : pattern 2 c) (hi : i < size c)
    (x : Fin (size (project c i))) :
    coord (project c i) x = coord c (embedSlot hc hi x) := by
  let j := endSlot c i
  let d := project c i
  have hd : pattern 2 d := project_pattern hc hi
  have hj : j < size c := (endSlot_spec hc hi).1
  have hs : size d = j+1 := project_size c i
  let inc := embedSlot hc hi
  have old := coord_covers hc
  have small := coord_covers hd
  have hrestrict : covers rows 2 d (fun t => coord c (inc t)) := by
    refine ⟨fun _ _ h => old.1 h, ?_⟩
    intro k hk u v he
    exact old.2 k hk (inc u) (inc v)
      ((project_rel hk u.isLt v.isLt).1 he)
  have down (t : Fin (size d)) : coord d t ≤ coord c (inc t) := coord_le hd hrestrict t
  let g (t : Fin (size c)) : Ord :=
    if ht : t.val < size d then coord d ⟨t.val,ht⟩ else coord c t
  have gm : StrictMono g := by
    intro u v h
    have hval : u.val < v.val := h
    by_cases hv : v.val < size d
    · have hu := hval.trans hv
      simpa only [g,dif_pos hv,dif_pos hu] using
        small.1 (show (⟨u.val,hu⟩ : Fin (size d)) < ⟨v.val,hv⟩ from h)
    · by_cases hu : u.val < size d
      · simp only [g,dif_pos hu,dif_neg hv]
        exact (down ⟨u.val,hu⟩).trans_lt (old.1 h)
      · simpa only [g,dif_neg hu,dif_neg hv] using old.1 h
  have hg : covers rows 2 c g := by
    refine ⟨gm,?_⟩
    intro k hk u v he
    rcases Nat.eq_zero_or_pos k with rfl | hp
    · exact gm.monotone (show u ≤ v from he)
    · have uv : u.val ≤ v.val := RnGeneralCoreHierarchy.pattern_rel_le hc k hk u.isLt v.isLt he
      by_cases hv : v.val < size d
      · have hu := uv.trans_lt hv
        simp only [g,dif_pos hv,dif_pos hu]
        exact small.2 k hk ⟨u.val,hu⟩ ⟨v.val,hv⟩ ((project_rel hk hu hv).2 he)
      · by_cases hu : u.val < size d
        · have hx : u.val ≤ endSlot c i := Nat.le_of_lt_succ (by simpa only [hs] using hu)
          have hy : endSlot c i < v.val := Nat.lt_of_succ_le (by simpa only [hs] using Nat.le_of_not_gt hv)
          exact (no_cross hc hi hx hy v.isLt hp hk he).elim
        · simpa only [g,dif_neg hu,dif_neg hv] using old.2 k hk u v he
  have le' := coord_le hc hg (inc x)
  have lt : (inc x).val < size d := x.isLt
  have back : (⟨(inc x).val,lt⟩ : Fin (size d)) = x := Fin.ext rfl
  exact le_antisymm (down x) (by simpa only [g,dif_pos lt,back] using le')

theorem project_value {c i : ℕ} (hc : pattern 2 c) (hi : i < size c) :
    value (project c i) = coord c ⟨endSlot c i,(endSlot_spec hc hi).1⟩ := by
  let d := project c i
  have hsize : size d = endSlot c i + 1 := project_size c i
  let t : Fin (size d) := ⟨size d - 1, Nat.sub_lt (project_pattern hc hi).1 Nat.one_pos⟩
  change coord d t = _
  rw [project_coords hc hi]
  congr 1
  apply Fin.ext
  change size d - 1 = endSlot c i
  rw [hsize, Nat.add_sub_cancel]

/-- The projection computes the ceiling in the unmarked hard-wall
order even when its input is not itself a wall. -/
theorem project_first_wall {c i : ℕ} (hc : pattern 2 c) (hi : i < size c) :
    IsLeast {H | coord c ⟨i,hi⟩ ≤ H ∧ CarlsonHardWall H} (value (project c i)) := by
  let j : Fin (size c) := ⟨endSlot c i,(endSlot_spec hc hi).1⟩
  let a : Fin (size c) := ⟨rowRoot c i, (rowRoot_spec hc hi).1.trans_lt hi⟩
  have v := project_value hc hi
  have jmono := (coord_covers hc).1
  have hia : a ≤ ⟨i,hi⟩ := (rowRoot_spec hc hi).1
  have hij : (⟨i,hi⟩ : Fin (size c)) ≤ j := (endSlot_spec hc hi).2.1
  have hreach : Alexander313.Carlson.R1 (coord c a) (coord c j) :=
    (exact_rows hc a j).1.1 (endSlot_spec hc hi).2.2.1
  have hwall : CarlsonHardWall (value (project c i)) :=
    (mem_unmarkedMaxima_iff_carlsonHardWall.1 ⟨project c i,project_pattern hc hi,rfl⟩).2
  have below : coord c ⟨i,hi⟩ ≤ value (project c i) := by
    rw [v]
    exact jmono.monotone hij
  refine ⟨⟨below,hwall⟩,?_⟩
  rintro H ⟨hH,hW⟩
  apply le_of_not_gt
  intro lt
  rw [v] at lt
  exact hW _ ((jmono.monotone hia).trans hH) _ lt hreach

theorem marked_isWall_iff {c i : ℕ} (hc : pattern 2 c) (hi : i < size c) :
    CarlsonHardWall (coord c ⟨i,hi⟩) ↔ coord c ⟨i,hi⟩ = value (project c i) := by
  have h := project_first_wall hc hi
  exact ⟨fun hw => le_antisymm h.1.1 (h.2 ⟨le_rfl,hw⟩),
    fun e => e.symm ▸ h.1.2⟩

open Alexander313.Carlson.ComputablePointedPresentation

/-- The reverse weak comparison suffices: the forward one is built
into the wall ceiling theorem. -/
def wallTest (c i : ℕ) : Bool :=
  (comparison (topCode (project c i)) (pointCode c i)).2.1

theorem wallTest_correct {c i : ℕ} (hc : pattern 2 c) (hi : i < size c) :
    wallTest c i = true ↔ CarlsonHardWall (coord c ⟨i,hi⟩) := by
  have h := project_first_wall hc hi
  change (comparison (topCode (project c i)) (pointCode c i)).2.1 = true ↔ _
  rw [((comparison_correct _ _).2.1 : _ ↔ value (project c i) ≤ coord c ⟨i,hi⟩)]
  rw [marked_isWall_iff hc hi]
  exact ⟨le_antisymm h.1.1, fun e => e.ge⟩

theorem project_respects_pointed_value {c i d k : ℕ} (hc : pattern 2 c) (hi : i < size c)
    (hd : pattern 2 d) (hk : k < size d) (e : coord c ⟨i,hi⟩ = coord d ⟨k,hk⟩) :
    value (project c i) = value (project d k) := by
  have l := project_first_wall hc hi
  have r := project_first_wall hd hk
  rw [e] at l
  exact le_antisymm (l.2 r.1) (r.2 l.1)

#print axioms no_cross
#print axioms project_coords
#print axioms project_first_wall
#print axioms marked_isWall_iff
#print axioms wallTest_correct
#print axioms project_respects_pointed_value
end LogicUnity.CrossRepo.DotPointedWallProjection
