variable {P Q R U V X Y H : Pat} {a b x y : O} {i j k l m n N : ℕ} {xs ys zs us vs : List ℕ}

/-! ## Roots on which the comparison is right -/

/-- A ranked root on which the scan of A-R2022 orders the names as their ranks. -/
structure Fit (P : Pat) : Prop where
  ranked : Ranked P
  lt : ∀ {m n : ℕ} {a b : O}, names P m a → names P n b → (earlierAt P m n = true ↔ a < b)
/-- **The input condition**: valid, ranked, and the test of `tameB_spec`. No stability. -/
structure Tried (P : Pat) : Prop where
  valid : Valid P
  ranked : Ranked P
  test : tameB P.length P = true
theorem Tried.tame (h : Tried P) : Tame P := (tameB_spec _ h.valid (by omega)).mp h.test
theorem Tried.of (v : Valid P) (r : Ranked P) (t : Tame P) : Tried P := ⟨v,r,(tameB_spec _ v (by omega)).mpr t⟩
/-- **The stable case is an instance.** -/
theorem Tried.stable (h : Ready P) : Tried P := .of h.valid h.ranked (stable_tame h.valid h.stable)
theorem Tried.child (h : Tried P) (e : rawStep P i = some Q) : Tried Q :=
  have w : Reaches P Q := .call ⟨_,e⟩
  .of (raw_call_valid h.valid e) (w.ranked h.ranked) (h.tame.step w)
theorem Tried.fit (h : Tried P) : Fit P := ⟨h.ranked,fun r t => tame_compare h.valid h.ranked h.test r t⟩

namespace Fit
theorem live_iff (h : Fit P) : live P n = true ↔ ∃ a, names P n a := live_of_ranked h.ranked
theorem match_iff (h : Fit P) (t : names P n a) : matchAt P m n = true ↔ names P m a := by
  simp only [matchAt,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  constructor
  · rintro ⟨⟨v,l⟩,q⟩
    obtain ⟨b,r⟩ := h.live_iff.mp v
    have eq : b = a := le_antisymm (le_of_not_gt fun d => q ((h.lt t r).mpr d)) (le_of_not_gt fun d => l ((h.lt r t).mpr d))
    exact eq ▸ r
  intro r
  exact ⟨⟨h.live_iff.mpr ⟨_,r⟩,fun e => lt_irrefl a ((h.lt r t).mp e)⟩,fun e => lt_irrefl a ((h.lt t r).mp e)⟩
theorem least_canon (h : Fit P) (t : names P n a) : least P (canon P n) a := by
  classical
  have e : ∃ m, names P m a := ⟨_,t⟩
  have v : Nat.find e < (List.range (n+1)).length := by
    rw [List.length_range]
    exact Nat.lt_succ_of_le (Nat.find_min' e t)
  have s : canon P n = Nat.find e := by
    apply (List.findIdx_eq v).mpr
    simp only [List.getElem_range]
    exact ⟨(h.match_iff t).mpr (Nat.find_spec e),fun j l => Bool.eq_false_iff.mpr fun d => Nat.find_min e l ((h.match_iff t).mp d)⟩
  rw [s]
  exact ⟨Nat.find_spec e,fun _ w => Nat.find_min' e w⟩
theorem good_iff (h : Fit P) : good P n = true ↔ ∃ a, least P n a := by
  rw [good,Bool.and_eq_true,decide_eq_true_eq,h.live_iff]
  constructor
  · rintro ⟨⟨a,t⟩,e⟩
    exact ⟨a,e ▸ h.least_canon t⟩
  rintro ⟨a,t⟩
  exact ⟨⟨_,t.1⟩,least_unique (h.least_canon t.1) t⟩
theorem least_of_good (h : Fit P) (v : good P n = true) (t : names P n a) : least P n a := by
  obtain ⟨b,u⟩ := h.good_iff.mp v
  exact Names.unique u.1 t ▸ u
/-- Every ordinal below the rank has exactly one accepted name, and no other ordinal has one. -/
theorem exact (h : Fit P) (r : HasRankRaw P a) : (∃! n, good P n = true ∧ names P n b) ↔ b < a := by
  constructor
  · rintro ⟨n,⟨_,t⟩,_⟩
    exact Names.lt t r
  intro l
  obtain ⟨n,u⟩ := (named r).mpr l
  have t := h.least_canon u
  exact ⟨_,⟨h.good_iff.mpr ⟨_,t⟩,t.1⟩,fun _ v => least_unique (h.least_of_good v.1 v.2) t⟩
noncomputable def val (h : Fit P) (i : BOPath.Successor.Code P) : O := (h.good_iff.mp i.property).choose
theorem rep (h : Fit P) (i : BOPath.Successor.Code P) : least P i.val (h.val i) := (h.good_iff.mp i.property).choose_spec
theorem below (h : Fit P) (r : HasRankRaw P a) (i : BOPath.Successor.Code P) : h.val i < a := Names.lt (h.rep i).1 r
theorem ord (h : Fit P) (i j : BOPath.Successor.Code P) : BOPath.Successor.precedes P i j ↔ h.val i < h.val j := h.lt (h.rep i).1 (h.rep j).1
theorem inj (h : Fit P) : Function.Injective h.val := fun i j e => Subtype.ext (least_unique (h.rep i) (e.symm ▸ h.rep j))
theorem onto (h : Fit P) (r : HasRankRaw P a) (l : b < a) : ∃ i, h.val i = b := by
  obtain ⟨n,⟨g,t⟩,_⟩ := (h.exact r).mpr l
  exact ⟨⟨n,g⟩,Names.unique (h.rep _).1 t⟩
/-- **The accepted names with the scan are the ordinals below the rank.** -/
noncomputable def iso (h : Fit P) (r : HasRankRaw P a) : BOPath.Successor.precedes P ≃r ((· < ·) : Set.Iio a → _ → Prop) where
  toEquiv := Equiv.ofBijective (fun i => ⟨h.val i,h.below r i⟩) (by
    constructor
    · exact fun _ _ e => h.inj (congrArg Subtype.val e)
    rintro ⟨b,l⟩
    obtain ⟨n,e⟩ := h.onto r l
    exact ⟨n,Subtype.ext e⟩)
  map_rel_iff' := (h.ord _ _).symm
theorem well (h : Fit P) : IsWellOrder (BOPath.Successor.Code P) (BOPath.Successor.precedes P) := (h.iso h.ranked.choose_spec).toRelEmbedding.isWellOrder
theorem exact_type (h : Fit P) (r : HasRankRaw P a) [IsWellOrder (BOPath.Successor.Code P) (BOPath.Successor.precedes P)] : Ordinal.type (BOPath.Successor.precedes P) = a := by
  let e := (h.iso r).trans Ordinal.ToType.mk.toRelIsoLT
  exact (Ordinal.type_eq.mpr ⟨e⟩).trans (Ordinal.type_toType _)
theorem exact_pos (h : Fit P) [IsWellOrder (BOPath.Successor.Code P) (BOPath.Successor.precedes P)] (i : BOPath.Successor.Code P) : Ordinal.typein (BOPath.Successor.precedes P) i = h.val i := by
  let t := h.iso h.ranked.choose_spec
  let e := t.trans Ordinal.ToType.mk.toRelIsoLT
  have w : Ordinal.ToType.mk.symm (e i) = t i := Ordinal.ToType.mk.symm_apply_apply _
  change Ordinal.typein (BOPath.Successor.precedes P) i = (t i).val
  rw [← w]
  exact (Ordinal.typein_apply e.toInitialSeg i).symm
end Fit

/-! ## The canonical names for all valid ranked roots that pass the test -/

theorem Tried.good_iff (h : Tried P) : good P n = true ↔ ∃ a, least P n a := h.fit.good_iff
theorem Tried.least_canon (h : Tried P) (t : names P n a) : least P (canon P n) a := h.fit.least_canon t
/-- **One accepted name for every ordinal below the rank.** -/
theorem Tried.exact (h : Tried P) (r : HasRankRaw P a) : (∃! n, good P n = true ∧ names P n b) ↔ b < a := h.fit.exact r
/-- **The accepted names, ordered by the scan, are the ordinals below the rank**: the statement of A-R2022 without stability. -/
noncomputable def Tried.iso (h : Tried P) (r : HasRankRaw P a) : BOPath.Successor.precedes P ≃r ((· < ·) : Set.Iio a → _ → Prop) := h.fit.iso r
theorem Tried.well (h : Tried P) : IsWellOrder (BOPath.Successor.Code P) (BOPath.Successor.precedes P) := h.fit.well
theorem Tried.exact_type (h : Tried P) (r : HasRankRaw P a) [IsWellOrder (BOPath.Successor.Code P) (BOPath.Successor.precedes P)] : Ordinal.type (BOPath.Successor.precedes P) = a := h.fit.exact_type r
theorem Tried.exact_pos (h : Tried P) [IsWellOrder (BOPath.Successor.Code P) (BOPath.Successor.precedes P)] (i : BOPath.Successor.Code P) : Ordinal.typein (BOPath.Successor.precedes P) i = h.fit.val i := h.fit.exact_pos i
/-- For a stable root the values are those of A-R2022. -/
theorem Tried.val_stable (h : Ready P) (i : BOPath.Successor.Code P) : (Tried.stable h).fit.val i = h.val i := Names.unique ((Tried.stable h).fit.rep i).1 (h.rep i).1

