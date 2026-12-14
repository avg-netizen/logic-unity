import LogicUnity.CrossRepo.FiniteArityVeblenArith

/-! # The finitary Veblen notation is onto the small Veblen ordinal

`FiniteArityVeblenCode` gives a computable notation (`Code`, `Good`, `less`) whose normal
forms evaluate below `smallVeblenOrdinal` (`eval_lt_svo`), with unique normal forms
(`eq_spec`). Here the converse: **every ordinal below the small Veblen ordinal is the
value of a normal form** (`surj`), so `eval` is an order isomorphism from the normal forms
(ordered by `less`) onto `smallVeblenOrdinal` (`range_iff`, `existsUnique`).

The semantic core is `exists_nf`, a normal-form theorem for the finitary Veblen functions
`V f l x` of `FiniteArityVeblen` over any normal base `f` with `0 < f 0`: a value `α` of
`f` that is not a fixed point of the `k`-coordinate diagonal has a normal form with `k`
coordinates (every coordinate and the argument below `α`). The leading coordinate is the
least `a` at which the fixed-point condition of `mem_range_finiteVeblen_leading` (or
Mathlib's `mem_range_veblenWith`) fails; the rest is recursion on `k`.

For the code: an ε-number `α < svoStep d` is not a fixed point of the `(d+1)`-diagonal of
`ω^·`, so it has a normal form with `d+1` coordinates; strip leading zeros and code the
coordinates and argument (all below `α`) by induction. A non-ε-number is a Cantor node. -/
namespace LogicUnity.CrossRepo.FiniteArityVeblenSurj

open Ordinal Order LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
  LogicUnity.CrossRepo.FiniteArityVeblen LogicUnity.CrossRepo.FiniteArityVeblenCode
open scoped Ordinal

section sem
variable {f : O → O}

theorem lead_eq (hn : IsNormal f) (hp : 0 < f 0) (k : ℕ) (a : O) :
    V f (a :: List.replicate k 0) = Sec k f a := by
  have s := sec_props k hn hp a
  rw [V_cons, List.length_replicate, V_zeros s.1 s.2.1]

theorem fixedAt_succ_eq (hn : IsNormal f) (hp : 0 < f 0) (k : ℕ) (b z : O) :
    V (Sec (k+1) f b) (z :: List.replicate k 0) 0 =
      finiteVeblen (k+1) f (Fin.cons b (leadingCoordinates k z)) 0 := by
  have sb := sec_props (k+1) hn hp b
  rw [lead_eq sb.1 sb.2.1, finiteVeblen_block k f b]
  rfl

/-- The range of a section at a positive leading coordinate: the common fixed points of the
diagonals at all smaller leading coordinates. -/
theorem range_sec_iff (m : ℕ) (hn : IsNormal f) (hp : 0 < f 0) {a z : O} (ha : a ≠ 0) :
    z ∈ Set.range (Sec m f a) ↔ ∀ b < a, FixedAt (Sec m f b) z m := by
  cases m with
  | zero => exact mem_range_veblenWith hn ha
  | succ k =>
    change z ∈ Set.range (finiteVeblen (k+1) f (leadingCoordinates (k+1) a)) ↔
      ∀ b < a, V (Sec (k+1) f b) (z :: List.replicate k 0) 0 = z
    rw [mem_range_finiteVeblen_leading k hn hp ha]
    simp only [fixedAt_succ_eq hn hp]

theorem mem_range_of_fixedAt {g : O → O} (hn : IsNormal g) (hp : 0 < g 0) {p : O} :
    ∀ k, FixedAt g p k → p ∈ Set.range g
  | 0, h => ⟨p, h⟩
  | _+1, h => (V_props hn hp _).2.2.1 p ⟨0, h⟩

theorem le_of_mem_range_sec (m : ℕ) (hn : IsNormal f) (hp : 0 < f 0) {a z : O}
    (hz : z ∈ Set.range (Sec m f a)) : a ≤ Sec m f a 0 ∧ Sec m f a 0 ≤ z := by
  have s := sec_props m hn hp a
  obtain ⟨y, rfl⟩ := hz
  exact ⟨s.2.2.2, s.1.strictMono.monotone zero_le⟩

theorem fixedAt_succ_iff (hn : IsNormal f) (hp : 0 < f 0) (k : ℕ) (α : O) :
    FixedAt f α (k+1) ↔ Sec k f α 0 = α := by
  change V f (α :: List.replicate k 0) 0 = α ↔ _
  rw [lead_eq hn hp]

/-- **Normal-form theorem for the finitary Veblen functions.** A value `α` of a normal
`f` (with `0 < f 0`) that is not a fixed point of the `k`-coordinate diagonal is
`V f l x` for some `l` of length `k` with every coordinate and `x` below `α`. -/
theorem exists_nf : ∀ (k : ℕ) {f : O → O}, IsNormal f → 0 < f 0 → ∀ α ∈ Set.range f,
    ¬ FixedAt f α k → ∃ (l : List O) (x : O), l.length = k ∧ V f l x = α ∧ NF f l x
  | 0, f, hn, _, α, ⟨x, hx⟩, nfix => by
    refine ⟨[], x, rfl, hx, fun c hc => absurd hc List.not_mem_nil, ?_⟩
    change x < f x
    rcases (hn.strictMono.le_apply (x := x)).lt_or_eq with h | h
    · exact h
    · exfalso
      apply nfix
      change f α = α
      rw [← hx, ← h]
      exact h.symm
  | k+1, f, hn, hp, α, hα, nfix => by
    classical
    let P : O → Prop := fun b => FixedAt (Sec k f b) α k
    have ex : ∃ b, ¬ P b := by
      by_contra h
      push Not at h
      have mem : α ∈ Set.range (Sec k f (α+1)) :=
        (range_sec_iff k hn hp (by simp)).2 (fun b _ => h b)
      have le := le_of_mem_range_sec k hn hp mem
      exact (lt_add_one α).not_ge (le.1.trans le.2)
    let a := sInf {b | ¬ P b}
    have na : ¬ P a := csInf_mem (s := {b | ¬ P b}) ex
    have below : ∀ b < a, P b := fun b hb =>
      by_contra fun h => not_lt_of_ge (csInf_le' (s := {b | ¬ P b}) h) hb
    have mem : α ∈ Set.range (Sec k f a) := by
      rcases eq_or_ne a 0 with h0 | h0
      · rw [h0, sec_zero k hn hp]; exact hα
      · exact (range_sec_iff k hn hp h0).2 below
    have aα : a < α := by
      have le := le_of_mem_range_sec k hn hp mem
      rcases (le.1.trans le.2).lt_or_eq with h | h
      · exact h
      · exfalso
        apply nfix
        rw [fixedAt_succ_iff hn hp]
        rw [h] at le
        exact le_antisymm le.2 le.1
    have s := sec_props k hn hp a
    obtain ⟨l, x, hl, hv, hnf⟩ := exists_nf k s.1 s.2.1 α mem na
    have e : V f (a :: l) x = α := by rw [V_cons, hl]; exact hv
    refine ⟨a :: l, x, by simp [hl], e, fun c hc => ?_, ?_⟩
    · rw [e]
      rcases List.mem_cons.1 hc with rfl | hc
      · exact aα
      · have := hnf.1 c hc
        rwa [hv] at this
    · rw [e]
      have := hnf.2
      rwa [hv] at this

theorem strip_zeros : ∀ (l : List O), (∃ c ∈ l, c ≠ 0) →
    ∃ (j : ℕ) (a : O) (l' : List O), a ≠ 0 ∧ l = List.replicate j 0 ++ a :: l'
  | [], h => by simp at h
  | c :: l, h => by
    by_cases hc : c = 0
    · subst hc
      have h' : ∃ c ∈ l, c ≠ 0 := by
        obtain ⟨d, hd, ne⟩ := h
        rcases List.mem_cons.1 hd with rfl | hd
        · exact absurd rfl ne
        · exact ⟨d, hd, ne⟩
      obtain ⟨j, a, l', ha, e⟩ := strip_zeros l h'
      exact ⟨j+1, a, l', ha, by rw [e, List.replicate_succ, List.cons_append]⟩
    · exact ⟨0, c, l, hc, rfl⟩

end sem

theorem codes_of_list : ∀ (l : List O), (∀ v ∈ l, ∃ c : Code, c.Good ∧ eval c = v) →
    ∃ L : List Code, (∀ c ∈ L, c.Good) ∧ L.map eval = l
  | [], _ => ⟨[], by simp, rfl⟩
  | v :: l, h => by
    obtain ⟨c, gc, ec⟩ := h v (by simp)
    obtain ⟨L, gL, eL⟩ := codes_of_list l (fun w hw => h w (by simp [hw]))
    refine ⟨c :: L, fun d hd => ?_, by simp [ec, eL]⟩
    rcases List.mem_cons.1 hd with rfl | hd
    · exact gc
    · exact gL d hd

theorem svoStep_eq (d : ℕ) : svoStep d = Sec d F 1 0 := by
  change V F (1 :: List.replicate d 0) 0 = _
  rw [lead_eq F_normal F_pos]

/-- An ε-number below `svoStep d` is not a fixed point of the `(d+1)`-coordinate diagonal. -/
theorem not_fixedAt_of_lt_svoStep {α : O} (one_lt : 1 < α) {d : ℕ} (hd : α < svoStep d) :
    ¬ FixedAt F α (d+1) := by
  intro hfix
  rw [fixedAt_succ_iff F_normal F_pos] at hfix
  have mem : α ∈ Set.range (Sec (List.replicate d (0 : O)).length F α) := by
    rw [List.length_replicate]; exact ⟨0, hfix⟩
  have fa := fixedAt_of_lt F_normal F_pos one_lt (List.replicate d 0) mem
  rw [List.length_replicate] at fa
  have s1 := sec_props d F_normal F_pos 1
  obtain ⟨y, hy⟩ := mem_range_of_fixedAt s1.1 s1.2.1 d fa
  have : svoStep d ≤ α := by
    rw [svoStep_eq, ← hy]; exact s1.1.strictMono.monotone zero_le
  exact (hd.trans_le this).false

/-- **Surjectivity onto the small Veblen ordinal.** Every ordinal below
`smallVeblenOrdinal` is the value of a normal form of `FiniteArityVeblenCode`. -/
theorem surj : ∀ α : O, α < smallVeblenOrdinal → ∃ c : Code, c.Good ∧ eval c = α := by
  intro α
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro hα
    by_cases h0 : α = 0
    · exact ⟨.zero, good_zero, by rw [eval_zero, h0]⟩
    by_cases heps : ω ^ α = α
    · -- an ε-number: an atom
      obtain ⟨d, hd⟩ := lt_svo_iff.1 hα
      have one_lt : (1 : O) < α := by
        rcases (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h0)).lt_or_eq with h | h
        · exact h
        · rw [← h, opow_one] at heps; exact absurd heps one_lt_omega0.ne'
      obtain ⟨l, x, -, hv, hnf⟩ := exists_nf (d+1) F_normal F_pos α ⟨α, heps⟩
        (not_fixedAt_of_lt_svoStep one_lt hd)
      have nz : ∃ c ∈ l, c ≠ 0 := by
        by_contra h
        push Not at h
        have hx := hnf.2
        rw [hv] at hx
        rw [V_allzero F_normal F_pos h] at hv
        have : x = α := F_normal.strictMono.injective (hv.trans heps.symm)
        exact hx.ne this
      obtain ⟨j, a, l', ha, rfl⟩ := strip_zeros l nz
      have hv' : V F (a :: l') x = α := by rw [← V_pad F_normal F_pos j, hv]
      have hc : ∀ c ∈ a :: l', c < α := fun c hc => by
        have := hnf.1 c (List.mem_append_right _ hc)
        rwa [hv] at this
      have hx : x < α := by have := hnf.2; rwa [hv] at this
      obtain ⟨L, gL, eL⟩ := codes_of_list (a :: l')
        (fun v hv => ih v (hc v hv) ((hc v hv).trans hα))
      obtain ⟨cx, gx, ex⟩ := ih x hx (hx.trans hα)
      have val : eval (.atom L cx) = α := by rw [eval_atom, eL, ex, hv']
      refine ⟨.atom L cx, good_atom.2 ⟨gL, gx, ?_, ?_, ?_⟩, val⟩
      · cases L with
        | nil => simp at eL
        | cons c0 L0 =>
          simp only [List.map_cons, List.cons.injEq] at eL
          change c0 ≠ .zero
          intro h
          rw [h, eval_zero] at eL
          exact ha eL.1.symm
      · intro c hcL
        rw [val]
        exact hc _ (eL ▸ List.mem_map_of_mem hcL)
      · rw [val, ex]; exact hx
    · -- Cantor normal form: `α = ω^e·n + r`, `e < α`
      set e := log ω α
      have hpos := div_opow_log_pos ω h0
      obtain ⟨n, hn⟩ := lt_omega0.1 (div_opow_log_lt α one_lt_omega0)
      have hr : α % ω ^ e < ω ^ e := mod_lt α (opow_pos e omega0_pos).ne'
      have hdec : ω ^ e * n + α % ω ^ e = α := by rw [← hn]; exact div_add_mod α (ω ^ e)
      have he : e < α := by
        refine lt_of_le_of_ne (log_le_self ω α) fun h => heps ?_
        apply le_antisymm
        · have := opow_log_le_self ω h0; change ω ^ e ≤ α at this; rwa [h] at this
        · exact right_le_opow α one_lt_omega0
      have hrα : α % ω ^ e < α := lt_of_lt_of_le hr (opow_log_le_self ω h0)
      obtain ⟨ce, ge, ve⟩ := ih _ he (he.trans hα)
      obtain ⟨cr, gr, vr⟩ := ih _ hrα (hrα.trans hα)
      have npos : 0 < n := by rw [hn] at hpos; exact_mod_cast hpos
      refine ⟨.node ce n cr, good_node.2 ⟨ge, gr, npos, by rw [vr, ve]; exact hr, ?_⟩,
        by rw [eval_node, ve, vr, hdec]⟩
      rintro ⟨hat, h1, hr0⟩
      have fix := (epsilon_iff_atom (pre_of_good ge)).2 hat
      subst h1 hr0
      rw [ve] at fix
      rw [eval_zero] at vr
      have : α = e := by rw [← hdec, ← vr, Nat.cast_one, mul_one, add_zero, fix]
      exact he.ne this.symm

/-- The values of the normal forms are exactly the ordinals below the small Veblen ordinal. -/
theorem range_iff (α : O) : α < smallVeblenOrdinal ↔ ∃ c : Code, c.Good ∧ eval c = α :=
  ⟨surj α, fun ⟨c, hc, e⟩ => e ▸ eval_lt_svo c hc⟩

/-- Every ordinal below the small Veblen ordinal has exactly one normal form. -/
theorem existsUnique {α : O} (hα : α < smallVeblenOrdinal) :
    ∃! c : Code, c.Good ∧ eval c = α := by
  obtain ⟨c, hc, e⟩ := surj α hα
  exact ⟨c, ⟨hc, e⟩, fun d ⟨hd, e'⟩ => ((eq_spec hd hc).1 (e'.trans e.symm))⟩

/-- `eval` is an order isomorphism from the normal forms, ordered by the executable `less`,
onto the ordinals below the small Veblen ordinal. -/
noncomputable def orderIso :
    {c : Code // c.Good} ≃ Set.Iio (smallVeblenOrdinal : O) where
  toFun c := ⟨eval c.1, eval_lt_svo c.1 c.2⟩
  invFun α := ⟨(surj α.1 α.2).choose, (surj α.1 α.2).choose_spec.1⟩
  left_inv c := by
    apply Subtype.ext
    have h := (surj (eval c.1) (eval_lt_svo c.1 c.2)).choose_spec
    exact (eq_spec h.1 c.2).1 h.2
  right_inv α := by
    apply Subtype.ext
    exact (surj α.1 α.2).choose_spec.2

theorem orderIso_less {a b : {c : Code // c.Good}} :
    less a.1 b.1 = true ↔ orderIso a < orderIso b :=
  less_spec a.2 b.2

end LogicUnity.CrossRepo.FiniteArityVeblenSurj

#print axioms LogicUnity.CrossRepo.FiniteArityVeblenSurj.exists_nf
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenSurj.surj
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenSurj.range_iff
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenSurj.existsUnique
#print axioms LogicUnity.CrossRepo.FiniteArityVeblenSurj.orderIso_less
