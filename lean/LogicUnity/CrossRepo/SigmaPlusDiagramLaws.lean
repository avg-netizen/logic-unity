import LogicUnity.CrossRepo.SigmaPlusDiagramInterp

/-! # Laws of the Σ₁⁺ diagram D⁺ on the ordinals

* Σ₁⁺ maps of views fix `0` and commute with `+1` (`map_zero`, `map_succ`);
  hence the head of every fact is a nonzero multiple of `ω` (`fact_head_dvd`).
* No fact has top below `ω+2`; `[ω,ω+1,ω+2]/1` is a fact (`wave_omega`) and
  `[ω,ω+1,ω+2]/2` is **not** (`not_fact_omega_two`): the high view at
  `ω+2` shows the step-one wave at its cap, which has no preimage.
* Preemption (`preemption`): the head of a nonterminal fact of step at
  least two is the top of step-two three-entry facts with heads cofinal
  below it.
* A limit of nonzero multiples of `ω^k` is a nonzero multiple of
  `ω^(k+1)` (`dvd_of_cofinal`). With preemption: nonterminal high heads
  are multiples of `ω^2`; the head of a suitable five-entry step-two fact
  is a nonzero multiple of `ω^4` (`suitable_head_dvd`), so at least `ω^4`. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram

open ReflectionCompletion Ordinal Order

section General

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- Everything a fact provides, in one place. -/
theorem fact_unpack {xs : List Ω} {l : ℕ} (A : Fact xs l) :
    ∃ a e c, xs.head? = some a ∧ xs.getLast? = some c ∧
      xs[xs.length - 1 - l]? = some e ∧ a ≤ e ∧ e < c ∧ Shape xs l ∧ 3 ≤ xs.length ∧
      ∃ f : Map Fact e c (l != 1), Pins f.fn a xs l := by
  obtain ⟨sh, len⟩ := fact_shape A
  obtain ⟨c, hc⟩ : ∃ c, xs.getLast? = some c := by
    cases eq : xs.getLast? with
    | some c => exact ⟨c, rfl⟩
    | none => simp [List.getLast?_eq_none_iff.mp eq] at len
  obtain ⟨_, _, a, e, hd, he, ec, f, pins⟩ := (fact_iff_candidate hc).1 A
  have h0 : xs[0]? = some a := by rwa [← List.head?_eq_getElem?]
  have ae : a ≤ e := by
    obtain ⟨b0, v0⟩ := List.getElem?_eq_some_iff.mp h0
    obtain ⟨be, ve⟩ := List.getElem?_eq_some_iff.mp he
    rw [← v0, ← ve]
    rcases Nat.eq_zero_or_pos (xs.length - 1 - l) with z | p
    · simp only [z]; exact le_rfl
    · exact (List.pairwise_iff_getElem.mp sh.1 0 _ b0 be p).le
  exact ⟨a, e, c, hd, hc, he, ae, ec, sh, len, f, pins⟩

omit [WellFoundedLT Ω] in
theorem lt_of_idx {xs : List Ω} (sorted : xs.Pairwise (· < ·)) {i j : ℕ} {x y : Ω}
    (hx : xs[i]? = some x) (hy : xs[j]? = some y) (ij : i < j) : x < y := by
  obtain ⟨bi, vi⟩ := List.getElem?_eq_some_iff.mp hx
  obtain ⟨bj, vj⟩ := List.getElem?_eq_some_iff.mp hy
  rw [← vi, ← vj]
  exact List.pairwise_iff_getElem.mp sorted i j bi bj ij

end General

/-! ## Σ₁⁺ maps of ordinal views -/

section Maps

private theorem zle (x : Ordinal.{0}) : (0 : Ordinal) ≤ x := zero_le

variable {e c : Ordinal.{0}} {R₀ : Data (Point e)} {R₁ : Data (Point c)}

theorem map_zero (f : PosMap R₀ R₁) : (f.fn ⟨0, zle e⟩).val = 0 := by
  classical
  by_contra ne
  let z : Point c := ⟨0, zle c⟩
  have pos : z < f.fn ⟨0, zle e⟩ :=
    show (0 : Ordinal) < (f.fn ⟨0, zle e⟩).val from lt_of_le_of_ne (zle _) (Ne.symm ne)
  obtain ⟨h, hm, hp, -⟩ := f.back {z, f.fn ⟨0, zle e⟩}
  have h1 : h (f.fn ⟨0, zle e⟩) = ⟨0, zle e⟩ := hp _ (by simp) _ rfl
  have lt := hm z (by simp) _ (by simp) pos
  rw [h1] at lt
  exact not_lt_of_ge (zle (h z).val) lt

theorem map_succ (f : PosMap R₀ R₁) {u : Ordinal} (hu : u + 1 ≤ e) :
    (f.fn ⟨u+1,hu⟩).val = (f.fn ⟨u,(lt_add_one u).le.trans hu⟩).val + 1 := by
  classical
  let a : Point e := ⟨u,(lt_add_one u).le.trans hu⟩
  let b : Point e := ⟨u+1,hu⟩
  have ab : (f.fn a).val < (f.fn b).val := f.mono (show a < b from lt_add_one u)
  apply le_antisymm _ (add_one_le_iff.mpr ab)
  apply le_of_not_gt
  intro gap
  let x : Point c := ⟨(f.fn a).val + 1, gap.le.trans (f.fn b).prop⟩
  obtain ⟨h, hm, hp, -⟩ := f.back {f.fn a, x, f.fn b}
  have ha : h (f.fn a) = a := hp _ (by simp) _ rfl
  have hb : h (f.fn b) = b := hp _ (by simp) _ rfl
  have l1 := hm _ (by simp) x (by simp) (show (f.fn a).val < x.val from lt_add_one _)
  have l2 := hm x (by simp) _ (by simp) (show x < f.fn b from gap)
  rw [ha] at l1
  rw [hb] at l2
  have l1' : u + 1 ≤ (h x).val := add_one_le_iff.mpr l1
  exact not_lt_of_ge l1' l2

end Maps

/-! ## Heads, tops and the first facts -/

/-- The head of every fact is moved, hence nonzero and not a successor. -/
theorem fact_head_limit {xs : List Ordinal.{0}} {l : ℕ} (A : Fact xs l) {a : Ordinal}
    (hd : xs.head? = some a) : a ≠ 0 ∧ ∀ s, a ≠ s + 1 := by
  obtain ⟨a', e, c, hd', _, _, ae, _, sh, _, f, pins⟩ := fact_unpack A
  have aa : a' = a := Option.some.inj (hd'.symm.trans hd)
  subst aa
  have h0 : xs[0]? = some a' := by rwa [← List.head?_eq_getElem?]
  obtain ⟨sorted, lpos, llt⟩ := sh
  have hl : xs[l]? = some xs[l] := List.getElem?_eq_getElem llt
  have move : (f.fn ⟨a', ae⟩).val = xs[l] := pins.row 0 _ _ h0 (by simp [hl])
  have ab : a' < xs[l] := lt_of_idx sorted h0 hl lpos
  refine ⟨?_, ?_⟩
  · rintro rfl
    have z := map_zero f
    rw [move] at z
    exact (ne_of_gt ab) z
  · rintro s rfl
    have fs : (f.fn ⟨s, (lt_add_one s).le.trans ae⟩).val = s := pins.fixed _ (lt_add_one s)
    have := map_succ f ae
    rw [move, fs] at this
    exact (ne_of_gt ab) this

theorem fact_head_dvd {xs : List Ordinal.{0}} {l : ℕ} (A : Fact xs l) {a : Ordinal}
    (hd : xs.head? = some a) : a ≠ 0 ∧ ω ∣ a := by
  obtain ⟨n0, ns⟩ := fact_head_limit A hd
  refine ⟨n0, isSuccPrelimit_iff_omega0_dvd.mp ?_⟩
  rw [isSuccPrelimit_iff_succ_ne]
  intro b hb
  rw [succ_eq_add_one] at hb
  exact ns b hb.symm

theorem two_eq : (ω : Ordinal.{0}) + 2 = ω + 1 + 1 := by
  rw [add_assoc, one_add_one_eq_two]

/-- No fact ends below `ω+2`. -/
theorem fact_top_ge {xs : List Ordinal.{0}} {l : ℕ} (A : Fact xs l) {c : Ordinal}
    (hc : xs.getLast? = some c) : ω + 2 ≤ c := by
  obtain ⟨a, _, c', hd, hc', _, _, _, sh, len, _⟩ := fact_unpack A
  have cc : c' = c := Option.some.inj (hc'.symm.trans hc)
  subst cc
  obtain ⟨n0, dv⟩ := fact_head_dvd A hd
  have wa : ω ≤ a := Ordinal.le_of_dvd n0 dv
  have h0 : xs[0]? = some a := by rwa [← List.head?_eq_getElem?]
  have h1 : xs[1]? = some xs[1] := List.getElem?_eq_getElem (by omega)
  have hl : xs[xs.length - 1]? = some c' := by
    rw [List.getLast?_eq_getElem?] at hc'; exact hc'
  have a1 := lt_of_idx sh.1 h0 h1 (by omega)
  have c1 := lt_of_idx sh.1 h1 hl (by omega)
  rw [two_eq]
  calc ω + 1 + 1 ≤ a + 1 + 1 := add_le_add_left (add_le_add_left wa 1) 1
    _ ≤ xs[1] + 1 := add_le_add_left (add_one_le_iff.mpr a1) 1
    _ ≤ c' := add_one_le_iff.mpr c1

/-- Any view capped at most at `ω+2` shows no row in the low mode, and
any view capped below `ω+2` shows no row at all. -/
theorem view_empty {d : Ordinal.{0}} {high : Bool} {zs : List (Point d)} {l : ℕ}
    (v : view Fact d high zs l) (small : d < ω + 2 ∨ (d ≤ ω + 2 ∧ high = false)) : False := by
  obtain ⟨A, mask⟩ := v
  obtain ⟨_, len⟩ := fact_shape A
  obtain ⟨c, hc⟩ : ∃ c, (zs.map Subtype.val).getLast? = some c := by
    cases eq : (zs.map Subtype.val).getLast? with
    | some c => exact ⟨c, rfl⟩
    | none => simp [List.getLast?_eq_none_iff.mp eq] at len
  have top := fact_top_ge A hc
  have mem := List.mem_of_getLast? hc
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp mem
  rcases small with lt | ⟨le, low⟩
  · exact absurd (top.trans w.prop) (not_le.mpr lt)
  · rcases mask with inside | ⟨hi, _⟩
    · exact absurd (top.trans_lt ((inside w hw).trans_le le)) (lt_irrefl _)
    · rw [low] at hi; exact Bool.false_ne_true hi

theorem exists_nat_bound {d : Ordinal.{0}} (F : Finset (Point d)) :
    ∃ N : ℕ, ∀ y ∈ F, y.val < ω → y.val < N := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert y F _ ih =>
    obtain ⟨N, hN⟩ := ih
    by_cases hy : y.val < ω
    · obtain ⟨k, hk⟩ := lt_omega0.mp hy
      refine ⟨max N (k+1), ?_⟩
      intro z hz zw
      rcases Finset.mem_insert.mp hz with rfl | hz
      · rw [hk]; exact_mod_cast (lt_of_lt_of_le (Nat.lt_succ_self k) (le_max_right _ _))
      · exact (hN z hz zw).trans_le (by exact_mod_cast le_max_left _ _)
    · refine ⟨N, ?_⟩
      intro z hz zw
      rcases Finset.mem_insert.mp hz with rfl | hz
      · exact absurd zw hy
      · exact hN z hz zw

private theorem le_two_cases {y : Ordinal.{0}} (hy : y ≤ ω + 2) (big : ¬ y < ω) :
    y = ω ∨ y = ω + 1 ∨ y = ω + 2 := by
  rw [two_eq] at hy ⊢
  rcases lt_or_eq_of_le hy with lt | eq
  · have h1 : y ≤ ω + 1 := lt_add_one_iff.mp lt
    rcases lt_or_eq_of_le h1 with lt' | eq'
    · exact Or.inl (le_antisymm (lt_add_one_iff.mp lt') (not_lt.mp big))
    · exact Or.inr (Or.inl eq')
  · exact Or.inr (Or.inr eq)

/-- The shift that witnesses the first wave. -/
noncomputable def waveFn (x : Point (ω + 1 : Ordinal.{0})) : Point (ω + 2 : Ordinal.{0}) :=
  ⟨if x.val < ω then x.val else x.val + 1, by
    split_ifs with h
    · exact h.le.trans (le_self_add)
    · have := add_le_add_left (show x.val ≤ ω + 1 from x.prop) 1
      rw [two_eq]; exact this⟩

theorem waveFn_mono : StrictMono waveFn := by
  intro x y xy
  change (if x.val < ω then x.val else x.val + 1) < (if y.val < ω then y.val else y.val + 1)
  have xy' : x.val < y.val := xy
  split_ifs with hx hy hy
  · exact xy'
  · exact (hx.trans_le (not_lt.mp hy)).trans (lt_add_one _)
  · exact absurd (xy'.trans hy) hx
  · exact (add_one_le_iff.mpr xy').trans_lt (lt_add_one _)


private theorem wave_lt (y : Point (ω + 2 : Ordinal.{0})) (h : y.val < ω) : y.val ≤ ω + 1 :=
  h.le.trans (le_self_add)

/-- Pullback of the first wave; `N` bounds the finite points of the test. -/
noncomputable def waveBack (N : ℕ) (y : Point (ω + 2 : Ordinal.{0})) : Point (ω + 1 : Ordinal.{0}) :=
  if h : y.val < ω then ⟨y.val, show y.val ≤ ω + 1 from h.le.trans le_self_add⟩
  else if y.val = ω then ⟨N, show (N : Ordinal.{0}) ≤ ω + 1 from (natCast_lt_omega0 N).le.trans le_self_add⟩
  else if y.val = ω + 1 then ⟨ω, show (ω : Ordinal.{0}) ≤ ω + 1 from le_self_add⟩
  else ⟨ω + 1, show (ω + 1 : Ordinal.{0}) ≤ ω + 1 from le_rfl⟩

private theorem waveBack_small (N : ℕ) (y : Point (ω + 2 : Ordinal.{0})) (hy : y.val ≤ ω) :
    (waveBack N y).val < ω := by
  unfold waveBack
  by_cases h : y.val < ω
  · rw [dif_pos h]; exact h
  · rw [dif_neg h, if_pos (le_antisymm hy (not_lt.mp h))]
    exact natCast_lt_omega0 N

private theorem waveBack_le (N : ℕ) (y : Point (ω + 2 : Ordinal.{0})) (hy : y.val ≤ ω + 1) :
    (waveBack N y).val ≤ ω := by
  rcases lt_or_eq_of_le hy with lt | eq
  · exact (waveBack_small N y (lt_add_one_iff.mp lt)).le
  · have n1 : ¬ y.val < ω := by rw [eq]; exact not_lt.mpr le_self_add
    have n2 : y.val ≠ ω := by rw [eq]; exact ne_of_gt (lt_add_one _)
    unfold waveBack
    rw [dif_neg n1, if_neg n2, if_pos eq]

noncomputable def waveMap : Map Fact (ω + 1 : Ordinal.{0}) (ω + 2) false where
  fn := waveFn
  mono := waveFn_mono
  fwd := by
    intro zs l v
    exact (view_empty v (Or.inr ⟨by rw [two_eq]; exact (lt_add_one _).le, rfl⟩)).elim
  back := by
    classical
    intro F
    obtain ⟨N, hN⟩ := exists_nat_bound F
    refine ⟨waveBack N, ?_, ?_, ?_⟩
    · intro x hx y hy xy
      have xy' : x.val < y.val := xy
      change (waveBack N x).val < (waveBack N y).val
      by_cases hy0 : y.val < ω
      · have hx0 : x.val < ω := xy'.trans hy0
        unfold waveBack
        rw [dif_pos hx0, dif_pos hy0]
        exact xy'
      rcases le_two_cases y.prop hy0 with e1 | e2 | e3
      · have hx0 : x.val < ω := lt_of_lt_of_eq xy' e1
        have vy : (waveBack N y).val = N := by
          unfold waveBack; rw [dif_neg hy0, if_pos e1]
        have vx : (waveBack N x).val = x.val := by
          unfold waveBack; rw [dif_pos hx0]
        rw [vx, vy]
        exact hN x hx hx0
      · have vy : (waveBack N y).val = ω := by
          have n2 : y.val ≠ ω := by rw [e2]; exact ne_of_gt (lt_add_one _)
          unfold waveBack; rw [dif_neg hy0, if_neg n2, if_pos e2]
        rw [vy]
        exact waveBack_small N x (lt_add_one_iff.mp (lt_of_lt_of_eq xy' e2))
      · have vy : (waveBack N y).val = ω + 1 := by
          have n2 : y.val ≠ ω := by
            rw [e3]; exact ne_of_gt (lt_of_lt_of_le (lt_add_one _) (by rw [two_eq]; exact le_self_add))
          have n3 : y.val ≠ ω + 1 := by rw [e3, two_eq]; exact ne_of_gt (lt_add_one _)
          unfold waveBack; rw [dif_neg hy0, if_neg n2, if_neg n3]
        rw [vy]
        have : x.val ≤ ω + 1 := by
          exact lt_add_one_iff.mp (lt_of_lt_of_eq (lt_of_lt_of_eq xy' e3) two_eq)
        exact (waveBack_le N x this).trans_lt (lt_add_one _)
    · intro y _ p hp
      apply Subtype.ext
      have hp' : (waveFn p).val = y.val := congrArg Subtype.val hp
      change (if p.val < ω then p.val else p.val + 1) = y.val at hp'
      by_cases h : p.val < ω
      · rw [if_pos h] at hp'
        unfold waveBack
        rw [dif_pos (hp' ▸ h)]
        exact hp'.symm
      · rw [if_neg h] at hp'
        have pp : p.val ≤ ω + 1 := p.prop
        have n1 : ¬ y.val < ω := by rw [← hp']; exact fun q => h ((lt_add_one _).trans q)
        have n2 : y.val ≠ ω := by
          rw [← hp']; exact ne_of_gt ((not_lt.mp h).trans_lt (lt_add_one _))
        rcases lt_or_eq_of_le pp with lt | eq
        · have pw : p.val = ω := le_antisymm (lt_add_one_iff.mp lt) (not_lt.mp h)
          have e2 : y.val = ω + 1 := by rw [← hp', pw]
          unfold waveBack
          rw [dif_neg n1, if_neg n2, if_pos e2]
          exact pw.symm
        · have n3 : y.val ≠ ω + 1 := by rw [← hp', eq]; exact ne_of_gt (lt_add_one _)
          unfold waveBack
          rw [dif_neg n1, if_neg n2, if_neg n3]
          exact eq.symm
    · intro zs l v _
      exact (view_empty v (Or.inr ⟨le_rfl, rfl⟩)).elim

/-- **The first wave.** `[ω, ω+1, ω+2]` is a step-one fact. -/
theorem wave_omega : Fact [(ω : Ordinal.{0}), ω + 1, ω + 2] 1 := by
  have h1 : (ω : Ordinal.{0}) < ω + 1 := lt_add_one _
  have h2 : (ω : Ordinal.{0}) + 1 < ω + 2 := by rw [two_eq]; exact lt_add_one _
  apply (fact_iff_candidate (show [(ω : Ordinal.{0}), ω + 1, ω + 2].getLast? = some (ω + 2) from rfl)).2
  change candidate Fact (ω + 2) [ω, ω + 1, ω + 2] 1 false
  refine ⟨⟨by simp [h1, h2, h1.trans h2], by decide, by simp⟩, by simp, ω, ω + 1, rfl, rfl, h2,
    waveMap, ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    change (if x.val < ω then x.val else x.val + 1) = x.val
    rw [if_pos hx]
  · intro i x y hx hy
    change (if x.val < ω then x.val else x.val + 1) = y
    have ib := (List.getElem?_eq_some_iff.mp hy).1
    simp only [List.length_cons, List.length_nil] at ib
    have i2 : i < 2 := by omega
    interval_cases i
    · have ex : x.val = ω := Option.some.inj hx.symm
      have ey : y = ω + 1 := (Option.some.inj hy).symm
      rw [ex, ey, if_neg (lt_irrefl _)]
    · have ex : x.val = ω + 1 := Option.some.inj hx.symm
      have ey : y = ω + 2 := (Option.some.inj hy).symm
      rw [ex, ey, if_neg (not_lt.mpr le_self_add), two_eq]
  · change (if (ω : Ordinal) + 1 < ω then (ω : Ordinal) + 1 else ω + 1 + 1) = ω + 2
    rw [if_neg (not_lt.mpr le_self_add), two_eq]

/-- **No step-two fact at the first wave.** The high view at `ω+2` shows the
wave `[ω,ω+1,ω+2]/1` at its cap; the pin `ω+2 ↦ ω` would need a step-one fact
ending at `ω`, and none exists. -/
theorem not_fact_omega_two : ¬ Fact [(ω : Ordinal.{0}), ω + 1, ω + 2] 2 := by
  classical
  intro A
  obtain ⟨a, e, c, _, hc, he, _, _, _, _, f, pins⟩ := fact_unpack A
  have ee : e = ω := by simpa using he.symm
  have cc : c = ω + 2 := by simpa using hc.symm
  subst ee
  subst cc
  let F : Finset Ordinal.{0} := {ω, ω + 1, ω + 2}
  have bounded : ∀ x ∈ F, x ≤ ω + 2 := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact le_self_add
    · rw [two_eq]; exact (lt_add_one _).le
    · exact le_rfl
  obtain ⟨h, _, _, hp, hr⟩ := back_ambient f F bounded
  have top : h (ω + 2) = ω := hp _ (by simp [F]) ⟨ω, show (ω : Ordinal.{0}) ≤ ω from le_rfl⟩ pins.cap
  have vis : Vis Fact (ω + 2) ((2 : ℕ) != 1) [ω, ω + 1, ω + 2] 1 :=
    ⟨wave_omega, Or.inr ⟨rfl, rfl⟩⟩
  have out := (hr _ 1 (by intro y hy; simpa [F] using hy) vis).1
  simp only [List.map_cons, List.map_nil, top] at out
  have := fact_top_ge out (by rfl)
  exact absurd this (not_le.mpr (by rw [two_eq]; exact (lt_add_one _).trans (lt_add_one _)))

/-! ## Preemption and the overlap chain (any well-order) -/

section Chain

variable {Ω : Type*} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The three-entry step-two fact obtained by clipping a high map at its
head. -/
theorem clip_head_fact {a e c b z : Ω} (f : Map Fact e c true) (ae : a ≤ e)
    (fixed : ∀ x : Point e, x.val < a → (f.fn x).val = x.val)
    (move : (f.fn ⟨a, ae⟩).val = b) (az : a < z) (zb : z < b) : Fact [a, z, b] 2 := by
  apply (fact_iff_candidate (show [a, z, b].getLast? = some b from rfl)).2
  change candidate Fact b [a, z, b] 2 true
  refine ⟨⟨by simp [az, zb, az.trans zb], by decide, by simp⟩, by simp, a, a, rfl, rfl,
    az.trans zb, clip f ⟨a, ae⟩ b move true, ⟨?_, ?_, ?_⟩⟩
  · intro x hx
    exact fixed (lift ⟨a, ae⟩ x) hx
  · intro i x y hx hy
    have ib := (List.getElem?_eq_some_iff.mp hy).1
    simp only [List.length_cons, List.length_nil] at ib
    have i0 : i = 0 := by omega
    subst i0
    have ex : x.val = a := Option.some.inj hx.symm
    have ey : y = b := (Option.some.inj hy).symm
    have : lift ⟨a, ae⟩ x = ⟨a, ae⟩ := Subtype.ext ex
    rw [clip_apply, this, move, ey]
  · exact move

/-- **Preemption in D⁺.** The head of a nonterminal fact of step at least
two is the top of step-two three-entry facts whose heads are cofinal
below it. -/
theorem preemption {xs : List Ω} {l : ℕ} (A : Fact xs l) (l2 : 2 ≤ l)
    (nonterminal : l + 1 < xs.length) {a : Ω} (hd : xs.head? = some a) :
    ∀ u < a, ∃ y z, u < y ∧ y < z ∧ z < a ∧ Fact [y, z, a] 2 := by
  classical
  intro u ua
  obtain ⟨a', e, c, hd', hc, _, ae, _, ⟨sorted, lpos, llt⟩, len, f, pins⟩ := fact_unpack A
  have aa : a' = a := Option.some.inj (hd'.symm.trans hd)
  subst aa
  have hb : (l != 1) = true := bne_iff_ne.mpr (by omega)
  revert f pins
  rw [hb]
  intro f pins
  have h0 : xs[0]? = some a' := by rwa [← List.head?_eq_getElem?]
  have h1 : xs[1]? = some xs[1] := List.getElem?_eq_getElem (by omega)
  have hl : xs[l]? = some xs[l] := List.getElem?_eq_getElem llt
  have hlast : xs[xs.length - 1]? = some c := by rw [List.getLast?_eq_getElem?] at hc; exact hc
  have az := lt_of_idx sorted h0 h1 (by omega)
  have zb := lt_of_idx sorted h1 hl (by omega)
  have bc := lt_of_idx sorted hl hlast (by omega)
  have move : (f.fn ⟨a', ae⟩).val = xs[l] := pins.row 0 _ _ h0 (by simp [hl])
  have T := clip_head_fact f ae pins.fixed move az zb
  let F : Finset Ω := {u, a', xs[1], xs[l]}
  have bounded : ∀ x ∈ F, x ≤ c := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact (ua.trans (az.trans (zb.trans bc))).le
    · exact (az.trans (zb.trans bc)).le
    · exact (zb.trans bc).le
    · exact bc.le
  obtain ⟨h, _, hm, hp, hr⟩ := back_ambient f F bounded
  have hu : h u = u := hp u (by simp [F]) ⟨u, (ua.le.trans ae)⟩ (pins.fixed _ ua)
  have hbv : h xs[l] = a' := hp _ (by simp [F]) ⟨a', ae⟩ move
  have vis : Vis Fact c true [a', xs[1], xs[l]] 2 := by
    refine ⟨T, Or.inl ?_⟩
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl
    · exact az.trans (zb.trans bc)
    · exact zb.trans bc
    · exact bc
  have sub : ∀ y ∈ [a', xs[1], xs[l]], y ∈ F := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> simp [F]
  have out := (hr _ 2 sub vis).1
  simp only [List.map_cons, List.map_nil, hbv] at out
  have o1 := hm u (by simp [F]) a' (by simp [F]) ua
  have o2 := hm a' (by simp [F]) xs[1] (by simp [F]) az
  have o3 := hm xs[1] (by simp [F]) xs[l] (by simp [F]) zb
  rw [hu] at o1
  rw [hbv] at o3
  exact ⟨h a', h xs[1], o1, o2, o3, out⟩

/-- A suitable five-entry step-two fact yields cofinally many nonterminal
four-entry facts ending at `a, a₁`. -/
theorem suitable_cofinal {a a₁ e e₁ c : Ω} (S : Fact [a, a₁, e, e₁, c] 2) :
    Fact [a, a₁, e, e₁] 2 ∧
    ∀ u < a, ∃ y z, u < y ∧ y < z ∧ z < a ∧ Fact [y, z, a, a₁] 2 := by
  classical
  obtain ⟨a', e', c', hd, hc, he, ae, _, ⟨sorted, _, _⟩, _, f, pins⟩ := fact_unpack S
  have aa : a = a' := Option.some.inj hd
  have ee : e = e' := Option.some.inj he
  have cc : c = c' := Option.some.inj hc
  subst aa ee cc
  revert f pins
  rw [show ((2 : ℕ) != 1) = true from rfl]
  intro f pins
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at sorted
  obtain ⟨⟨a1, _, _, ac⟩, ⟨a1e, a1e1, a1c⟩, ⟨ee1, ec⟩, ⟨e1c, _⟩⟩ := sorted
  have a1le : a₁ ≤ e := a1e.le
  have m0 : (f.fn ⟨a, ae⟩).val = e := pins.row 0 _ _ rfl rfl
  have m1 : (f.fn ⟨a₁, a1le⟩).val = e₁ := pins.row 1 _ _ rfl rfl
  -- the clip at `a₁`
  have T : Fact [a, a₁, e, e₁] 2 := by
    apply (fact_iff_candidate (show [a, a₁, e, e₁].getLast? = some e₁ from rfl)).2
    change candidate Fact e₁ [a, a₁, e, e₁] 2 true
    refine ⟨⟨by simp [a1, a1e, a1e1, ee1, a1.trans a1e, a1.trans a1e1], by decide, by simp⟩,
      by simp, a, a₁, rfl, rfl, a1e1, clip f ⟨a₁, a1le⟩ e₁ m1 true, ⟨?_, ?_, ?_⟩⟩
    · intro x hx
      exact pins.fixed (lift ⟨a₁, a1le⟩ x) hx
    · intro i x y hx hy
      have ib := (List.getElem?_eq_some_iff.mp hy).1
      simp only [List.length_cons, List.length_nil] at ib
      have i2 : i < 2 := by omega
      rw [clip_apply]
      interval_cases i
      · have : lift ⟨a₁, a1le⟩ x = ⟨a, ae⟩ := Subtype.ext (Option.some.inj hx.symm)
        rw [this, m0]; exact Option.some.inj hy
      · have : lift ⟨a₁, a1le⟩ x = ⟨a₁, a1le⟩ := Subtype.ext (Option.some.inj hx.symm)
        rw [this, m1]; exact Option.some.inj hy
    · exact m1
  refine ⟨T, ?_⟩
  intro u ua
  let F : Finset Ω := {u, a, a₁, e, e₁}
  have bounded : ∀ x ∈ F, x ≤ c := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact (ua.trans ac).le
    · exact ac.le
    · exact a1c.le
    · exact ec.le
    · exact e1c.le
  obtain ⟨h, _, hm, hp, hr⟩ := back_ambient f F bounded
  have hu : h u = u := hp u (by simp [F]) ⟨u, (ua.le.trans ae)⟩ (pins.fixed _ ua)
  have he' : h e = a := hp _ (by simp [F]) ⟨a, ae⟩ m0
  have he1 : h e₁ = a₁ := hp _ (by simp [F]) ⟨a₁, a1le⟩ m1
  have vis : Vis Fact c true [a, a₁, e, e₁] 2 := by
    refine ⟨T, Or.inl ?_⟩
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact ac
    · exact a1c
    · exact ec
    · exact e1c
  have sub : ∀ y ∈ [a, a₁, e, e₁], y ∈ F := by
    intro y hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl <;> simp [F]
  have out := (hr _ 2 sub vis).1
  simp only [List.map_cons, List.map_nil, he', he1] at out
  have o1 := hm u (by simp [F]) a (by simp [F]) ua
  have o2 := hm a (by simp [F]) a₁ (by simp [F]) a1
  have o3 := hm a₁ (by simp [F]) e (by simp [F]) a1e
  rw [hu] at o1
  rw [he'] at o3
  exact ⟨h a, h a₁, o1, o2, o3, out⟩

/-- Each of those four-entry facts reflects, below its own head, a
nonterminal four-entry fact. The source is a nonterminal fact strictly
inside `(y, a)`, obtained by pulling the overlap back over itself. -/
theorem suitable_member_reflects {a a₁ e e₁ c y z : Ω} (S : Fact [a, a₁, e, e₁, c] 2)
    (M : Fact [y, z, a, a₁] 2) :
    ∀ u < y, ∃ p q r s, u < p ∧ p < y ∧ Fact [p, q, r, s] 2 := by
  classical
  intro u uy
  obtain ⟨T, cof⟩ := suitable_cofinal S
  -- data of the suitable fact
  obtain ⟨a', e', c', hd, hc, he, ae, _, ⟨sorted, _, _⟩, _, f, pins⟩ := fact_unpack S
  have aa : a = a' := Option.some.inj hd
  have ee : e = e' := Option.some.inj he
  have cc : c = c' := Option.some.inj hc
  subst aa ee cc
  revert f pins
  rw [show ((2 : ℕ) != 1) = true from rfl]
  intro f pins
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at sorted
  obtain ⟨⟨a1, _, _, ac⟩, ⟨a1e, _, a1c⟩, ⟨ee1, ec⟩, ⟨e1c, _⟩⟩ := sorted
  have a1le : a₁ ≤ e := a1e.le
  have m0 : (f.fn ⟨a, ae⟩).val = e := pins.row 0 _ _ rfl rfl
  have m1 : (f.fn ⟨a₁, a1le⟩).val = e₁ := pins.row 1 _ _ rfl rfl
  -- data of the member fact
  obtain ⟨y', z', a'', hd2, hc2, he2, yz, _, ⟨sorted2, _, _⟩, _, g, pins2⟩ := fact_unpack M
  have yy : y = y' := Option.some.inj hd2
  have zz : z = z' := Option.some.inj he2
  have a1a1 : a₁ = a'' := Option.some.inj hc2
  subst yy zz a1a1
  revert g pins2
  rw [show ((2 : ℕ) != 1) = true from rfl]
  intro g pins2
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
    forall_eq, List.Pairwise.nil, and_true] at sorted2
  obtain ⟨⟨_, ya, _⟩, ⟨_, _⟩, _⟩ := sorted2
  have g0 : (g.fn ⟨y, yz⟩).val = a := pins2.row 0 _ _ rfl rfl
  -- a later member above `y`
  obtain ⟨y₂, z₂, yy₂, y₂z₂, z₂a, M₂⟩ := cof y ya
  -- pull `M₂` and `T` back along the overlap: a nonterminal fact inside `(y, a)`
  let F : Finset Ω := {y₂, z₂, a, a₁, e, e₁}
  have bounded : ∀ x ∈ F, x ≤ c := by
    intro x hx
    simp only [F, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (y₂z₂.trans (z₂a.trans ac)).le
    · exact (z₂a.trans ac).le
    · exact ac.le
    · exact a1c.le
    · exact ec.le
    · exact e1c.le
  obtain ⟨h, _, hm, hp, hr⟩ := back_ambient f F bounded
  have hy₂ : h y₂ = y₂ :=
    hp _ (by simp [F]) ⟨y₂, (y₂z₂.trans z₂a).le.trans ae⟩ (pins.fixed _ (y₂z₂.trans z₂a))
  have hz₂ : h z₂ = z₂ := hp _ (by simp [F]) ⟨z₂, z₂a.le.trans ae⟩ (pins.fixed _ z₂a)
  have he' : h e = a := hp _ (by simp [F]) ⟨a, ae⟩ m0
  have he1 : h e₁ = a₁ := hp _ (by simp [F]) ⟨a₁, a1le⟩ m1
  have vis : Vis Fact c true [y₂, z₂, a, a₁] 2 := by
    refine ⟨M₂, Or.inl ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact y₂z₂.trans (z₂a.trans ac)
    · exact z₂a.trans ac
    · exact ac
    · exact a1c
  have sub : ∀ x ∈ [y₂, z₂, a, a₁], x ∈ F := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [F]
  have inner := (hr _ 2 sub vis).1
  simp only [List.map_cons, List.map_nil, hy₂, hz₂] at inner
  have o1 := hm z₂ (by simp [F]) a (by simp [F]) z₂a
  have o2 := hm a (by simp [F]) a₁ (by simp [F]) a1
  have o3 := hm a₁ (by simp [F]) e (by simp [F]) a1e
  rw [hz₂] at o1
  rw [he'] at o3
  -- `inner : Fact [y₂, z₂, h a, h a₁] 2`, all of it in `(y, a)`
  let G : Finset Ω := {u, y₂, z₂, h a, h a₁, a}
  have boundedG : ∀ x ∈ G, x ≤ a₁ := by
    intro x hx
    simp only [G, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (uy.trans (ya.trans a1)).le
    · exact (y₂z₂.trans (z₂a.trans a1)).le
    · exact (z₂a.trans a1).le
    · exact (o2.trans (o3.trans a1)).le
    · exact (o3.trans a1).le
    · exact a1.le
  obtain ⟨k, _, km, kp, kr⟩ := back_ambient g G boundedG
  have ku : k u = u := kp u (by simp [G]) ⟨u, (uy.le.trans yz)⟩ (pins2.fixed _ uy)
  have ka : k a = y := kp _ (by simp [G]) ⟨y, yz⟩ g0
  have visG : Vis Fact a₁ true [y₂, z₂, h a, h a₁] 2 := by
    refine ⟨inner, Or.inl ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact y₂z₂.trans (z₂a.trans a1)
    · exact z₂a.trans a1
    · exact o2.trans (o3.trans a1)
    · exact o3.trans a1
  have subG : ∀ x ∈ [y₂, z₂, h a, h a₁], x ∈ G := by
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [G]
  have out := (kr _ 2 subG visG).1
  simp only [List.map_cons, List.map_nil] at out
  have p1 := km u (by simp [G]) y₂ (by simp [G]) (uy.trans yy₂)
  have p2 := km y₂ (by simp [G]) a (by simp [G]) (y₂z₂.trans z₂a)
  rw [ku] at p1
  rw [ka] at p2
  exact ⟨k y₂, k z₂, k (h a), k (h a₁), p1, p2, out⟩

end Chain

/-! ## Multiples of powers of `ω` -/

theorem no_mult_between {b v p : Ordinal.{0}} (hb : 0 < b) (h1 : b * v < b * p)
    (h2 : b * p < b * v + b) : False := by
  have sm := (isNormal_mul_right hb).strictMono
  have vp : v < p := sm.lt_iff_lt.mp h1
  have h2' : b * p < b * (v + 1) := by rwa [mul_add, mul_one]
  have pv : p < v + 1 := sm.lt_iff_lt.mp h2'
  exact absurd (lt_add_one_iff.mp pv) (not_le.mpr vp)

/-- A nonzero ordinal that is a limit of multiples of `b > 0` is a multiple
of `b * ω`. (For `a = 0` the claim is trivial.) -/
theorem dvd_mul_omega_of_cofinal {b a : Ordinal.{0}} (hb : 0 < b)
    (cof : ∀ u < a, ∃ y, u < y ∧ y < a ∧ b ∣ y) : b * ω ∣ a := by
  have bw : b * ω ≠ 0 := mul_ne_zero hb.ne' omega0_pos.ne'
  have hqr : b * ω * (a / (b * ω)) + a % (b * ω) = a := div_add_mod a (b * ω)
  have hr : a % (b * ω) < b * ω := mod_lt a bw
  by_cases r0 : a % (b * ω) = 0
  · exact ⟨a / (b * ω), by rw [r0, add_zero] at hqr; exact hqr.symm⟩
  exfalso
  set q := a / (b * ω)
  set r := a % (b * ω)
  have hst : b * (r / b) + r % b = r := div_add_mod r b
  have ht : r % b < b := mod_lt r hb.ne'
  have hs : r / b < ω := (Ordinal.lt_mul_iff_div_lt hb.ne').mp hr
  set s := r / b
  set t := r % b
  have key : b * (ω * q + s) + t = a := by
    rw [mul_add, ← mul_assoc, add_assoc, hst, hqr]
  obtain ⟨v, ua, au⟩ : ∃ v, b * v < a ∧ a ≤ b * v + b := by
    by_cases t0 : t = 0
    · have s0 : s ≠ 0 := by
        intro h0; apply r0; rw [← hst, h0, t0, mul_zero, add_zero]
      obtain ⟨n, hn⟩ := lt_omega0.mp hs
      have n0 : n ≠ 0 := by rintro rfl; exact s0 (by simpa using hn)
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero n0
      have eq : a = b * (ω * q + m) + b := by
        rw [← key, t0, add_zero, hn, Nat.cast_succ, ← add_assoc, mul_add b _ 1, mul_one]
      refine ⟨ω * q + m, ?_, eq.le⟩
      rw [eq]
      exact lt_add_of_pos_right _ hb
    · refine ⟨ω * q + s, ?_, ?_⟩
      · rw [← key]
        exact lt_add_of_pos_right _ (pos_iff_ne_zero.mpr t0)
      · rw [← key]
        exact add_le_add_right ht.le _
  obtain ⟨y, uy, ya, ⟨p, rfl⟩⟩ := cof _ ua
  exact no_mult_between hb uy (ya.trans_le au)

/-- Heads of nonterminal four-entry step-two facts are nonzero multiples
of `ω^2`. -/
theorem nonterminal_head_dvd {p q r s : Ordinal.{0}} (A : Fact [p, q, r, s] 2) :
    p ≠ 0 ∧ ω * ω ∣ p := by
  have hd := fact_head_dvd A rfl
  refine ⟨hd.1, dvd_mul_omega_of_cofinal omega0_pos ?_⟩
  intro u up
  obtain ⟨y, z, uy, yz, zp, F⟩ := preemption A le_rfl (by simp) rfl u up
  exact ⟨y, uy, yz.trans zp, (fact_head_dvd F rfl).2⟩

/-- **Lower bound for a suitable overlap in D⁺.** The head of a suitable
five-entry step-two fact is a nonzero multiple of `ω^4`. -/
theorem suitable_head_dvd {a a₁ e e₁ c : Ordinal.{0}} (S : Fact [a, a₁, e, e₁, c] 2) :
    a ≠ 0 ∧ ω * ω * ω * ω ∣ a := by
  have ha := (fact_head_dvd S rfl).1
  have pos2 : (0 : Ordinal) < ω * ω := pos_iff_ne_zero.mpr (mul_ne_zero omega0_pos.ne' omega0_pos.ne')
  have pos3 : (0 : Ordinal) < ω * ω * ω := pos_iff_ne_zero.mpr (mul_ne_zero pos2.ne' omega0_pos.ne')
  refine ⟨ha, dvd_mul_omega_of_cofinal pos3 ?_⟩
  intro u ua
  obtain ⟨y, z, uy, yz, za, M⟩ := (suitable_cofinal S).2 u ua
  refine ⟨y, uy, yz.trans za, ?_⟩
  apply dvd_mul_omega_of_cofinal pos2
  intro w wy
  obtain ⟨p, q, r, s, wp, py, N⟩ := suitable_member_reflects S M w wy
  exact ⟨p, wp, py, (nonterminal_head_dvd N).2⟩

theorem suitable_head_ge {a a₁ e e₁ c : Ordinal.{0}} (S : Fact [a, a₁, e, e₁, c] 2) :
    ω * ω * ω * ω ≤ a := by
  obtain ⟨ha, d⟩ := suitable_head_dvd S
  exact Ordinal.le_of_dvd ha d

end LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.map_succ
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.fact_head_dvd
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.wave_omega
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.not_fact_omega_two
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.preemption
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.suitable_member_reflects
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.SigmaPlusDiagram.suitable_head_ge
