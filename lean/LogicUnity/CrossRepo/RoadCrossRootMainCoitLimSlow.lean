import LogicUnity.CrossRepo.RoadCrossRootMainCoitLimPair
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevSame

/-!
# The hierarchy T is slow between closed ordinals

The sets T b with b < pr 0 (μ+1) are given by one operation from sets with numbers up to μ (`T_near`). So T applies only finitely many
operations between two closed ordinals, but the constructible levels take one step of definability at each ordinal.

`Cod β p`: the set {q < p : not β q} ∪ {p}. `Nb β`: the family of the sets `Cod β p` with β p. The set `Cod β P` is in level ω·(P+1) + 3
over `Nb β`, for every β (`cod_mem`). `bit`: a choice of β against all sets T b, by recursion on p. `mu s i`: the i-th iterate of
μ ↦ pr 0 (μ+1) from s. `slow`: **with this β the set `Cod β P` is not T b for any b < mu s Λ**, where P = s + s·Λ.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal Cardinal

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u

/-! ### Two predicates that agree on the first sets -/

section Agree
variable {N N' : Set (Set Ordinal.{u})}

/-- T b depends only on the answers about the sets before it. -/
theorem T_agree {b : Ordinal.{u}} (h : ∀ z < b, T N z ∈ N ↔ T N z ∈ N') : T N b = T N' b := by
  induction b using WellFoundedLT.induction with
  | ind b ih =>
    have ih' (z : Ordinal.{u}) (hz : z < b) : hier pairRule N z = hier pairRule N' z := ih z hz fun w hw => h w (hw.trans hz)
    ext x
    rw [T, T, hier_eq, hier_eq]
    refine exists_congr fun hx => ?_
    unfold SatBelow
    have e1 : (fun x y : Iio b => x.1 ∈ hier pairRule N y.1) = fun x y : Iio b => x.1 ∈ hier pairRule N' y.1 := by
      funext x y; rw [ih' y.1 y.2]
    have e2 : (fun x : Iio b => hier pairRule N x.1 ∈ N) = fun x : Iio b => hier pairRule N' x.1 ∈ N' := by
      funext x; rw [← ih' x.1 x.2]; exact propext (h x.1 x.2)
    rw [e1, e2]

/-! ### The operations, evaluated -/

variable (N) in
/-- The element x of the set given by the operation j after the limit l, for j ≥ 4. -/
def OpV (l x : Ordinal.{u}) : ℕ → Prop
  | 4 => x ∈ T N (pi1 l) ∧ x ∉ T N (pi2 l)
  | 5 => x < l ∧ pi1 x < pi2 x
  | 6 => x < l ∧ pi1 x ∈ T N (pi2 x)
  | 7 => x < l ∧ T N x ∈ N
  | 8 => x < l ∧ pi2 x = pi1 (pi1 x)
  | 9 => x < l ∧ pi2 x = pi2 (pi1 x)
  | 10 => x < l ∧ ∃ y, y < l ∧ Re (T N (pi1 l) ∩ Iio l) (pi1 x) y ∧ Re (T N (pi2 l) ∩ Iio l) y (pi2 x)
  | 11 => x < l ∧ Re (T N (pi1 l) ∩ Iio l) (pi1 x) (pi1 (pi2 x)) ∧ Re (T N (pi2 l) ∩ Iio l) (pi1 x) (pi2 (pi2 x))
  | 12 => x < l ∧ ∃ w, w < l ∧ Re (T N (pi1 l) ∩ Iio l) x w ∧ w ∈ T N (pi2 l)
  | 13 => x < l ∧ ∃ p, p < l ∧ x = pi1 p ∧ p ∈ T N (pi1 l)
  | 14 => x < l ∧ Re (T N (pi2 l) ∩ Iio l) (pi1 l) x
  | _ => False

theorem lt3 {l x : Ordinal.{u}} {j : ℕ} (hj : 4 ≤ j) (hx : x ≤ l) : x + (3 : ℕ) < l + j := by
  refine lt_of_le_of_lt (add_le_add_left hx _) ?_
  rw [add_lt_add_iff_left]; exact_mod_cast hj

/-- **The operations from 4 on.** -/
theorem op_val {l x : Ordinal.{u}} (hl : Lim l) {j : ℕ} (hj : 4 ≤ j) (j2 : j ≤ 14) :
    Op (In N) (fun x => T N x ∈ N) j x (l + j) l ↔ OpV N l x j := by
  have L (F) := two_iff (N := N) (x := l) (lt3 hj le_rfl) F
  have X (F) {y : Ordinal.{u}} (hy : y < l) := two_iff (N := N) (x := y) (lt3 hj hy.le) F
  have up {y : Ordinal.{u}} (hy : y < l) : y < l + (j : Ordinal.{u}) := hy.trans_le le_self_add
  have ll : l < l + (j : Ordinal.{u}) := lt_add_of_pos_right _ (by exact_mod_cast (by omega : 0 < j))
  have R {c y w : Ordinal.{u}} (hc : c < l + (j : Ordinal.{u})) (hy : y < l + (j : Ordinal.{u})) := rel_iff (N := N) (w := w) hl le_self_add hc hy
  have x1 {y : Ordinal.{u}} (hy : y < l) : pi1 y < l := (pi1_le y).trans_lt hy
  have x2 {y : Ordinal.{u}} (hy : y < l) : pi2 y < l := (pi2_le y).trans_lt hy
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
  · exact L _
  · exact and_congr_right fun hx => X _ hx
  · exact and_congr_right fun hx => X _ hx
  · exact Iff.rfl
  · exact and_congr_right fun hx => (X _ hx).trans (ent1 (good _) (lt3 hj (x1 hx).le) (up (x2 hx)))
  · exact and_congr_right fun hx => (X _ hx).trans (ent2 (good _) (lt3 hj (x1 hx).le) (up (x2 hx)))
  · refine and_congr_right fun hx => (L _).trans ((X _ hx).trans (exists_congr fun y => and_congr_right fun hy => ?_))
    exact and_congr (R (up (x1 hx)) (up hy)) (R (up hy) (up (x2 hx)))
  · refine and_congr_right fun hx => (L _).trans ((X _ hx).trans ((X _ (x2 hx)).trans ?_))
    exact and_congr (R (up (x1 hx)) (up (x1 (x2 hx)))) (R (up (x1 hx)) (up (x2 (x2 hx))))
  · refine and_congr_right fun hx => (L _).trans (exists_congr fun y => and_congr_right fun hy => ?_)
    exact and_congr_left fun _ => R (up hx) (up hy)
  · refine and_congr_right fun hx => (L _).trans (exists_congr fun y => and_congr_right fun hy => ?_)
    exact and_congr_left fun _ => ent1 (good _) (lt3 hj hy.le) (up hx)
  · exact and_congr_right fun hx => (L _).trans (R ((pi1_le l).trans_lt ll) (up hx))

/-- **One operation.** l is below pr 0 (μ+1), and the sets up to μ agree for N and N'. Then each operation after l gives the same answer for
x, if this is true for the operation 7, which asks whether T x ∈ N. -/
theorem op_near {m l x : Ordinal.{u}} (hl : Lim l) (hm : l < pr 0 (m + 1)) (same : ∀ z ≤ m, T N z = T N' z)
    (hx : T N x ∈ N ↔ T N' x ∈ N') {j : ℕ} (j1 : 1 ≤ j) (j2 : j ≤ 14) :
    x ∈ T N (l + (j+1 : ℕ)) ↔ x ∈ T N' (l + (j+1 : ℕ)) := by
  have e1 := same _ (entries_le hm).1
  have e2 := same _ (entries_le hm).2
  by_cases j4 : 4 ≤ j
  · rw [T_op hl j1 j2, T_op hl j1 j2, op_val hl j4 j2, op_val hl j4 j2]
    refine and_congr_right fun _ => ?_
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 ∨ j = 9 ∨ j = 10 ∨ j = 11 ∨ j = 12 ∨ j = 13 ∨ j = 14 := by omega
    · simp only [OpV, e1, e2]
    · simp only [OpV]
    · refine and_congr_right fun h => ?_
      rw [same _ (entries_le (h.trans hm)).2]
    · exact and_congr_right fun _ => hx
    · simp only [OpV]
    · simp only [OpV]
    · simp only [OpV, e1, e2]
    · simp only [OpV, e1, e2]
    · simp only [OpV, e1, e2]
    · simp only [OpV, e1]
    · simp only [OpV, e2]
  · obtain rfl | rfl | rfl : j = 1 ∨ j = 2 ∨ j = 3 := by omega
    · rw [(good l hl).1, (good l hl).1]
    · rw [(good l hl).2, (good l hl).2]
    · have no (N : Set (Set Ordinal.{u})) : ¬ x ∈ T N (l + (3+1 : ℕ)) := by
        rw [T_op hl j1 j2]; exact fun h => h.2
      exact iff_of_false (no N) (no N')

/-- **The sets with numbers below pr 0 (μ+1).** -/
theorem T_near {m b x : Ordinal.{u}} (hm : b < pr 0 (m + 1)) (same : ∀ z ≤ m, T N z = T N' z) (hx : T N x ∈ N ↔ T N' x ∈ N') :
    x ∈ T N b ↔ x ∈ T N' b := by
  by_cases h : ∃ l, Lim l ∧ ∃ j : ℕ, 1 ≤ j ∧ j ≤ 14 ∧ b = l + (j+1 : ℕ)
  · obtain ⟨l, hl, j, j1, j2, rfl⟩ := h
    exact op_near hl (le_self_add.trans_lt hm) same hx j1 j2
  · have no (N : Set (Set Ordinal.{u})) : x ∈ T N b ↔ x < b ∧ ∀ m, b ≠ Order.succ m := by
      rw [T_rule]
      refine and_congr_right fun _ => ⟨fun k m e => ?_, fun k m e => absurd e (k m)⟩
      obtain ⟨l, hl, j, j1, j2, rfl, -⟩ := k m e
      refine h ⟨l, hl, j, j1, j2, e.trans ?_⟩
      rw [Order.succ_eq_add_one, add_assoc]; push_cast; rfl
    rw [no, no]

end Agree

/-! ### A chain of sets, one for each ordinal -/

section Chain

/-- The elements q < p without β, and p. -/
def Cod (β : Ordinal.{u} → Prop) (p : Ordinal.{u}) : Set Ordinal.{u} := {q | q = p ∨ q < p ∧ ¬ β q}

/-- The family of the sets `Cod β p` with β p. -/
def Nb (β : Ordinal.{u} → Prop) : Set (Set Ordinal.{u}) := {X | ∃ p, β p ∧ X = Cod β p}

variable {β : Ordinal.{u} → Prop}

theorem self_cod (p : Ordinal.{u}) : p ∈ Cod β p := .inl rfl

theorem cod_le {p q : Ordinal.{u}} (h : q ∈ Cod β p) : q ≤ p := by
  rcases h with rfl | h; exacts [le_rfl, h.1.le]

theorem cod_inj' {p q : Ordinal.{u}} (h : Cod β p = Cod β q) : p = q :=
  le_antisymm (cod_le (h ▸ self_cod p : p ∈ Cod β q)) (cod_le (h ▸ self_cod q : q ∈ Cod β p))

theorem cod_nb {p : Ordinal.{u}} : Cod β p ∈ Nb β ↔ β p :=
  ⟨fun ⟨_, h, e⟩ => cod_inj' e ▸ h, fun h => ⟨p, h, rfl⟩⟩

theorem below_cod {p q : Ordinal.{u}} (h : q < p) : q ∈ Cod β p ↔ ¬ β q :=
  ⟨fun k => (k.resolve_left h.ne).2, fun k => .inr ⟨h, k⟩⟩

local postfix:max "↟" => Fin.castSucc

/-- The rule of the chain. -/
def codRule : Lset.BoundedFormula Empty 1 :=
  exA fun y => andF (notF (exA fun z => andF (ltF (0 : Fin 1)↟↟ z) (ltF z y↟)))
    (orF (andF (ltF (0 : Fin 1)↟ y) (notF (bigF y))) (andF (eqF (0 : Fin 1)↟ y) (notF (exA fun z => ltF y↟ z))))

theorem hier_cod (p : Ordinal.{u}) : hier codRule (Nb β) (Order.succ p) = Cod β p := by
  induction p using WellFoundedLT.induction with
  | ind p ih =>
    ext x
    rw [hier_eq]
    have key (h : x < Order.succ p) : SatBelow (fun x y => x ∈ hier codRule (Nb β) y) (fun x => hier codRule (Nb β) x ∈ Nb β) (Order.succ p)
        codRule (fun _ => ⟨x, h⟩) ↔ ∃ y : Iio (Order.succ p), (¬ ∃ z : Iio (Order.succ p), x < z.1 ∧ z < y) ∧
          (x < y.1 ∧ hier codRule (Nb β) y.1 ∉ Nb β ∨ x = y.1 ∧ ¬ ∃ z, y < z) := by
      unfold SatBelow codRule
      simp only [sat_exA, sat_andF, sat_notF, sat_orF, sat_lt, sat_eq, sat_big, Fin.snoc_last, Fin.snoc_castSucc, Subtype.ext_iff]
      rfl
    constructor
    · rintro ⟨h, s⟩
      obtain ⟨⟨y, hy⟩, h1, ⟨h2, h3⟩ | ⟨h2, h3⟩⟩ := (key h).mp s
      · have : y = Order.succ x := by
          refine le_antisymm (not_lt.mp fun c => h1 ⟨⟨_, c.trans hy⟩, Order.lt_succ x, c⟩) (Order.succ_le_of_lt h2)
        subst this
        have xp : x < p := (Order.lt_succ x).trans_le (Order.lt_succ_iff.mp hy)
        rw [ih x xp, cod_nb] at h3
        exact .inr ⟨xp, h3⟩
      · refine .inl (le_antisymm (Order.lt_succ_iff.mp h) (not_lt.mp fun c => h3 ⟨⟨p, Order.lt_succ p⟩, ?_⟩))
        change y < p
        rw [← show x = y from h2]; exact c
    · rintro (rfl | ⟨h1, h2⟩)
      · refine ⟨Order.lt_succ x, (key _).mpr ⟨⟨x, Order.lt_succ x⟩, fun ⟨z, z1, z2⟩ => lt_asymm z1 z2, .inr ⟨rfl, fun ⟨z, hz⟩ => ?_⟩⟩⟩
        exact absurd (Order.lt_succ_iff.mp (show z.1 < Order.succ x from z.2)) (not_le.mpr hz)
      · have h := h1.trans (Order.lt_succ p)
        refine ⟨h, (key h).mpr ⟨⟨Order.succ x, (Order.succ_le_of_lt h1).trans_lt (Order.lt_succ p)⟩, fun ⟨z, z1, z2⟩ => ?_, .inl ⟨Order.lt_succ x, ?_⟩⟩⟩
        · exact absurd (Order.lt_succ_iff.mp (show z.1 < Order.succ x from z2)) (not_le.mpr z1)
        · rw [ih x h1, cod_nb]; exact h2

/-- **The sets of the chain are constructed soon.** -/
theorem cod_mem (p : Ordinal.{u}) : Rel.os (Order.succ p) (Cod β p) ∈ Rel.Lev (Rel.cls (Nb β)) (ω * Order.succ p + 3) := by
  have := Rel.hier_mem codRule (Nb β) (Order.succ p)
  rwa [Rel.val, hier_cod] at this

end Chain

/-! ### The choice of the chain -/

section Choice

/-- The first i steps of μ ↦ pr 0 (μ+1), from s on. -/
noncomputable def mu (s i : Ordinal.{u}) : Ordinal.{u} := max s (⨆ j : Iio i, pr 0 (mu s j.1 + 1))
termination_by i
decreasing_by exact j.2

theorem lt_mu {s i b : Ordinal.{u}} : b < mu s i ↔ b < s ∨ ∃ j < i, b < pr 0 (mu s j + 1) := by
  rw [mu, lt_max_iff, Ordinal.lt_iSup_iff]
  simp only [Subtype.exists, mem_Iio, exists_prop]

/-- The part of β below p. -/
def cut (β : Ordinal.{u} → Prop) (p : Ordinal.{u}) : Ordinal.{u} → Prop := fun q => q < p ∧ β q

theorem cod_cut {β : Ordinal.{u} → Prop} {p q : Ordinal.{u}} (h : q ≤ p) : Cod (cut β p) q = Cod β q := by
  ext x
  refine or_congr Iff.rfl (and_congr_right fun k => not_congr ⟨fun a => a.2, fun a => ⟨k.trans_le h, a⟩⟩)

/-- For given questions e: β p holds iff p is in the set with the number e(p), for the part of β below p. -/
theorem exists_bit (P : Ordinal.{u} → Prop) (e : Ordinal.{u} → Ordinal.{u}) :
    ∃ β : Ordinal.{u} → Prop, ∀ p, β p ↔ P p ∧ p ∈ T (Nb (cut β p)) (e p) := by
  let F (p : Ordinal.{u}) (r : ∀ q < p, Prop) : Prop := P p ∧ p ∈ T (Nb fun q => ∃ h : q < p, r q h) (e p)
  refine ⟨WellFounded.fix (wellFounded_lt (α := Ordinal.{u})) F, fun p => ?_⟩
  rw [WellFounded.fix_eq]
  have : (fun q => ∃ _ : q < p, WellFounded.fix (wellFounded_lt (α := Ordinal.{u})) F q) =
      cut (WellFounded.fix (wellFounded_lt (α := Ordinal.{u})) F) p := by
    funext q; exact propext exists_prop
  change (P p ∧ _) ↔ _
  rw [this]

/-- **The diagonal argument.** The block of j is [s + s·j, s + s·(j+1)); its questions contain all numbers below pr 0 (μ_j + 1). Then for
p after the first i blocks the set `Cod β p` has no number below μ_i. -/
theorem no_number {s P : Ordinal.{u}} {e : Ordinal.{u} → Ordinal.{u}} {β : Ordinal.{u} → Prop}
    (hβ : ∀ p, β p ↔ (s ≤ p ∧ p < P) ∧ p ∈ T (Nb (cut β p)) (e p)) (i : Ordinal.{u}) (hi : s + s * i ≤ P)
    (he : ∀ j < i, ∀ b < pr 0 (mu s j + 1), ∃ r < s, e (s + s * j + r) = b) :
    ∀ q, s + s * i ≤ q → ∀ b < mu s i, T (Nb β) b ≠ Cod β q := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro q hq b hb e0
    rcases lt_mu.mp hb with h | ⟨j, hj, h⟩
    · have := T_sub b (e0 ▸ self_cod q : q ∈ T (Nb β) b)
      exact absurd (h.trans_le (le_self_add.trans hq)) (not_lt.mpr (le_of_lt this))
    · obtain ⟨r, hr, er⟩ := he j hj b h
      set p := s + s * j + r with ep
      have pn : p < s + s * i := by
        calc p < s + s * j + s := by rw [ep]; gcongr
          _ = s + s * (j + 1) := by rw [add_assoc, mul_add, mul_one]
          _ ≤ s + s * i := by gcongr; exact Order.add_one_le_of_lt hj
      have jp : s + s * j ≤ p := le_self_add
      have jh : s + s * j ≤ P := (jp.trans pn.le).trans hi
      -- a set without a number q' ≥ p gets the same answers from β and from its part below p
      have ans {z : Ordinal.{u}} (hz : ∀ q', p ≤ q' → T (Nb β) z ≠ Cod β q') : T (Nb β) z ∈ Nb β ↔ T (Nb β) z ∈ Nb (cut β p) := by
        constructor
        · rintro ⟨q', h1, h2⟩
          have l : q' < p := not_le.mp fun c => hz q' c h2
          exact ⟨q', ⟨l, h1⟩, h2.trans (cod_cut l.le).symm⟩
        · rintro ⟨q', ⟨l, h1⟩, h2⟩
          exact ⟨q', h1, h2.trans (cod_cut l.le)⟩
      have same : ∀ z ≤ mu s j, T (Nb β) z = T (Nb (cut β p)) z := fun z hz =>
        T_agree fun w hw => ans fun q' hq' => ih j hj jh (fun k hk => he k (hk.trans hj)) q' (jp.trans hq') w (hw.trans_le hz)
      have small {z : Ordinal.{u}} (hz : z ≤ p) : ∀ q', p ≤ q' → T (Nb β) z ≠ Cod β q' := fun q' hq' k =>
        absurd (T_sub z (k ▸ self_cod q' : q' ∈ T (Nb β) z)) (not_lt.mpr (hz.trans hq'))
      have samep : T (Nb β) p = T (Nb (cut β p)) p := T_agree fun w hw => ans (small hw.le)
      have k1 : p ∈ T (Nb β) b ↔ p ∈ T (Nb (cut β p)) b := T_near h same (by rw [← samep]; exact ans (small le_rfl))
      have k2 : p ∈ Cod β q ↔ ¬ β p := below_cod (pn.trans_le hq)
      have k3 := hβ p
      rw [er, ← k1, e0, k2, and_iff_right ⟨le_self_add.trans jp, pn.trans_le hi⟩] at k3
      tauto

end Choice
end LogicUnity.CrossRepo.MainCoitPart
