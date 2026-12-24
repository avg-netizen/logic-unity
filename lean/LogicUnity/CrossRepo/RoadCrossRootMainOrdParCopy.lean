import LogicUnity.CrossRepo.RoadCrossRootMainOrdParDef

/-!
# Minimal solutions over fixed seeds are minimal copies

`datP n S` is the pattern of S together with: the first n points are closed, not 0, not 1, and increasing. Its copies over ℕ are the solutions of S whose parameters
are any increasing seeds (`isCpP`). In a minimal copy they are the seeds 0, …, n-1 (`min_std`). So one list of minimal copies gives the minimal solutions over all
parameters at once (`minP_iff`).
-/

namespace LogicUnity.CrossRepo.OrdPar
open Ordinal Cardinal
open LogicUnity.CrossRepo.OrdSys
open LogicUnity.CrossRepo.MainMeasCalc (Nm val val_dl)
open LogicUnity.CrossRepo.MainMeasSum (Tm sm nrm nrm_idem pt pt_eq_iff cmp cmp_iff plus all_named)
open LogicUnity.CrossRepo.MainMeasOt (place)
open LogicUnity.CrossRepo.MainMeasPat (Cd Dat In nmA pts IsMin mem_words Test)
open LogicUnity.CrossRepo.MainMeasExp

set_option autoImplicit false

universe u

/-! ### The pattern -/

/-- The facts for one parameter: closed, not 1, not 0. -/
def parF (i : ℕ) : List (Cd × Bool) := [((2, i, i, i), true), ((3, i, i, i), false), ((1, i, i, i), false)]

/-- The parameters below j come before j. -/
def parL (j : ℕ) : List (Cd × Bool) := (List.range j).map fun i => ((0, i, j, i), true)

/-- **The pattern of a system with n parameters.** -/
def datP (n : ℕ) (S : Sys) : Dat :=
  (max n (wd S), (S.map fun f => (code f.1, f.2)) ++ ((List.range n).flatMap parF ++ (List.range n).flatMap parL))

theorem tst_ord {φ : ℕ → Ordinal.{u}} (hφ : StrictMono φ) {N : ℕ} (v : List (Tm ℕ)) {f : Atom} (hc : In N (code f)) :
    Tst v (code f) ↔ f.holds fun a => ord φ (nmA v a) :=
  (tst_iff isRegular_aleph_one.{0} aleph0_lt_aleph_one v hc).trans (fact_ord _ _ hφ (fun a => nmA v a) hc)

theorem seed_iff {φ : ℕ → Ordinal.{u}} (hφ : StrictMono φ) (L : Tm ℕ) (k : ℕ) : nrm L = [((some k, []) : Nm ℕ)] ↔ ord φ L = sd φ k := by
  rw [← sd_ord, ← nrm_ord hφ]; exact Iff.rfl

/-- The three facts say that the point is a seed. -/
theorem parF_iff {φ : ℕ → Ordinal.{u}} (hφ : StrictMono φ) (v : List (Tm ℕ)) (i : ℕ) :
    (∀ f ∈ parF i, Tst v f.1 ↔ f.2 = true) ↔ ∃ k, ord φ (nmA v i) = sd φ k := by
  have t3 : Tst v (3, i, i, i) ↔ ord φ (nmA v i) = 1 := tst_ord hφ (N := i+1) v (f := .one i) ⟨Nat.lt_succ_self i, Nat.lt_succ_self i, Nat.lt_succ_self i⟩
  have t1 : Tst v (1, i, i, i) ↔ ord φ (nmA v i) + ord φ (nmA v i) = ord φ (nmA v i) :=
    tst_ord hφ (N := i+1) v (f := .add i i i) ⟨Nat.lt_succ_self i, Nat.lt_succ_self i, Nat.lt_succ_self i⟩
  have t2 : Tst v (2, i, i, i) ↔ (nrm (nmA v i)).length ≤ 1 ∧ ∀ t ∈ nrm (nmA v i), t.2 = [] := by simp [Tst, Test]
  simp only [parF, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, t1, t2, t3, iff_true, Bool.false_eq_true, iff_false]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    match e : nrm (nmA v i), a, b with
    | [], _, _ =>
      have : ord φ (nmA v i) = 0 := (nrm_ord hφ _ []).mp e
      exact absurd (by rw [this, add_zero]) d
    | [(none, l)], _, b =>
      have : l = [] := b (none, l) List.mem_cons_self
      subst this
      exact absurd (((nrm_ord hφ _ [((none, []) : Nm ℕ)]).mp e).trans ord_one) c
    | [(some k, l)], _, b =>
      have : l = [] := b (some k, l) List.mem_cons_self
      subst this
      exact ⟨k, (seed_iff hφ _ k).mp e⟩
  · rintro ⟨k, e⟩
    have p : 0 < sd φ k := opow_pos _ omega0_pos
    have n := (seed_iff hφ _ k).mpr e
    have o : 1 < sd φ k := one_lt_opow.mpr ⟨one_lt_omega0, mul_ne_zero (opow_pos _ omega0_pos).ne' (zero_lt_one.trans_le le_self_add).ne'⟩
    refine ⟨by rw [n]; simp, fun h => o.ne (h.symm.trans e), fun h => ?_⟩
    rw [e] at h
    exact absurd h (lt_add_of_pos_right _ p).ne'

/-- **The copies of the pattern** are the solutions of S whose parameters are increasing seeds. -/
theorem isCpP {φ : ℕ → Ordinal.{u}} (hφ : StrictMono φ) (n : ℕ) (S : Sys) (v : List (Tm ℕ)) :
    IsCp (datP n S) v ↔ Sol S (fun a => ord φ (nmA v a)) ∧ ∃ k : ℕ → ℕ, (∀ i < n, ord φ (nmA v i) = sd φ (k i)) ∧ ∀ j < n, ∀ i < j, k i < k j := by
  have lt0 (i j : ℕ) : Tst v (0, i, j, i) ↔ ord φ (nmA v i) < ord φ (nmA v j) :=
    tst_ord hφ (N := max i j + 1) v (f := .lt i j) (code_in le_rfl)
  have split : IsCp (datP n S) v ↔ Sol S (fun a => ord φ (nmA v a)) ∧ (∀ i < n, ∀ f ∈ parF i, Tst v f.1 ↔ f.2 = true) ∧
      ∀ j < n, ∀ i < j, ord φ (nmA v i) < ord φ (nmA v j) := by
    constructor
    · intro H
      refine ⟨fun f hf => ?_, fun i hi f hf => ?_, fun j hj i hi => ?_⟩
      · have hc : In (datP n S).1 (code f.1) := code_in ((top_le hf).trans (le_max_right _ _))
        exact (tst_ord hφ v hc).symm.trans (H (code f.1, f.2) (List.mem_append_left _ (List.mem_map_of_mem (f := fun f : Atom × Bool => (code f.1, f.2)) hf)) hc)
      · have l : i < max n (wd S) := hi.trans_le (le_max_left _ _)
        refine H f (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, hf⟩))) ?_
        simp only [parF, List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl <;> exact ⟨l, l, l⟩
      · have l : j < max n (wd S) := hj.trans_le (le_max_left _ _)
        refine (lt0 i j).mp ((H ((0, i, j, i), true) (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩))) ⟨hi.trans l, l, hi.trans l⟩).mpr rfl)
        exact List.mem_map.mpr ⟨i, List.mem_range.mpr hi, rfl⟩
    · rintro ⟨h1, h2, h3⟩ f hf hc
      rcases List.mem_append.mp hf with hf | hf
      · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
        exact (tst_ord hφ v hc).trans (h1 g hg)
      · rcases List.mem_append.mp hf with hf | hf
        · obtain ⟨i, hi, hf⟩ := List.mem_flatMap.mp hf
          exact h2 i (List.mem_range.mp hi) f hf
        · obtain ⟨j, hj, hf⟩ := List.mem_flatMap.mp hf
          obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hf
          exact iff_of_true ((lt0 i j).mpr (h3 j (List.mem_range.mp hj) i (List.mem_range.mp hi))) rfl
  rw [split]
  refine and_congr_right fun _ => ⟨fun ⟨h2, h3⟩ => ?_, fun ⟨k, h2, h3⟩ => ⟨fun i hi => (parF_iff hφ v i).mpr ⟨k i, h2 i hi⟩, fun j hj i hi => ?_⟩⟩
  · have (i : ℕ) : ∃ k, i < n → ord φ (nmA v i) = sd φ k := by
      by_cases hi : i < n
      · obtain ⟨k, e⟩ := (parF_iff hφ v i).mp (h2 i hi); exact ⟨k, fun _ => e⟩
      · exact ⟨0, fun h => absurd h hi⟩
    choose k hk using this
    refine ⟨k, hk, fun j hj i hi => ?_⟩
    have := h3 j hj i hi
    rw [hk i (hi.trans hj), hk j hj] at this
    exact hφ.lt_iff_lt.mp (sd_lt.mp this)
  · rw [h2 i (hi.trans hj), h2 j hj]; exact sd_lt.mpr (hφ (h3 j hj i hi))

/-! ### Minimal copies, said with ordinals -/

theorem le_ord {φ : ℕ → Ordinal.{u}} (hφ : StrictMono φ) {θ : Cardinal.{0}} (r : θ.IsRegular) (h : ℵ₀ < θ) (L L' : Tm ℕ) :
    pt r h L ≤ pt r h L' ↔ ord φ L ≤ ord φ L' := by
  rw [← not_lt, ← not_lt, ← cmp_iff, cmp_ord hφ]

/-- v is a copy, and all copies below v are equal to v, as ordinals. -/
def Low1 (φ : ℕ → Ordinal.{u}) (D : Dat) (v : List (Tm ℕ)) : Prop :=
  IsCp D v ∧ ∀ w, IsCp D w → (∀ a < D.1, ord φ (nmA w a) ≤ ord φ (nmA v a)) → ∀ a < D.1, ord φ (nmA w a) = ord φ (nmA v a)

theorem isMin_ord {φ : ℕ → Ordinal.{u}} (hφ : StrictMono φ) {θ : Cardinal.{0}} (r : θ.IsRegular) (h : ℵ₀ < θ) (D : Dat) (v : List (Tm ℕ)) :
    IsMin r h (Cop r h (patx D)) (pts r h D.1 v) ↔ Low1 φ D v := by
  have eq (w : List (Tm ℕ)) (a : ℕ) : pt r h (nmA w a) = pt r h (nmA v a) ↔ ord φ (nmA w a) = ord φ (nmA v a) := (pt_eq_iff r h _ _).trans (nrm_ord hφ _ _)
  refine and_congr (isCp_iff r h D v).symm ⟨fun H w cw le a ha => ?_, fun H p hp le => ?_⟩
  · exact (eq w a).mp (congrFun (H _ ((isCp_iff r h D w).mp cw) fun a => (le_ord hφ r h _ _).mpr (le a a.2)) ⟨a, ha⟩)
  · choose L hL using fun a => all_named r h (p a)
    have ep : pts r h D.1 (List.ofFn L) = p := by
      funext a
      rw [← hL a]; simp [pts, nmA, List.getD_eq_getElem?_getD]
    have := H (List.ofFn L) ((isCp_iff r h D _).mpr (ep ▸ hp)) fun a ha => (le_ord hφ r h _ _).mp ((congrFun ep ⟨a, ha⟩).trans_le (le ⟨a, ha⟩))
    rw [← ep]
    exact funext fun a => (eq _ a).mpr (this a a.2)

theorem minCop_ord {φ : ℕ → Ordinal.{u}} (hφ : StrictMono φ) (D : Dat) :
    (∀ v ∈ minCop D, Low1 φ D v) ∧ ∀ v, Low1 φ D v → ∃ v' ∈ minCop D, ∀ a < D.1, ord φ (nmA v a) = ord φ (nmA v' a) := by
  have r := isRegular_aleph_one.{0}
  have h := aleph0_lt_aleph_one.{0}
  refine ⟨fun v hv => (isMin_ord hφ r h D v).mp ((minCop_iff r h D _).mpr ⟨v, hv, rfl⟩), fun v hv => ?_⟩
  obtain ⟨v', hv', e⟩ := (minCop_iff r h D _).mp ((isMin_ord hφ r h D v).mpr hv)
  exact ⟨v', hv', fun a ha => (nrm_ord hφ _ _).mp ((pt_eq_iff r h _ _).mp (congrFun e ⟨a, ha⟩))⟩

/-! ### In a minimal copy the parameters are the first seeds -/

/-- Larger values of the seeds give larger ordinals. -/
theorem ord_mono {n : ℕ} {φ ψ : ℕ → Ordinal.{u}} (H : ∀ i < n, φ i ≤ ψ i) : ∀ {L : Tm ℕ}, Low n L → ord φ L ≤ ord ψ L
  | [], _ => le_rfl
  | (o, l) :: L, h => by
    refine add_le_add (opow_le_opow_right omega0_pos (add_le_add_left ?_ _)) (ord_mono H fun t ht => h t (List.mem_cons_of_mem _ ht))
    cases o with
    | none => exact le_rfl
    | some i => exact mul_le_mul_right (add_le_add_right (H i (h _ List.mem_cons_self i rfl)) _) _

/-- A name below a name with low seeds has low seeds. -/
theorem low_of_le {n : ℕ} {L L' : Tm ℕ} (hL' : Low n L') (le : ord nat.{0} L ≤ ord nat.{0} L') : Low n L := by
  have small {M : Tm ℕ} (hM : Low n M) : ord nat.{0} M < ω ^ (ω ^ (ω : Ordinal.{0}) * (1 + n)) := by
    refine MainMeasSum.sm_lt (xp_right nat_mono) fun t ht => ?_
    have b : place nat.{0} t.1 < 1 + (n : Ordinal.{0}) := by
      obtain ⟨o, l⟩ := t
      cases o with
      | none => exact zero_lt_one.trans_le le_self_add
      | some i => exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (hM _ ht i rfl))
    refine ((add_lt_add_iff_left _).mpr (val_dl t.2)).trans_le ?_
    rw [← mul_succ]; exact mul_le_mul_right (Order.succ_le_of_lt b) _
  have big : ∀ {M : Tm ℕ} {t : Nm ℕ}, t ∈ M → ω ^ xp nat.{0} t ≤ ord nat.{0} M := by
    intro M
    induction M with
    | nil => exact fun h => absurd h List.not_mem_nil
    | cons s M ih =>
      intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact le_self_add
      · exact (ih ht).trans le_add_self
  intro t ht i hi
  have l := (opow_lt_opow_iff_right one_lt_omega0).mp ((big ht).trans_lt (le.trans_lt (small hL')))
  obtain ⟨o, m⟩ := t
  simp only at hi
  subst hi
  have := w_mul.mp ((le_self_add : ω ^ (ω : Ordinal.{0}) * (1 + (i : Ordinal.{0})) ≤ _).trans_lt l)
  exact Nat.cast_lt.mp ((add_lt_add_iff_left _).mp this)

theorem le_seq {n : ℕ} {k : ℕ → ℕ} (hk : ∀ j < n, ∀ i < j, k i < k j) : ∀ i < n, i ≤ k i := by
  intro i
  induction i with
  | zero => exact fun _ => Nat.zero_le _
  | succ i ih => exact fun h => Nat.succ_le_of_lt ((ih (Nat.lt_of_succ_lt h)).trans_lt (hk _ h i (Nat.lt_succ_self i)))

/-- **In a minimal copy the parameters are the seeds 0, …, n-1, and no other seeds occur.** -/
theorem min_std {n : ℕ} {S : Sys} {v : List (Tm ℕ)} (hv : Low1 nat.{0} (datP n S) v) :
    (∀ i < n, ord nat.{0} (nmA v i) = sd nat i) ∧ ∀ a < max n (wd S), Low n (nmA v a) := by
  obtain ⟨h1, k, h2, h3⟩ := (isCpP nat_mono.{0} n S v).mp hv.1
  obtain ⟨φ, hφ, e⟩ := extend n (fun i => (k i : Ordinal.{0})) fun j hj i hi => Nat.cast_lt.mpr (h3 j hj i hi)
  have es {i : ℕ} (hi : i < n) : sd φ i = sd nat (k i) := by rw [sd, sd, e i hi]
  obtain ⟨w, -, ⟨s1, s2⟩, le, low⟩ := pullN (upto_bj S) (φ := φ) (x := fun a => ord nat (nmA v a)) ⟨h1, fun i hi => (h2 i hi).trans (es hi).symm⟩
  have cw : IsCp (datP n S) w := (isCpP hφ n S w).mpr ⟨s1, id, s2, fun _ _ _ l => l⟩
  have up (a : ℕ) : ord nat.{0} (nmA w a) ≤ ord φ (nmA w a) := ord_mono (fun i hi => (e i hi) ▸ Nat.cast_le.mpr (le_seq h3 i hi)) (low a).1
  have eq := hv.2 w cw fun a _ => (up a).trans (le a)
  refine ⟨fun i hi => ?_, fun a ha => low_of_le (low a).1 (eq a ha).ge⟩
  rw [← eq i (hi.trans_le (le_max_left _ _)), ← seed_iff nat_mono, seed_iff hφ]
  exact s2 i hi

/-! ### The theorem -/

/-- **The normal forms of the minimal solutions over n parameters**, by a program that does not see the parameters. -/
def solsP (n : ℕ) (S : Sys) : List (List (List (Option ℕ × List ℕ))) := minCop (datP n S)

theorem out {n : ℕ} {S : Sys} {v : List (Tm ℕ)} (hv : v ∈ solsP n S) {a : ℕ} (ha : max n (wd S) ≤ a) : nmA v a = [] := by
  have : v.length = max n (wd S) := (mem_words.mp (List.mem_filter.mp hv).1).1
  exact List.getD_eq_default _ _ (this ▸ ha)

theorem sols_low {n : ℕ} {S : Sys} {v : List (Tm ℕ)} (hv : v ∈ solsP n S) (a : ℕ) : Low n (nmA v a) := by
  by_cases ha : a < max n (wd S)
  · exact (min_std ((minCop_ord nat_mono.{0} _).1 v hv)).2 a ha
  · rw [out hv (not_lt.mp ha)]; exact fun _ h => absurd h List.not_mem_nil

theorem minP_sd {φ : ℕ → Ordinal.{u}} (hφ : StrictMono φ) (n : ℕ) (S : Sys) (x : ℕ → Ordinal.{u}) :
    MinP n S (sd φ) x ↔ ∃ v ∈ solsP n S, x = fun a => ord φ (nmA v a) := by
  have std {w : List (Tm ℕ)} (h : SolP n S (sd φ) fun a => ord φ (nmA w a)) : IsCp (datP n S) w := (isCpP hφ n S w).mpr ⟨h.1, id, h.2, fun _ _ _ l => l⟩
  constructor
  · intro m
    obtain ⟨w, len, hw, le, low⟩ := pullN (upto_bj S) m.1
    have ex := m.2 _ hw le
    have L : Low1 φ (datP n S) w := by
      refine ⟨std hw, fun w' cw' le' a ha => ?_⟩
      obtain ⟨h1, k, h2, h3⟩ := (isCpP hφ n S w').mp cw'
      have k0 (i : ℕ) (hi : i < n) : k i = i := by
        refine le_antisymm (not_lt.mp fun l => ?_) (le_seq h3 i hi)
        have := le' i (hi.trans_le (le_max_left _ _))
        rw [h2 i hi, show ord φ (nmA w i) = sd φ i from hw.2 i hi] at this
        exact absurd (sd_lt.mpr (hφ l)) (not_lt.mpr this)
      let y (a : ℕ) : Ordinal.{u} := if a < max n (wd S) then ord φ (nmA w' a) else 0
      have ye {a : ℕ} (ha : a < max n (wd S)) : ord φ (nmA w' a) = y a := (if_pos ha).symm
      have sy : SolP n S (sd φ) y := ⟨sol_congr (fun a ha => ye (ha.trans_le (le_max_right _ _))) h1, fun i hi => by
        rw [← ye (hi.trans_le (le_max_left _ _)), h2 i hi, k0 i hi]⟩
      have := m.2 y sy fun a => by
        rw [← congrFun ex a]
        by_cases ha : a < max n (wd S)
        · rw [← ye ha]; exact le' a ha
        · exact (if_neg ha).trans_le zero_le
      rw [ye ha, this, ← ex]
    obtain ⟨v, hv, e⟩ := (minCop_ord hφ _).2 w L
    refine ⟨v, hv, funext fun a => ?_⟩
    rw [← ex]
    by_cases ha : a < max n (wd S)
    · exact e a ha
    · change ord φ (nmA w a) = _
      rw [out hv (not_lt.mp ha), nmA, List.getD_eq_default _ _ (len ▸ not_lt.mp ha)]
  · rintro ⟨v, hv, rfl⟩
    have L := (minCop_ord hφ _).1 v hv
    have st := (min_std ((minCop_ord nat_mono.{0} _).1 v hv)).1
    have sv : SolP n S (sd φ) fun a => ord φ (nmA v a) :=
      ⟨((isCpP hφ n S v).mp L.1).1, fun i hi => (seed_iff hφ _ i).mp ((seed_iff nat_mono.{0} _ i).mpr (st i hi))⟩
    refine ⟨sv, fun y hy le => funext fun a => le_antisymm (le a) ?_⟩
    obtain ⟨w, -, hw, le', -⟩ := pullN (upto_bj S) hy
    by_cases ha : a < max n (wd S)
    · rw [← L.2 w (std hw) (fun a _ => (le' a).trans (le a)) a ha]; exact le' a
    · rw [out hv (not_lt.mp ha)]; exact zero_le

/-- **The minimal solutions over parameters α₀ < … < α_{n-1} of the form ω^(ω^ω·γ), γ ≠ 0, are finitely many normal forms in the parameters.** The list
`solsP n S` depends on n and S only. -/
theorem minP_iff {n : ℕ} {α : ℕ → Ordinal.{u}} (hα : Par n α) (S : Sys) (x : ℕ → Ordinal.{u}) : MinP n S α x ↔ ∃ v ∈ solsP n S, x = valP α v := by
  obtain ⟨φ, hφ, e⟩ := par_sd hα
  have s (y : ℕ → Ordinal.{u}) : SolP n S α y ↔ SolP n S (sd φ) y := and_congr_right fun _ => forall₂_congr fun i hi => by rw [e i hi]
  have m : MinP n S α x ↔ MinP n S (sd φ) x := by simp only [MinP, s]
  rw [m, minP_sd hφ]
  exact exists_congr fun v => and_congr_right fun hv => by
    rw [show (fun a => ord φ (nmA v a)) = valP α v from funext fun a => ord_num e (sols_low hv a)]

end LogicUnity.CrossRepo.OrdPar
