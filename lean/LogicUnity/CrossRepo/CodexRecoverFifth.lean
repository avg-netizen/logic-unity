import LogicUnity.CrossRepo.CodexRecoverPairs
import LogicUnity.CrossRepo.GeminiRecoverAtlasSix
import LogicUnity.CrossRepo.GeminiRecoverLeftPowCompBounds

/-!
# Recovery for the fifth left power against the composition square

A gap at a cut of sufficiently large cofinality survives application. This
excludes coincidence inside the band where the two endpoint comparisons do
not suffice. Outside this band only adjunction and the critical orbit are
needed.
-/

namespace LogicUnity.CrossRepo.CodexRecoverFifth

open LogicUnity.TrackA ZFSet Ordinal Order Function Proofs.III25
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages
open LogicUnity.CrossRepo.JointPinsRoom.Full.Limit.Stages.Hierarchy
open Horizon LaverFBridge AppRibbonCopy RealizeQiSource RealizeAbstractTables RoadRecover
open GeminiRecoverKappaShiftCoinc GeminiRecoverUnrelatedMovers2 GeminiRecoverAtlasSix
open GeminiRecoverLeftPowCompBounds hiding cp
open CodexRecoverOrdinal
open scoped Classical

universe u v
variable {o : Ordinal.{u}} {ho : IsSuccPrelimit o}
variable {o' : Ordinal.{v}} {ho' : IsSuccPrelimit o'}
local notation "Alg" => universeAlgebra ho
local notation "Cmp" => universeComp ho
local notation "O" => Set.Iio o
local notation "N" => num (universeAlgebra ho)
local notation "γ" => RealizeAbstractTables.gamma (universeAlgebra ho)
local notation "κ" => kappa (universeAlgebra ho)
local notation "F" => EmbeddingAlgebra.act (universeAlgebra ho)

/-- The cut below `s` has a cofinal increasing sequence of length `k`. -/
def CofinalAt (h : Self ho) (k s : O) : Prop :=
  (∀ t : O, t < k → F h t < s) ∧ (∀ y : O, y < s → ∃ t : O, t < k ∧ y < F h t)

theorem CofinalAt.app {h : Self ho} {k s : O} (a : CofinalAt h k s) (g : Self ho) :
    CofinalAt ((Alg).app g h) (F g k) (F g s) :=
  act_sup_of_strict_sup g h a.1 a.2

/-- A family shorter than the regular cofinality of a cut is bounded below it. -/
theorem CofinalAt.bound {h r : Self ho} {s q : O} (a : CofinalAt h ((Alg).crit r) s)
    (hq : q < (Alg).crit r) (g : Self ho) (below : ∀ t : O, t < q → F g t < s) :
    ∃ w : O, w < s ∧ ∀ t : O, t < q → F g t < w := by
  let pt (i : Set.Iio q.val) : O :=
    ⟨i.val, (show i.val < q.val from i.prop).trans q.prop⟩
  have ex (i : Set.Iio q.val) := a.2 _ (below (pt i) i.prop)
  choose v hv he using ex
  obtain ⟨u,hu,huv⟩ := bounded_below_crit r hq v hv
  refine ⟨F h u,a.1 _ hu,fun t ht => ?_⟩
  let i : Set.Iio q.val := ⟨t.val,ht⟩
  exact (he i).trans_le (((Alg).act_strictMono h).monotone (huv i))

/-- If `f` jumps over `y` at `s` and the first `g`-index reaching `s`
is smaller than its regular cofinality, `f · g` still misses `y`. -/
theorem app_misses {h r : Self ho} {s y : O} (a : CofinalAt h ((Alg).crit r) s)
    (f g : Self ho) (hq : adj g s < (Alg).crit r)
    (lo : ∀ w : O, w < s → F f w < y) (hi : y < F f s) (x : O) :
    F ((Alg).app f g) x ≠ y := by
  intro eq
  have hx := (act_app_lt_act_iff f g x s).mp (eq.trans_lt hi)
  obtain ⟨w,hw,bound⟩ := a.bound hq g (fun t ht => (lt_adj_iff g t s).mp ht)
  have hadj : adj g s ≤ adj g w :=
    le_of_not_gt fun h => (bound _ h).not_ge (le_act_adj g w)
  have hy := (act_app_lt_act_iff f g x w).mpr
    (hx.trans_le (((Alg).act_strictMono f).monotone hadj))
  exact (lo w hw).not_ge (eq.symm.trans_le hy.le)

/-- An application tower `(b · g) · g` cannot return to the `b`-image
of a skipped value at a cut whose cofinality becomes large enough under `b`. -/
theorem double_app_misses (b g h r : Self ho) {k s u : O} (a : CofinalAt h k s)
    (hk : F b k = (Alg).crit r) (hq : adj g (F b s) < F b k)
    (lo : adj g u = s) (hi : u < F g s) (x : O) :
    F ((Alg).app ((Alg).app b g) g) x ≠ F b u := by
  have ha := a.app b
  rw [hk] at ha hq
  apply app_misses ha _ _ hq
  · intro w hw
    exact (act_app_lt_act_iff b g w u).mpr (by rw [lo]; exact hw)
  · rw [(Alg).act_app]
    exact (Alg).act_strictMono b hi

theorem cofinal_sigma (z : Self ho) : CofinalAt ((Cmp).comp z z) (κ z 1) (sigma z) := by
  constructor
  · intro t ht
    rw [(Cmp).act_comp]
    exact act_z_lt_sigma z (act_z_lt_mu z ht)
  · intro y hy
    obtain ⟨u,hu,hyu⟩ := lt_sigma_exists z hy
    obtain ⟨t,ht,hut⟩ := lt_mu_exists z hu
    refine ⟨t,ht,?_⟩
    rw [(Cmp).act_comp]
    exact hyu.trans ((Alg).act_strictMono z hut)

#print axioms double_app_misses
#print axioms cofinal_sigma

theorem three_two (z : Self ho) (x : O) : F (N z 3) (F (N z 2) x) = F z (F z x) :=
  ((Alg).act_app (N z 2) z x).trans ((Alg).act_app z z x)

theorem one_eq (z : Self ho) : γ z 1 = κ z 1 := (Alg).crit_app z z
theorem two_eq (z : Self ho) : γ z 2 = κ z 2 := crit_lp_three z

theorem three_lt_mu (z : Self ho) : γ z 3 < F z (mu z) :=
  ((gamma_three_lt_mu4 z).trans (mu4_lt_mu3 z)).trans (mu3_lt_act_z_mu z)

/-- In the middle interval the composition square lands in a gap that
survives application. -/
theorem fifth_gap (z : Self ho) {x : O} (hx : γ z 3 ≤ x) (hu : x < F z (mu z)) :
    F (N z 5) x ≠ F z (F z x) := by
  rw [← three_two z x]
  have hk : F (N z 3) (κ z 1) = γ z 3 := by
    rw [← one_eq z, act_num_three_gamma_one]
  have hσ : F (N z 3) (sigma z) < F z (sigma z) := by
    have hb := (Alg).act_strictMono (N z 3) (sigma_lt_gamma_three z)
    rw [act_num_three_gamma_three] at hb
    exact (hb.trans (RealizeAbstractTables.strict Alg z (show 5 < 6 by decide))).trans_le
      (not_lt.mp (fun h => (lt_irrefl _ ((act_z_lt_gamma_six_iff z _).mp h))))
  have hq : adj z (F (N z 3) (sigma z)) < F (N z 3) (κ z 1) := by
    rw [hk]
    exact ((adj_le_iff z _ _).mpr hσ.le).trans_lt (sigma_lt_gamma_three z)
  have hi := act_num_two_lt_act_z_sigma z hu
  have lo : adj z (F (N z 2) x) = sigma z := by
    refine le_antisymm ((adj_le_iff z _ _).mpr hi.le) (le_of_not_gt (fun h => ?_))
    have ha := ((Alg).act_strictMono (N z 2)).monotone hx
    rw [act_num_two_gamma_three] at ha
    exact ((act_z_lt_gamma_six_iff z _).mpr h).not_ge (ha.trans (le_act_adj _ _))
  exact double_app_misses (N z 3) z _ (N z 8) (cofinal_sigma z) hk hq lo hi x

#print axioms fifth_gap

theorem four_on_image_iff (z : Self ho) (x : O) :
    F (N z 4) (F z x) = F z (F z x) ↔ ∃ v : O, F z (F z v) = x := by
  rw [← three_two z x]
  constructor
  · intro eq
    obtain ⟨hr,he⟩ := (act_app_eq_act_iff (N z 3) z _ _).mp eq
    obtain ⟨h₁,h₂⟩ := (act_app_eq_act_iff z z x _).mp he.symm
    have ix : x = adj z (F (N z 2) x) := h₁.trans h₂
    rw [← ix] at hr
    let u := adj z (adj z (F (N z 2) x))
    have hu : F z u = x := h₁.symm
    have ez : F z u = F (N z 2) u := ((Alg).act_strictMono (N z 3)).injective (by
      rw [three_two,hu,hr])
    obtain ⟨v,hv⟩ := (self_app_eq_iff_mem_range z u).mp ez.symm
    exact ⟨v, by rw [hv,hu]⟩
  · rintro ⟨v,rfl⟩
    have hv : F (N z 3) (F z (F z v)) = F z (F z (F z v)) := by
      have e : F z (F z v) = F (N z 2) (F z v) := ((Alg).act_app z z v).symm
      exact (congrArg (F (N z 3)) e).trans (three_two z _)
    have hw : F (N z 2) (F z (F z v)) = F z (F z (F z v)) := (Alg).act_app z z _
    exact (congrArg (F (N z 4)) hv.symm).trans
      (((Alg).act_app (N z 3) z _).trans (congrArg (F (N z 3)) hw.symm))

theorem fifth_below (z : Self ho) {x : O} (hx : κ z 0 ≤ x) (hu : x < κ z 2) :
    F (N z 5) x ≠ F z (F z x) := by
  have fix : F (N z 4) x = x := (Alg).crit_fix _ _ (by rw [← two_eq z] at hu; exact hu)
  have e : F (N z 5) x = F (N z 4) (F z x) :=
    (congrArg (F (N z 5)) fix.symm).trans ((Alg).act_app (N z 4) z x)
  intro he
  obtain ⟨v,hv⟩ := (four_on_image_iff z x).mp (e.symm.trans he)
  have hvk : κ z 0 ≤ v := le_of_not_gt (fun h => by
    have ev := (Alg).crit_fix z v h
    rw [ev,ev] at hv
    exact h.not_ge (hv.symm ▸ hx))
  exact hu.not_ge (by
    rw [← hv]
    exact ((Alg).act_strictMono z).monotone (((Alg).act_strictMono z).monotone hvk))

#print axioms four_on_image_iff
#print axioms fifth_below

theorem fifth_step (z : Self ho) : F (N z 5) (γ z 3) = κ z 4 := by
  have h₁ : F (N z 4) (κ z 2) = γ z 3 := by rw [← two_eq,act_num_four_gamma_two]
  exact (congrArg (F (N z 5)) h₁.symm).trans
    (((Alg).act_app (N z 4) z (κ z 2)).trans (act_lp_kappa_eq_of_ge z 3 3 le_rfl))

theorem fifth_above (z : Self ho) {x : O} (hx : F z (mu z) ≤ x) (hu : x < κ z 3) :
    F (N z 5) x < F z (F z x) := by
  have h₀ : F (N z 4) (γ z 3) = κ z 3 :=
    (act_num_four_gamma_three z).trans (gamma_four_eq_k3 z)
  have h₁ : F (N z 5) (κ z 3) = F (N z 4) (F z (γ z 3)) :=
    (congrArg (F (N z 5)) h₀.symm).trans ((Alg).act_app (N z 4) z _)
  apply ((Alg).act_strictMono (N z 5) hu).trans
  rw [h₁, ← three_two z x]
  apply (act_app_lt_act_iff (N z 3) z _ _).mpr
  have h₂ : F z (mu z) ≤ adj z (F (N z 2) x) := by
    apply ((Alg).act_strictMono z).le_iff_le.mp
    rw [← (Alg).act_app z z (mu z)]
    exact (((Alg).act_strictMono (N z 2)).monotone hx).trans (le_act_adj _ _)
  apply ((Alg).act_strictMono z (three_lt_mu z)).trans_le
  rw [← three_two z (mu z)]
  exact ((Alg).act_strictMono (N z 3)).monotone ((self_app_le z (mu z)).trans h₂)

/-- Beyond one step below stabilization any left power is smaller
than the composition square. -/
theorem left_lt_square (z : Self ho) {m : ℕ} {x : O} (hx : κ z m ≤ x) :
    F (lp z (m + 1)) x < F z (F z x) := by
  have ex := orbit_cofinal z x
  let n := Nat.find ex
  have ub : x < κ z n := Nat.find_spec ex
  have hn : m < n := (GeminiRecoverCompCoinc.kappa_strictMono z).lt_iff_lt.mp (hx.trans_lt ub)
  let k := n - 1
  have suc : k + 1 = n := by omega
  have lb : κ z k ≤ x := not_lt.mp (Nat.find_min ex (show k < n by omega))
  apply ((Alg).act_strictMono (lp z (m + 1)) ub).trans_le
  rw [act_lp_kappa_eq_of_ge z _ n hn, ← suc]
  exact ((Alg).act_strictMono z).monotone (((Alg).act_strictMono z).monotone lb)

/-- No coincidence of the fifth left power and composition square
on or above the critical point. -/
theorem fifth_ne_square (z : Self ho) {x : O} (hx : (Alg).crit z ≤ x) :
    F (N z 5) x ≠ F z (F z x) := by
  rcases lt_or_ge x (κ z 2) with hu|h₂
  · exact fifth_below z hx hu
  rcases lt_or_ge x (γ z 3) with hu|h₃
  · apply ne_of_lt
    apply ((Alg).act_strictMono (N z 5) hu).trans_le
    rw [fifth_step]
    exact ((Alg).act_strictMono z).monotone (((Alg).act_strictMono z).monotone h₂)
  rcases lt_or_ge x (F z (mu z)) with hu|hm
  · exact fifth_gap z h₃ hu
  rcases lt_or_ge x (κ z 3) with hu|h₄
  · exact ne_of_lt (fifth_above z hm hu)
  · have hf : N z 5 = lp z 4 := rfl
    rw [hf]
    exact ne_of_lt (left_lt_square z (m := 3) h₄)

theorem fifth_no_coinc (z : Self ho) (w : Code) :
    ¬ ∃ x : O, max (CodexRecoverPairs.cp z (leftPow w 4))
                  (CodexRecoverPairs.cp z (.comp w w)) ≤ x ∧
               atPoint z (leftPow w 4) x = atPoint z (.comp w w) x := by
  rintro ⟨x,hl,he⟩
  have hx := (le_max_right _ _).trans hl
  unfold CodexRecoverPairs.cp CodexRecoverPairs.word at hx
  unfold atPoint at he
  simp only [RealizeQiSource.eval, (Cmp).crit_comp, min_self] at hx
  have ev : RealizeQiSource.eval Cmp z (leftPow w 4) = N (CodexRecoverPairs.word z w) 5 := rfl
  rw [ev] at he
  simp only [RealizeQiSource.eval, (Cmp).act_comp] at he
  exact fifth_ne_square (CodexRecoverPairs.word z w) hx he

/-- The pair at `(m,r) = (4,1)` transfers between arbitrary movers. -/
theorem two_fifth_square (z : Self ho) (z' : Self ho') (w : Code) (P : Pattern (Fin 2)) :
    Observes Cmp z ({leftPow w 4,.comp w w} : Set Code) P ↔
    Observes (universeComp ho') z' ({leftPow w 4,.comp w w} : Set Code) P :=
  (CodexRecoverPairs.two_iff_coinc z z' _ _).mpr
    (iff_of_false (fifth_no_coinc z w) (fifth_no_coinc z' w)) P

#print axioms fifth_ne_square
#print axioms two_fifth_square
end LogicUnity.CrossRepo.CodexRecoverFifth
