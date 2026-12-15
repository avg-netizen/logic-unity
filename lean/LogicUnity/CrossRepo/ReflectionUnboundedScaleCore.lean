import LogicUnity.CrossRepo.ReflectionLimitFirstBand

/-! Native finite-suffix geometry and boundary names without a global
maximum on the older scales. The exactness hypothesis is initial-segment
local; it is already discharged strictly below the first infinite limit. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UnboundedScaleCore
open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary IteratedRoofScales FiniteScaleGeometry FiniteScaleDerivatives FiniteScaleGrid
open FiniteScaleTests IndexedRoofGrid TransfiniteNames ScaledCellChart AllFiniteScales
open TransfiniteWaveInduction (rho)
open FirstLongExact (terminal_cap_of_length)
abbrev O := Ordinal.{0}

def Exact (c : O) : Prop :=
  ∀ xs l, xs.getLast?=some c → (Fact xs l ↔ ShapeAtSomeScale c xs l)

theorem unique_at {c x y u v : O} (ex : Exact c)
    (f : Fact [x,y,c] 2) (g : Fact [u,v,c] 2) : x=u := by
  obtain ⟨_,_,_,a,ha,h,i,ah,ch⟩ := (ex _ _ rfl).mp f
  obtain ⟨_,_,_,b,hb,k,j,bk,ck⟩ := (ex _ _ rfl).mp g
  exact (Option.some.inj ha).trans ((UniformScaleCore.exact_one_head
    (n:=max h k) ⟨h,le_max_left _ _,i,ah,ch⟩ ⟨k,le_max_right _ _,j,bk,ck⟩).trans
      (Option.some.inj hb).symm)

theorem terminal {c : O} (old : ∀ z < c, Exact z) {xs : List O} {l : ℕ}
    (last : xs.getLast?=some c) (f : Fact xs l) : xs.length=l+1 :=
  not_nonterminal_of_unique_earlier_heads f last (fun lt => unique_at (old _ lt))

theorem no_one {c : O} (old : ∀ z < c, Exact z) (xs : List O)
    (last : xs.getLast?=some c) : ¬ Fact xs 1 := by
  intro f
  obtain ⟨_,_,_,step,_,_,_,_⟩ := terminal_cap_of_length (terminal old last f) last f
  omega

theorem roofs_exact {c : O} (ex : Exact c) : Roof c ↔ Suffix 0 c := by
  constructor
  · rintro ⟨x,y,f⟩
    obtain ⟨_,_,_,_,_,h,i,_,hz⟩ := (ex _ _ rfl).mp f
    exact ⟨h,Nat.zero_le _,i,hz⟩
  · rintro ⟨h,_,i,rfl⟩
    have ab : low h i < low h i+1 := lt_add_one _
    have bc := UniformScaleCore.pair_head_gap h i
    exact ⟨low h i,low h i+1,(ex _ _ rfl).mpr
      ⟨by simp [ab,bc,ab.trans bc],rfl,by decide,low h i,rfl,h,i,rfl,rfl⟩⟩

theorem scales_exact {c : O} (old : ∀ z < c, Exact z) (k : ℕ) {z : O} (zc : z < c) :
    AtScale k z ↔ Suffix k z := by
  induction k generalizing z with
  | zero => exact roofs_exact (old _ zc)
  | succ k ih =>
    change (AtScale k z ∧ cofinal (AtScale k) z) ↔ _
    rw [←suffix_derivative]
    apply and_congr (ih zc)
    unfold cofinal
    apply forall_congr'
    intro q
    apply imp_congr Iff.rfl
    apply exists_congr
    intro y
    exact and_congr Iff.rfl (and_congr_right (fun yz => ih (yz.trans zc)))

theorem closed_exact {c z : O} (old : ∀ y < c, Exact y) (m : ℕ) (zc : z < c) :
    Closure (AtScale m) z ↔ Closure (Suffix m) z := by
  unfold Closure Cof
  apply or_congr (scales_exact old _ zc)
  apply forall_congr'
  intro q
  apply imp_congr Iff.rfl
  apply exists_congr
  intro y
  exact and_congr Iff.rfl (and_congr_right (fun h => scales_exact old _ (h.trans zc)))

theorem suffix_on_grid {m : ℕ} {z : O} (sz : Suffix m z) : ∃ j, grid m j=z := by
  obtain ⟨h,mh,i,zh⟩ := sz
  exact geometric_on_grid (n:=h) ⟨h,mh,le_rfl,i,zh⟩

theorem suffix_grid (m : ℕ) (a : O) :
    ∀ z≤grid m a, Closure (Suffix m) z ↔ ∃ j≤a, grid m j=z := by
  apply IndexedRoofGrid.enum (grid_zero m) (grid_normal m)
    (c:=grid m a+1) (lt_add_one _)
  · intro j _
    exact ⟨m,le_rfl,j,successor _ _⟩
  · intro z _ geom
    exact suffix_on_grid geom

theorem enumerate {m : ℕ} {i c : O} (old : ∀ z < c, Exact z)
    (ic : grid m i < c) : ∀ z ≤ grid m i, Closure (AtScale m) z ↔ ∃ j ≤ i, grid m j=z :=
  fun z zi => (closed_exact old m (zi.trans_lt ic)).trans (suffix_grid m i z zi)

theorem grid_limit_roofs {m : ℕ} {i c : O} (old : ∀ z < c, Exact z)
    (ic : grid m i ≤ c) (lim : IsSuccLimit i) : cofinal (AtScale m) (grid m i) :=
  IndexedRoofGrid.cofinal_at_limit (grid_normal m) lim
    (fun j ji => (scales_exact old m (ji.trans_le ic)).mpr ⟨m,le_rfl,j,successor _ _⟩)

theorem enumerate_limit {m : ℕ} {i c : O} (old : ∀ z < c, Exact z)
    (ic : grid m i ≤ c) (lim : IsSuccLimit i) :
    ∀ z ≤ grid m i, Closure (AtScale m) z ↔ ∃ j ≤ i, grid m j=z := by
  intro z zi
  rcases lt_or_eq_of_le zi with lt|rfl
  · exact (closed_exact old m (lt.trans_le ic)).trans (suffix_grid m i z zi)
  · exact iff_of_true (Or.inr (grid_limit_roofs old ic lim)) ⟨i,le_rfl,rfl⟩

theorem name_from_fixed {m : ℕ} {e c a r : O} {high : Bool}
    (old : ∀ z < c, Exact z) (frac : r < rho) (below : grid m (a+r) < c)
    (aligned : ∀ k, OrdinalSplitGame.unit k∣a)
    (g : Map Fact e c high) (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=c)
    (start : ∃ ae : grid m a ≤ e, (g.fn ⟨grid m a,ae⟩).val=grid m a) :
    grid m (a+r) < e := by
  let P : O → Prop := fun z => ∃ ze : z ≤ e, (g.fn ⟨z,ze⟩).val=z
  have step : ∀ (k : ℕ) {x y}, P x → x < y → y < c → IndexLevel (Closure (AtScale m)) k y →
      (∀ z, x < z → z < y → ¬ IndexLevel (Closure (AtScale m)) k z) → P y := by
    intro k x y p xy yc mark least
    obtain ⟨xe,xf⟩ := p
    obtain ⟨ye,yf⟩ := next_scale_marker_fixed g cap xe xf xy yc mark least
    exact ⟨ye.le,yf⟩
  have out : P (grid m (a+r)) := relative_index_run_for (grid_normal m).strictMono
    (enumerate old below) below step aligned frac le_rfl start
  obtain ⟨le,fix⟩ := out
  rcases lt_or_eq_of_le le with lt|eq
  · exact lt
  · subst e
    exact ((ne_of_lt below) (fix.symm.trans cap)).elim

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UnboundedScaleCore

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UnboundedScaleCore.name_from_fixed
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UnboundedScaleCore.enumerate_limit
