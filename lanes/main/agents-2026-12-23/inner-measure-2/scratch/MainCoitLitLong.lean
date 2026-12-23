import LogicUnity.CrossRepo.RoadCrossRootMainCoitLitLos
import LogicUnity.CrossRepo.RoadCrossRootMainCoitLevRec

/-!
# The iterate of an ample structure is ample

`exists_steps`: for an ample E and D < E one ordinal m < E codes an increasing sequence of closed limits of closed ordinals of
length D·D + 1 above D (`Steps`). The sequence is the least one, which is given by a recursion inside the hierarchy.
`Steps.room`: such a code gives room. `iter_ample`: the length of the iterate is ample. `iter_sets`: the sets of the iterate are the
sets of ordinals in the level L_E[C_θ], where E is the length of the iterate. No condition on the length is left.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open MainCoit (Stage clubs)
open Rel

set_option autoImplicit false
set_option linter.unusedSectionVars false

universe u v w

/-- A relation given by one formula for all levels is definable over each of them. -/
theorem Ut.dt {ι : Type w} {N : ι → Set (Set Ordinal.{u})} {d : ι → Ordinal.{u}} {n : ℕ} {Q : ∀ ξ, (Fin n → Iio (d ξ)) → Prop}
    (h : Ut N d n Q) (ξ : ι) : Dt (N ξ) (d ξ) n (Q ξ) := by
  obtain ⟨χ, e⟩ := h
  exact (Df.of χ).congr (e ξ)

theorem dt_limC {N : Set (Set Ordinal.{u})} {d : Ordinal.{u}} (hd : Closed d) {n : ℕ} {f : (Fin n → Iio d) → Ordinal.{u}}
    (hf : Fnc N d n f) : Dt N d n fun v => LimC (f v) :=
  Dt.sub1 (R := fun x => LimC x) (Ut.dt (ι := Unit) (N := fun _ => N) (d := fun _ => d) (Q := fun _ v => LimC (v 0).1)
    (ulimC (fun _ => hd.1) (.proj 0 fun _ _ => rfl)) ()) hf

/-! ### The least sequence, by recursion inside the hierarchy -/

/-- w is above D and above all values in X. -/
def Up (D : Ordinal.{u}) (X : Set Ordinal.{u}) (w : Ordinal.{u}) : Prop := LimC w ∧ D < w ∧ ∀ p ∈ X, pi2 p < w

/-- The step: the least possible value. -/
def stp (D y : Ordinal.{u}) (X : Set Ordinal.{u}) : Set Ordinal.{u} :=
  {w | (Lim y ∧ pi1 y < D ∧ pi2 y < D) ∧ Up D X w ∧ ∀ w', w' < w → ¬ Up D X w'}

theorem dt_stp {N : Set (Set Ordinal.{u})} {D d : Ordinal.{u}} (hD : D < d) (hd : LimC d) :
    Dt N d 3 fun v => (v 2).1 ∈ stp D (v 0).1 (T N (v 1).1) := by
  have up {n : ℕ} {f g : (Fin n → Iio d) → Ordinal.{u}} (hf : Fnc N d n f) (hg : Fnc N d n g) :
      Dt N d n fun v => Up D (T N (f v)) (g v) := by
    have : Dt N d n fun v => LimC (g v) ∧ D < g v ∧ ∀ p, p < d → p ∈ T N (f v) → pi2 p < g v :=
      (dt_limC hd.1 hg).and ((Dt.lt (.const hD) hg).and (Dt.allD ((Dt.mem (.proj _ fun _ => rfl) hf.init).imp
        (Dt.lt (.pi2 hd.1 (.proj _ fun _ => rfl)) hg.init))))
    refine this.congr fun v => and_congr Iff.rfl (and_congr Iff.rfl ⟨fun h p _ k => h p k, fun h p k => h p ?_ k⟩)
    exact lt_trans (T_sub _ k) (hf.1 v)
  refine Dt.and (Dt.and (dt_lim (.proj 0 fun _ => rfl) hd.1.zero) (Dt.and (Dt.lt (.pi1 hd.1 (.proj 0 fun _ => rfl)) (.const hD))
    (Dt.lt (.pi2 hd.1 (.proj 0 fun _ => rfl)) (.const hD)))) (Dt.and (up (.proj 1 fun _ => rfl) (.proj 2 fun _ => rfl)) ?_)
  exact Dt.allB (Q := fun v w' => ¬ Up D (T N (v 1).1) w') (.proj 2 fun _ => rfl)
    (Dt.not (up (.proj 1 fun _ => rfl) (.proj (Fin.last 3) fun _ => rfl)))

theorem rk_lt' {D z x : Ordinal.{u}} (hz : pi2 z < D) (h : Bef z x) : rk D z < rk D x := by
  rcases h with h | ⟨h, k⟩
  · calc rk D z < D * pi1 z + D := by rw [rk, add_lt_add_iff_left]; exact hz
      _ = D * (pi1 z + 1) := by rw [mul_add, mul_one]
      _ ≤ D * pi1 x := by gcongr; exact Order.add_one_le_of_lt h
      _ ≤ _ := le_self_add
  · rw [rk, rk, h, add_lt_add_iff_left]; exact k

theorem rk_top {D x : Ordinal.{u}} (h1 : pi1 x < D) (h2 : pi2 x < D) : rk D x < D * D :=
  calc rk D x < D * pi1 x + D := by rw [rk, add_lt_add_iff_left]; exact h2
    _ = D * (pi1 x + 1) := by rw [mul_add, mul_one]
    _ ≤ D * D := by gcongr; exact Order.add_one_le_of_lt h1

/-- The values of the recursion below the given sequence s. -/
theorem val_stp {D E K : Ordinal.{u}} {s : Ordinal.{u} → Ordinal.{u}} (R : Room D E s) (hK : K = s (D*D)) (y : Ordinal.{u}) (hy : Lim y)
    (h1 : pi1 y < D) (h2 : pi2 y < D) :
    ∃ w, Val K (stp D) y = {w} ∧ w ≤ s (rk D y) ∧ w < K ∧ Up D (Upto K (stp D) y) w := by
  induction y using bef_wf.induction with
  | h y ih =>
    have b := rk_top h1 h2
    have ok : Up D (Upto K (stp D) y) (s (rk D y)) := by
      refine ⟨R.lim _ b.le, R.lo _ b.le, ?_⟩
      rintro p ⟨z, hz, k, w, hw, rfl⟩
      have l : Lim z ∧ pi1 z < D ∧ pi2 z < D := by rw [Val_eq] at hw; exact hw.2.1
      obtain ⟨w', e, hw', -⟩ := ih z k l.1 l.2.1 l.2.2
      rw [e] at hw
      obtain rfl : w = w' := hw
      rw [pi2_pr]
      exact hw'.trans_lt (R.mono _ _ (rk_lt' l.2.2 k) b.le)
    obtain ⟨w, hw, least⟩ := WellFounded.has_min (wellFounded_lt (α := Ordinal.{u})) {w | Up D (Upto K (stp D) y) w} ⟨_, ok⟩
    have le : w ≤ s (rk D y) := not_lt.mp (least _ ok)
    have lK : w < K := le.trans_lt (hK ▸ R.mono _ _ b le_rfl)
    refine ⟨w, ?_, le, lK, hw⟩
    rw [Val_eq]
    ext x
    constructor
    · rintro ⟨-, -, hx, kx⟩
      exact le_antisymm (not_lt.mp fun c => kx _ c hw) (not_lt.mp (least _ hx))
    · rintro rfl
      exact ⟨lK, ⟨hy, h1, h2⟩, hw, fun w' l h' => least _ h' l⟩

/-- **The ordinal m codes an increasing sequence** of closed limits of closed ordinals above D, for the pairs of ordinals below D in
the lexicographic order, with a last member t. -/
def Steps (N : Set (Set Ordinal.{u})) (d D m t : Ordinal.{u}) : Prop :=
  LimC t ∧ D < t ∧ ∀ a, a < D → ∀ b, b < D → ∃ y, y < t ∧ (D < y ∧ LimC y ∧ pr (pr a b) y ∈ T N m ∧
    ∀ a', a' < D → ∀ b', b' < D → (a' < a ∨ a' = a ∧ b' < b) → ∀ y', y' < d → pr (pr a' b') y' ∈ T N m → y' < y)

theorem uni_steps : Uni Closed 3 fun N d v => Steps N d (v 0) (v 1) (v 2) := by
  unfold Uni Steps
  have hd (ξ : Fam Closed) : Closed ξ.1.2 := ξ.2
  ufn hd

/-- **An ample ordinal codes such sequences by smaller ordinals.** -/
theorem exists_steps {N : Set (Set Ordinal.{u})} {E D : Ordinal.{u}} (hE : Ample E) (hD : D < E) :
    ∃ d m t, d < E ∧ Closed d ∧ D < d ∧ m < d ∧ t < d ∧ Steps N d D m t := by
  obtain ⟨s, R⟩ := hE D hD
  obtain ⟨K, hK⟩ : ∃ K, K = s (D*D) := ⟨_, rfl⟩
  have lK : LimC K := hK ▸ R.lim _ le_rfl
  have DK : D < K := hK ▸ R.lo _ le_rfl
  have KE : K < E := hK ▸ R.hi _ le_rfl
  obtain ⟨s', R'⟩ := hE K KE
  have x0 : pr D 0 < K := lK.1.pr DK lK.1.zero
  obtain ⟨m, hm, em⟩ := upto_num (N := N) (G := stp D) lK.1 R' (fun d h1 h2 => dt_stp (DK.trans h1) h2) (pr D 0) x0
  have mE : m < E := hm.trans (R'.hi _ (by simpa using rk_bd lK.1 x0 1))
  obtain ⟨d, h1, h2, h3⟩ := hE.lt_closed (max_lt mE KE)
  have hmd := (le_max_left _ _).trans_lt h1
  have hKd := (le_max_right _ _).trans_lt h1
  refine ⟨d, m, K, h2, h3, DK.trans hKd, hmd, hKd, lK, DK, fun a ha b hb => ?_⟩
  have val (a b : Ordinal.{u}) (ha : a < D) (hb : b < D) := val_stp R hK (pr a b) (lim_pr _ _) (by rwa [pi1_pr]) (by rwa [pi2_pr])
  obtain ⟨w, e, -, wK, h1, h2, h3⟩ := val a b ha hb
  refine ⟨w, wK, h2, h1, ?_, fun a' ha' b' hb' k y' _ hy' => ?_⟩
  · rw [em]
    exact mem_upto.mpr ⟨lK.1.pr (ha.trans DK) (hb.trans DK), .inl (by rwa [pi1_pr, pi1_pr]), by rw [e]; rfl⟩
  · rw [em, mem_upto] at hy'
    have := h3 (pr (pr a' b') y') (mem_upto.mpr ⟨hy'.1, by unfold Bef; simpa only [pi1_pr, pi2_pr] using k, hy'.2.2⟩)
    rwa [pi2_pr] at this

open Classical in
/-- **A coded sequence gives room.** -/
theorem Steps.room {N : Set (Set Ordinal.{u})} {E d D m t : Ordinal.{u}} (h : Steps N d D m t) (hd : t < d) (hE : t < E) :
    ∃ s, Room D E s := by
  obtain ⟨h1, h2, h3⟩ := h
  have ch (x : Ordinal.{u}) : ∃ y, x < D * D → y < t ∧ D < y ∧ LimC y ∧ pr (pr (x / D) (x % D)) y ∈ T N m ∧
      ∀ a', a' < D → ∀ b', b' < D → (a' < x / D ∨ a' = x / D ∧ b' < x % D) → ∀ y', y' < d →
        pr (pr a' b') y' ∈ T N m → y' < y := by
    by_cases hx : x < D * D
    · have D0 : D ≠ 0 := by rintro rfl; simp at hx
      obtain ⟨y, k⟩ := h3 (x / D) ((Ordinal.lt_mul_iff_div_lt D0).mp hx) (x % D) (Ordinal.mod_lt x D0)
      exact ⟨y, fun _ => k⟩
    · exact ⟨0, fun k => absurd k hx⟩
  choose f hf using ch
  have val (x) (hx : x ≤ D * D) : (if x < D * D then f x else t) ≤ t ∧ D < (if x < D * D then f x else t) ∧
      LimC (if x < D * D then f x else t) := by
    by_cases l : x < D * D
    · simp only [l, if_true]; exact ⟨(hf x l).1.le, (hf x l).2.1, (hf x l).2.2.1⟩
    · simp only [l, if_false]; exact ⟨le_rfl, h2, h1⟩
  refine ⟨fun x => if x < D * D then f x else t, fun x hx => (val x hx).2.1, fun x hx => (val x hx).1.trans_lt hE,
    fun x hx => (val x hx).2.2, fun x y hxy hy => ?_⟩
  have lx := hxy.trans_le hy
  have D0 : D ≠ 0 := by rintro rfl; simp at lx
  have hx := hf x lx
  simp only [lx, if_true]
  by_cases l : y < D * D
  · simp only [l, if_true]
    refine (hf y l).2.2.2.2 _ ((Ordinal.lt_mul_iff_div_lt D0).mp lx) _ (Ordinal.mod_lt x D0) ?_ _ (hx.1.trans hd) hx.2.2.2.1
    rcases (Ordinal.div_le_left hxy.le D).lt_or_eq with c | c
    · exact .inl c
    · refine .inr ⟨c, ?_⟩
      have e1 := Ordinal.div_add_mod x D
      have e2 := Ordinal.div_add_mod y D
      rw [← e1, ← e2, c] at hxy
      exact (add_lt_add_iff_left _).mp hxy
  · simp only [l, if_false]; exact hx.1

theorem Room.mono_left {D D' E : Ordinal.{u}} {s : Ordinal.{u} → Ordinal.{u}} (R : Room D' E s) (h : D ≤ D') : Room D E s := by
  have k : D * D ≤ D' * D' := mul_le_mul' h h
  exact ⟨fun x hx => h.trans_lt (R.lo x (hx.trans k)), fun x hx => R.hi x (hx.trans k), fun x hx => R.lim x (hx.trans k),
    fun x y l hy => R.mono x y l (hy.trans k)⟩

section Iterate
variable {A : Type u} [LinearOrder A] [WellFoundedLT A] {c : A} {U : Set (Set Ordinal.{u})}
variable (hA : Ample (typeLT A)) (m : IsMeasure c U)
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (small : (inner (hA.limC (pos_type c)) m).size < θ)
  [WellFoundedLT ((innerShort (hA.limC (pos_type c)) m).Iter (Stage θ))]
include r h small

/-- **The length of the iterate of an ample δ is ample.** -/
theorem iter_ample : Ample (typeLT ((innerShort (hA.limC (pos_type c)) m).Iter (Stage θ))) := by
  intro D hD
  have hδ := hA.limC (pos_type c)
  obtain ⟨q, rfl⟩ := place_onto hD
  obtain ⟨a, ha, -⟩ := exists_jc hδ m _ q
  obtain ⟨d, x, t, hd, cd, hDd, hx, ht, st⟩ := exists_steps (N := lift c U) hA (typein_lt_type (α := A) (· < ·) a)
  obtain ⟨d, rfl⟩ := place_onto hd
  obtain ⟨x, rfl⟩ := place_onto (hx.trans hd)
  obtain ⟨t, rfl⟩ := place_onto (ht.trans hd)
  have k := move_jc hδ m uni_steps cd ![a, x, t] (Fin.forall_fin_succ.mpr ⟨place_lt.mp hDd, Fin.forall_fin_two.mpr
    ⟨place_lt.mp hx, place_lt.mp ht⟩⟩) r h small st
  obtain ⟨s, R⟩ := Steps.room (E := typeLT ((innerShort hδ m).Iter (Stage θ))) k (place_lt.mpr (jc_lt hδ m _ (place_lt.mp ht)))
    (typein_lt_type _ _)
  exact ⟨s, R.mono_left (place_lt.mpr ha).le⟩

/-- **The sets of the iterate are the sets of ordinals in L_E[C_θ]**, where E is the length of the iterate. There is no condition on
the length. -/
theorem iter_sets (X : Set Ordinal.{u}) :
    (∃ q : (innerShort (hA.limC (pos_type c)) m).Iter (Stage θ), place '' {p | (innerShort (hA.limC (pos_type c)) m).C' p q} = X) ↔
      ∃ b < typeLT ((innerShort (hA.limC (pos_type c)) m).Iter (Stage θ)), X ⊆ Iio b ∧
        os b X ∈ Lev (cls (clubs θ)) (typeLT ((innerShort (hA.limC (pos_type c)) m).Iter (Stage θ))) := by
  refine Iff.trans ⟨fun ⟨q, e⟩ => ⟨q, typein_lt_type _ _, e⟩, fun ⟨q, _, e⟩ => ⟨q, e⟩⟩
    ((innerShort (hA.limC (pos_type c)) m).iterate_sets r h small (innerShort_obeys (hA.limC (pos_type c)) m)
      (iter_ample hA m r h small) le_rfl X)

end Iterate
end LogicUnity.CrossRepo.MainCoitPart
