import LogicUnity.CrossRepo.FirstAdditivePair
import LogicUnity.CrossRepo.RoadWallsAddCore
import Proofs.Dec8.IV6InternalScaleCaps
import Proofs.Dec8.IV6FiniteMultiples

/-!
# The hard walls of the structures with addition, in increasing order

`Root R κ`: κ is 0 or additively indecomposable, and nothing below κ is ≤₁ κ.

* `walls_enumerated`, for every order n ≥ 1: let Θ be the least ordinal that is ≤₁ every later one. The hard walls have an increasing
  enumeration by the ordinals below Θ, and for every such enumeration w: if κ is the greatest root with κ ≤ i, then w(κ) is the last
  ordinal with κ ≤₁ w(κ), and w(i) = w(κ) + (i − κ).
* `cap_veblen`, order 1: if a = φ_ζ(x) with ζ, x < a, the last c with a ≤₁ c is a·(1 + ζ) + s + d. Here d is the last exponent of x; s = 0
  unless 1 + ζ = ω^σ, and then it is the last exponent of σ.
* `law_one`: so w(κ) = κ·(1 + ζ) + s + d for a root κ = φ_ζ(x), order 1.
* `below_first`: for every order n ≥ 2 the walls with numbers below Θ₁, the Θ of order 1, are those of order 1.
* `at_first`: for n ≥ 2 the wall with number Θ₁ is the least t with x ≤₂ t for some x < t.
-/

namespace LogicUnity.CrossRepo.RoadWallsAddLaw

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open RoadWallsAddHat (Ind)
open LogicUnity.CrossRepo.RnSerialCalibration (HardWall)
open PatMat.Add (principal_of_row)

private abbrev O := Ordinal.{0}

variable {R : Rows} {n : ℕ} {κ i H c : O}

/-- The first points of the components that are 0 or indecomposable. -/
def Root (R : Rows) (κ : O) : Prop := (κ = 0 ∨ Ind κ) ∧ ∀ u, R 1 u κ → u = κ

/-- Θ is the least ordinal that is ≤₁ every later one. -/
def Top (R : Rows) (Θ : O) : Prop := IsLeast {κ | ∀ y, κ ≤ y → R 1 κ y} Θ

/-- κ is the greatest root ≤ i. -/
def Base (R : Rows) (i κ : O) : Prop := Root R κ ∧ κ ≤ i ∧ ∀ κ', Root R κ' → κ' ≤ i → κ' ≤ κ

/-- c is the last ordinal with κ ≤₁ c. -/
def Last (R : Rows) (κ c : O) : Prop := IsGreatest {y | R 1 κ y} c

section General
variable (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n)
include hR h1

lemma refl (x : O) : R 1 x x := row_reflexive hR one_pos h1 x

lemma exists_root (u : O) : ∃ v, v ≤ u ∧ R 1 v u ∧ ∀ w, R 1 w v → w = v := by
  obtain ⟨v, hv, m⟩ := wellFounded_lt.has_min {v : O | R 1 v u} ⟨u, refl hR h1 u⟩
  refine ⟨v, presented_row_le hR h1 hv, hv, fun w hw => ?_⟩
  exact (presented_row_le hR h1 hw).eq_or_lt.resolve_right fun l => m w (rowOne_transitive hR h1 hw hv) l

lemma root_zero : Root R 0 := ⟨.inl rfl, fun _ h => le_antisymm (presented_row_le hR h1 h) zero_le⟩

lemma exists_base (i : O) : ∃ κ, Base R i κ := by
  let S : Set O := {κ | Root R κ ∧ κ ≤ i}
  have ne : S.Nonempty := ⟨0, root_zero hR h1, zero_le⟩
  have bd : BddAbove S := ⟨i, fun κ h => h.2⟩
  have le : sSup S ≤ i := csSup_le ne fun κ h => h.2
  refine ⟨sSup S, ?_, le, fun κ' h h' => le_csSup bd ⟨h, h'⟩⟩
  by_cases mem : sSup S ∈ S
  · exact mem.1
  have cof : ∀ q < sSup S, ∃ κ ∈ S, q < κ ∧ κ < sSup S := fun q hq => by
    obtain ⟨κ, hκ, l⟩ := exists_lt_of_lt_csSup ne hq
    exact ⟨κ, hκ, l, lt_of_le_of_ne (le_csSup bd hκ) fun e => mem (e ▸ hκ)⟩
  refine ⟨(eq_or_ne _ _).imp_right fun h0 => ⟨h0, fun a b ha hb => ?_⟩, fun u hu => ?_⟩
  · obtain ⟨κ, hκ, l1, l2⟩ := cof (max a b) (max_lt ha hb)
    have ik := hκ.1.1.resolve_left fun e => absurd (e ▸ l1) not_lt_zero
    exact (ik.2 ((le_max_left _ _).trans_lt l1) ((le_max_right _ _).trans_lt l1)).trans l2
  · refine (presented_row_le hR h1 hu).eq_or_lt.resolve_right fun l => ?_
    obtain ⟨κ, hκ, l1, l2⟩ := cof u l
    exact l1.ne (hκ.1.2 u (rowOne_between hR h1 l1.le l2.le hu))

lemma exists_last (h : ∃ y, κ ≤ y ∧ ¬ R 1 κ y) : ∃ c, Last R κ c := by
  obtain ⟨y, ky, no⟩ := h
  let S : Set O := {y | R 1 κ y}
  have ne : S.Nonempty := ⟨κ, refl hR h1 κ⟩
  have bd : BddAbove S := ⟨y, fun z hz => le_of_not_gt fun l => no (rowOne_between hR h1 ky l.le hz)⟩
  refine ⟨sSup S, ?_, fun z hz => le_csSup bd hz⟩
  by_contra mem
  have cof : ∀ q < sSup S, ∃ z ∈ S, q < z ∧ z < sSup S := fun q hq => by
    obtain ⟨z, hz, l⟩ := exists_lt_of_lt_csSup ne hq
    exact ⟨z, hz, l, lt_of_le_of_ne (le_csSup bd hz) fun e => mem (e ▸ hz)⟩
  have kS : κ < sSup S := lt_of_le_of_ne (le_csSup bd (refl hR h1 κ)) fun e => mem (e ▸ refl hR h1 κ)
  refine mem (rowOne_right_at_limit hR h1 kS (fun p hp => ?_) fun d kd hd => ?_)
  · obtain ⟨z, _, l1, l2⟩ := cof p hp; exact ⟨z, l2, l1⟩
  · obtain ⟨z, hz, l1, _⟩ := cof d hd; exact rowOne_between hR h1 kd l1.le hz

/-- H is a hard wall exactly if it is not below the last point of the component of its base. -/
lemma wall_iff (b : Base R H κ) (l : Last R κ c) : HardWall R H ↔ c ≤ H := by
  constructor
  · exact fun h => le_of_not_gt fun lt => h κ b.2.1 c lt l.1
  · intro cH u uH y Hy r
    obtain ⟨v, vu, rv, mv⟩ := exists_root hR h1 u
    have vy := rowOne_transitive hR h1 rv r
    have vlt : v < y := (vu.trans uH).trans_lt Hy
    have rt : Root R v := ⟨.inr (principal_of_row hR h1 vy vlt), mv⟩
    rcases (b.2.2 v rt (vu.trans uH)).eq_or_lt with rfl | lt
    · exact ((l.2 vy).trans cH).not_gt Hy
    · exact lt.ne (b.1.2 v (rowOne_between hR h1 lt.le (b.2.1.trans Hy.le) vy))

lemma top_root {Θ : O} (hΘ : Top R Θ) : Root R Θ := by
  refine ⟨.inr (principal_of_row hR h1 (hΘ.1 (Θ + 1) le_self_add) (lt_add_one Θ)), fun u hu => ?_⟩
  have le := presented_row_le hR h1 hu
  refine le_antisymm le (hΘ.2 fun y uy => ?_)
  rcases le_total y Θ with h | h
  · exact rowOne_between hR h1 uy h hu
  · exact rowOne_transitive hR h1 hu (hΘ.1 y h)

lemma exists_top : ∃ Θ, Top R Θ := by
  obtain ⟨a, -, ha⟩ := exists_reflecting_above R (· ≤ n) true 0
  have mem : a ∈ {κ : O | ∀ y, κ ≤ y → R 1 κ y} := fun y ay => by
    obtain ⟨b, yb, hb⟩ := exists_reflecting_above R (· ≤ n) true y
    exact rowOne_between hR h1 ay yb.le (presenting_row_of_closed hR (ay.trans yb.le) ha hb one_pos h1)
  obtain ⟨Θ, h, m⟩ := wellFounded_lt.has_min _ ⟨a, mem⟩
  exact ⟨Θ, h, fun x hx => le_of_not_gt (m x hx)⟩

lemma last_of_lt {Θ : O} (hΘ : Top R Θ) (l : κ < Θ) : ∃ c, Last R κ c := by
  refine exists_last hR h1 ?_
  by_contra no
  push Not at no
  exact (hΘ.2 no).not_gt l

/-- The last point of a component lies below every later root. -/
lemma last_lt {κ' : O} (h' : Root R κ') (l : Last R κ c) (lt : κ < κ') : c < κ' := by
  by_contra h
  exact lt.ne (h'.2 κ (rowOne_between hR h1 lt.le (not_lt.1 h) l.1))

/-- The explicit enumeration. -/
theorem exists_enum {Θ : O} (hΘ : Top R Θ) : ∃ w : O → O, StrictMonoOn w (Set.Iio Θ) ∧ w '' Set.Iio Θ = {H | HardWall R H} ∧
    ∀ i < Θ, ∀ κ, Base R i κ → ∀ c, Last R κ c → w i = c + (i - κ) := by
  choose b hb using exists_base hR h1
  have hl : ∀ i, ∃ c, i < Θ → Last R (b i) c := fun i => by
    by_cases h : i < Θ
    · obtain ⟨c, hc⟩ := last_of_lt hR h1 hΘ ((hb i).2.1.trans_lt h); exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h' => (h h').elim⟩
  choose c hc using hl
  have uniq : ∀ {i κ}, Base R i κ → κ = b i := fun h => le_antisymm ((hb _).2.2 _ h.1 h.2.1) (h.2.2 _ (hb _).1 (hb _).2.1)
  refine ⟨fun i => c i + (i - b i), ?_, Set.ext fun H => ⟨?_, fun hw => ?_⟩, fun i hi κ h d hd => ?_⟩
  · intro i hi j hj ij
    rcases ((hb j).2.2 _ (hb i).1 ((hb i).2.1.trans ij.le)).eq_or_lt with e | lt
    · have e' : c i = c j := (hc i hi).unique (e ▸ hc j hj)
      change c i + (i - b i) < c j + (j - b j)
      rw [e', ← e]
      refine (add_lt_add_iff_left _).2 ((add_lt_add_iff_left (b i)).1 ?_)
      rwa [Ordinal.add_sub_cancel_of_le (hb i).2.1, Ordinal.add_sub_cancel_of_le ((hb i).2.1.trans ij.le)]
    · have ij' : i < b j := by
        by_contra h; exact ((hb i).2.2 _ (hb j).1 (not_lt.1 h)).not_gt lt
      have I := (hb j).1.1.resolve_left fun e => absurd (e ▸ lt) not_lt_zero
      have hj' := (hc j hj).2 (refl hR h1 _)
      exact (I.2 (last_lt hR h1 (hb j).1 (hc i hi) lt) ((Ordinal.sub_le_self _ _).trans_lt ij')).trans_le (hj'.trans le_self_add)
  · rintro ⟨i, hi, rfl⟩
    have ci := hc i hi
    have bc : b i ≤ c i := ci.2 (refl hR h1 _)
    refine (wall_iff hR h1 (κ := b i) ⟨(hb i).1, bc.trans le_self_add, fun κ' r' le => ?_⟩ ci).2 le_self_add
    by_contra lt
    rw [not_le] at lt
    have I := r'.1.resolve_left fun e => absurd (e ▸ lt) not_lt_zero
    have i' : i < κ' := by
      by_contra h; exact ((hb i).2.2 _ r' (not_lt.1 h)).not_gt lt
    exact (I.2 (last_lt hR h1 r' ci lt) ((Ordinal.sub_le_self _ _).trans_lt i')).not_ge le
  · have bH : b H < Θ := by
      by_contra h
      have l := (not_lt.1 h).trans (hb H).2.1
      exact hw Θ l _ (lt_add_one H) (hΘ.1 _ (l.trans le_self_add))
    obtain ⟨d, hd⟩ := last_of_lt hR h1 hΘ bH
    have dH := (wall_iff hR h1 (hb H) hd).1 hw
    have bd : b H ≤ d := hd.2 (refl hR h1 _)
    let x := H - d
    have ex : d + x = H := Ordinal.add_sub_cancel_of_le dH
    have iH : b H + x ≤ H := (add_le_add_left bd x).trans_eq ex
    have hbi : b H = b (b H + x) := uniq ⟨(hb H).1, le_self_add, fun κ' r' le => (hb H).2.2 _ r' (le.trans iH)⟩
    have hi : b H + x < Θ := by
      by_contra h
      exact ((hb H).2.2 Θ (top_root hR h1 hΘ) ((not_lt.1 h).trans iH)).not_gt bH
    refine ⟨b H + x, hi, ?_⟩
    change c (b H + x) + (b H + x - b (b H + x)) = H
    have e : c (b H + x) = d := (hc _ hi).unique (hbi ▸ hd)
    rw [e, ← hbi, Ordinal.add_sub_cancel]; exact ex
  · obtain rfl := uniq h
    change c i + (i - b i) = d + (i - b i)
    rw [(hc i hi).unique hd]

end General

/-- An increasing enumeration by an initial segment is determined by its image. -/
lemma enum_unique {Θ Θ' : O} {w w' : O → O} (m : StrictMonoOn w (Set.Iio Θ)) (m' : StrictMonoOn w' (Set.Iio Θ'))
    (e : w '' Set.Iio Θ = w' '' Set.Iio Θ') : Θ' = Θ ∧ ∀ i < Θ, w' i = w i := by
  have key : ∀ {Θ Θ' : O} {w w' : O → O}, StrictMonoOn w (Set.Iio Θ) → StrictMonoOn w' (Set.Iio Θ') → w '' Set.Iio Θ = w' '' Set.Iio Θ' →
      ∀ i, i < Θ → i < Θ' ∧ w' i = w i := by
    intro Θ Θ' w w' m m' e i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      intro hi
      obtain ⟨j, hj, ej⟩ : w i ∈ w' '' Set.Iio Θ' := e ▸ ⟨i, hi, rfl⟩
      rcases lt_trichotomy j i with l | rfl | l
      · exact absurd ((ih j l (l.trans hi)).2.symm.trans ej) (m (l.trans hi) hi l).ne
      · exact ⟨hj, ej⟩
      · exfalso
        have hi' : i < Θ' := l.trans hj
        obtain ⟨p, hp, ep⟩ : w' i ∈ w '' Set.Iio Θ := e ▸ ⟨i, hi', rfl⟩
        have pi : p < i := (m.lt_iff_lt hp hi).1 (by rw [ep, ← ej]; exact m' hi' hj l)
        exact (m' (pi.trans hi') hi' pi).ne ((ih p pi hp).2.trans ep)
  exact ⟨le_antisymm (le_of_forall_lt fun i hi => (key m' m e.symm i hi).1) (le_of_forall_lt fun i hi => (key m m' e i hi).1),
    fun i hi => (key m m' e i hi).2⟩

/-- **The hard walls with addition, every order n ≥ 1.** They are enumerated by the ordinals below Θ, in one way, and w(i) = w(κ) + (i − κ) for the
greatest root κ ≤ i; w(κ) is the last ordinal with κ ≤₁ w(κ). Between two roots the walls just go on by one. -/
theorem walls_enumerated (hR : presents (· ≤ n) true R) (h1 : 1 ≤ n) : ∃ Θ, Top R Θ ∧
    (∃ w : O → O, StrictMonoOn w (Set.Iio Θ) ∧ w '' Set.Iio Θ = {H | HardWall R H}) ∧
    ∀ (Θ' : O) (w : O → O), StrictMonoOn w (Set.Iio Θ') → w '' Set.Iio Θ' = {H | HardWall R H} →
      Θ' = Θ ∧ (∀ i, ∃ κ, Base R i κ) ∧ ∀ i < Θ, ∀ κ, Base R i κ → Last R κ (w κ) ∧ w i = w κ + (i - κ) := by
  obtain ⟨Θ, hΘ⟩ := exists_top hR h1
  obtain ⟨w₀, m, im, law⟩ := exists_enum hR h1 hΘ
  refine ⟨Θ, hΘ, ⟨w₀, m, im⟩, fun Θ' w m' im' => ?_⟩
  obtain ⟨rfl, eq⟩ := enum_unique m m' (im.trans im'.symm)
  refine ⟨rfl, exists_base hR h1, fun i hi κ b => ?_⟩
  have hκ := b.2.1.trans_lt hi
  obtain ⟨c, hc⟩ := last_of_lt hR h1 hΘ hκ
  have e : w κ = c := by
    rw [eq κ hκ, law κ hκ κ ⟨b.1, le_rfl, fun _ _ h => h⟩ c hc, Ordinal.sub_self, add_zero]
  exact ⟨e ▸ hc, by rw [e, eq i hi]; exact law i hi κ b c hc⟩

/-! ### Order 1 -/

/-- The last term: with m = 1 + ζ, the last exponent of σ if m = ω^σ, otherwise 0; and the last exponent of x (0 for x = 0). -/
noncomputable def rest (ζ x : O) : O := scaleTail (1 + ζ) + powerTail x

lemma powerTail_zero : powerTail 0 = 0 := if_pos rfl

lemma scaleTail_nat (m : ℕ) (_ : 0 < m) : scaleTail (m : O) = 0 := by
  have : log ω (m : O) = 0 := Ordinal.log_eq_zero (natCast_lt_omega0 m)
  simp [scaleTail, this, powerTail]

/-- **The last c with a ≤₁ c, for a = φ_ζ(x), ζ, x < a, order 1.** -/
theorem cap_veblen (hR : presents (· ≤ 1) true R) {ζ x : O} (hζ : ζ < veblen ζ x) (hx : x < veblen ζ x) :
    Last R (veblen ζ x) (veblen ζ x * (1 + ζ) + rest ζ x) := by
  suffices h : RowOneExactCap R (veblen ζ x) (veblen ζ x * (1 + ζ) + rest ζ x) from
    ⟨(h.2 _ h.1).2 le_rfl, fun y hy => (h.2 y (presented_row_le hR le_rfl hy)).1 hy⟩
  rcases lt_or_ge ζ ω with f | f
  · obtain ⟨k, rfl⟩ := lt_omega0.1 f
    have ek : (1 : O) + k = ((k + 1 : ℕ) : O) := by rw [add_comm k 1, Nat.cast_add, Nat.cast_one]
    have e0 : rest k x = powerTail x := by rw [rest, ek, scaleTail_nat _ (Nat.succ_pos k), zero_add]
    rw [e0, ek]
    rcases k with _ | k
    · rw [Nat.cast_zero, veblen_zero_apply] at hx ⊢
      rw [show ((0 + 1 : ℕ) : O) = 1 by simp, mul_one]
      have pos : (0 : O) < ω ^ x := opow_pos _ omega0_pos
      have tl : powerTail x < ω ^ x := (powerTail_le x).trans_lt hx
      have short : ∀ l, 0 < l → l < ω ^ x → (R 1 (ω ^ x) (ω ^ x + l) ↔ 0 < x ∧ (ω : O) ^ l ∣ x) := fun l l0 lt => by
        rw [additive_short_by_division hR _ l l0 lt]
        constructor
        · rintro ⟨y, y0, e, d⟩
          obtain rfl := (isNormal_opow one_lt_omega0).strictMono.injective e
          exact ⟨y0, d⟩
        · exact fun h => ⟨x, h.1, rfl, h.2⟩
      refine ⟨le_self_add, fun y hy => ?_⟩
      obtain ⟨l, rfl⟩ := exists_add_of_le hy
      rw [add_le_add_iff_left]
      rcases eq_zero_or_pos l with rfl | l0
      · rw [add_zero]; exact iff_of_true (row_reflexive hR one_pos le_rfl _) zero_le
      have main : ∀ l, 0 < l → l < ω ^ x → (R 1 (ω ^ x) (ω ^ x + l) ↔ l ≤ powerTail x) := fun l l0 lt => by
        rw [short l l0 lt]
        rcases eq_zero_or_pos x with rfl | x0
        · rw [powerTail_zero]; exact iff_of_false (fun h => h.1.false) l0.not_ge
        · rw [powOmega_dvd_trailingPower_iff x0 l, powerTail, if_neg x0.ne']; exact and_iff_right x0
      rcases lt_or_ge l (ω ^ x) with lt | ge
      · exact main l l0 lt
      · refine iff_of_false (fun r => ?_) (tl.trans_le ge).not_ge
        rcases eq_zero_or_pos x with rfl | x0
        · have p := principal_of_row hR le_rfl r (lt_add_of_pos_right _ l0)
          have r' := rowOne_between hR le_rfl le_self_add ((add_le_add_iff_left _).2 ge) r
          rw [opow_zero] at r'
          have := (rowOne_double_iff hR zero_lt_one).1 r'
          rw [opow_one] at this
          exact one_lt_omega0.ne' this
        · have lim : Order.IsSuccLimit (ω ^ x : O) := isSuccLimit_opow_left isSuccLimit_omega0 x0.ne'
          have s := lim.isSuccPrelimit.succ_lt tl
          have := (main _ (zero_le.trans_lt (Order.lt_succ _)) s).1 (rowOne_between hR le_rfl le_self_add ((add_le_add_iff_left _).2 (s.le.trans ge)) r)
          exact this.not_gt (Order.lt_succ _)
    · have e : veblen ((k + 1 : ℕ) : O) x = finiteReachEnum k x := by rw [finiteReachEnum_eq_veblen, Nat.cast_succ]
      rw [e] at hx ⊢
      exact finiteReach_exact_cap_of_index_lt hR k x hx
  · have e : 1 + ζ = ζ := one_add_of_omega0_le f
    have := veblen_internal_exact_cap_of_index_lt hR f x hζ hx
    rw [rest, e, ← add_assoc]; exact this

/-- **The law for the hard walls of order 1 with addition.** κ = φ_ζ(x) a root, ζ, x < κ: w(κ) = κ·(1 + ζ) + s + d; and w(κ + y) = w(κ) + y up to the next root. -/
theorem law_one (hR : presents (· ≤ 1) true R) {Θ i ζ x : O} {w : O → O} (m : StrictMonoOn w (Set.Iio Θ)) (im : w '' Set.Iio Θ = {H | HardWall R H})
    (hi : i < Θ) (b : Base R i (veblen ζ x)) (hζ : ζ < veblen ζ x) (hx : x < veblen ζ x) :
    w i = veblen ζ x * (1 + ζ) + rest ζ x + (i - veblen ζ x) := by
  obtain ⟨_, _, _, h⟩ := walls_enumerated hR le_rfl
  obtain ⟨rfl, -, h⟩ := h Θ w m im
  obtain ⟨h2, h3⟩ := h i hi _ b
  rw [h3, h2.unique (cap_veblen hR hζ hx)]

/-! ### Orders n ≥ 2, before the first pair of row two -/

local notation "Q" => canon (· ≤ 1) true

lemma hQ : presents (· ≤ 1) true Q := presents_canon _ _

/-- Below the least target t of a proper pair of row two, row one is that of order 1. -/
theorem agree (hR : presents (· ≤ n) true R) (h2 : 2 ≤ n) {t : O} (none : ∀ x y, x < y → R 2 x y → t ≤ y) (y : O) (yt : y ≤ t) (x : O) :
    R 1 x y ↔ Q 1 x y := by
  have h1 : 1 ≤ n := by omega
  induction y using WellFoundedLT.induction generalizing x with
  | ind y ih =>
    rw [rowOne_iff_finiteCopy hR h1, rowOne_iff_finiteCopy hQ le_rfl]
    refine and_congr_right fun xy => ?_
    have low : ∀ j ≤ 1, ∀ u v : O, v < y → (R j u v ↔ Q j u v) := fun j j1 u v vy => by
      interval_cases j
      · exact (hR.1 _ _).trans (hQ.1 _ _).symm
      · exact ih v vy (vy.le.trans yt) u
    have high : ∀ j, 2 ≤ j → j ≤ n → ∀ u v : O, v < y → (R j u v ↔ u = v) := fun j j2 jn u v vy => by
      refine ⟨fun e => (presented_row_le hR jn e).eq_or_lt.resolve_right fun lt => ?_, fun e => e ▸ row_reflexive hR (by omega) jn _⟩
      exact (vy.trans_le yt).not_ge (none _ _ lt (presented_row_down hR h2 jn j2 e))
    constructor
    · intro H F B
      obtain ⟨g, L, K, D, A, T⟩ := H F B
      refine ⟨g, L, K, D, fun j hj u hu v hv => ?_, T⟩
      exact (low j hj u v (B v hv)).symm.trans ((A j (by omega) u hu v hv).trans (low j hj _ _ ((L v hv).trans_le xy)))
    · intro H F B
      obtain ⟨g, L, K, D, A, T⟩ := H F B
      refine ⟨g, L, K, D, fun j hj u hu v hv => ?_, T⟩
      by_cases h : j ≤ 1
      · exact (low j h u v (B v hv)).trans ((A j h u hu v hv).trans (low j h _ _ ((L v hv).trans_le xy)).symm)
      · rw [high j (by omega) hj _ _ (B v hv), high j (by omega) hj _ _ ((L v hv).trans_le xy), le_antisymm_iff, le_antisymm_iff, D u hu v hv, D v hv u hu]

/-- The first source of row two lies above the Θ of order 1. -/
theorem top_one_lt (hR : presents (· ≤ n) true R) (h2 : 2 ≤ n) {Θ₁ : O} (hΘ : Top Q Θ₁) :
    ∃ t, Θ₁ < t ∧ ∀ x y, x < y → R 2 x y → t ≤ y := by
  have h1 : 1 ≤ n := by omega
  by_cases ex : ∃ y x : O, x < y ∧ R 2 x y
  · obtain ⟨t, ⟨a, at', e⟩, m⟩ := wellFounded_lt.has_min {y : O | ∃ x, x < y ∧ R 2 x y} ex
    have none : ∀ x y, x < y → R 2 x y → t ≤ y := fun x y l r => le_of_not_gt (m y ⟨x, l, r⟩)
    refine ⟨t, ?_, none⟩
    have inc : a ∈ incomingLimits := by
      refine ⟨(additive_higher_source_epsilon_cofinal hR h1 le_rfl h2 at' e).1, fun p pa => ?_⟩
      obtain ⟨x, xa, px, hx⟩ := strict_higher_incoming_rowOne hR h1 le_rfl h2 at' e p pa
      exact ⟨x, xa, px, (agree hR h2 none a at'.le x).1 hx⟩
    have A : a ∈ allEpsLevels Q := all_levels_limit_closed (iv6_level_limit_closed hQ) _ (incomingLimits_iff.mp inc).1 (incomingLimits_iff.mp inc).2
    rw [iv6_all_levels_eq_unbounded hQ] at A
    exact (hΘ.2 A).trans_lt at'
  · exact ⟨Θ₁ + 1, lt_add_one _, fun x y l r => (ex ⟨y, x, l, r⟩).elim⟩

/-- **Orders n ≥ 2: the walls with numbers below Θ₁ are those of order 1.** -/
theorem below_first (hR : presents (· ≤ n) true R) (h2 : 2 ≤ n) {Θ Θ₁ : O} {w w₁ : O → O} (hΘ : Top Q Θ₁)
    (m : StrictMonoOn w (Set.Iio Θ)) (im : w '' Set.Iio Θ = {H | HardWall R H})
    (m₁ : StrictMonoOn w₁ (Set.Iio Θ₁)) (im₁ : w₁ '' Set.Iio Θ₁ = {H | HardWall Q H}) :
    Θ₁ ≤ Θ ∧ ∀ i < Θ₁, w i = w₁ i := by
  have h1 : 1 ≤ n := by omega
  obtain ⟨t, tt, none⟩ := top_one_lt hR h2 hΘ
  have ag := agree hR h2 none
  obtain ⟨T, hT, -, h⟩ := walls_enumerated hR h1
  obtain ⟨rfl, -, law⟩ := h Θ w m im
  obtain ⟨T₁, hT₁, -, h'⟩ := walls_enumerated hQ le_rfl
  obtain ⟨-, -, law₁⟩ := h' Θ₁ w₁ m₁ im₁
  obtain rfl := hT₁.unique hΘ
  have root : ∀ κ ≤ T₁, (Root R κ ↔ Root Q κ) := fun κ h => and_congr_right fun _ => forall_congr' fun u => imp_congr_left (ag κ (h.trans tt.le) u)
  have r₁ := top_root hQ le_rfl hΘ
  have lastlt : ∀ κ < T₁, ∀ c, Last Q κ c → c < T₁ := fun κ h c hc => last_lt hQ le_rfl r₁ hc h
  have last : ∀ κ < T₁, ∀ c, Last Q κ c → Last R κ c := fun κ h c hc => by
    have l := lastlt κ h c hc
    refine ⟨(ag c (l.trans tt).le κ).2 hc.1, fun y hy => ?_⟩
    by_contra no
    have cy := not_le.1 no
    have s : R 1 κ (Order.succ c) := rowOne_between hR h1 ((hc.2 (refl hQ le_rfl κ)).trans (Order.le_succ c)) (Order.succ_le_of_lt cy) hy
    exact (hc.2 ((ag _ ((Order.succ_le_of_lt l).trans tt.le) κ).1 s)).not_gt (Order.lt_succ c)
  have le : T₁ ≤ Θ := by
    by_contra h
    have h := not_le.1 h
    obtain ⟨c, hc⟩ := last_of_lt hQ le_rfl hΘ h
    exact ((last Θ h c hc).2 (hT.1 (Order.succ c) ((hc.2 (refl hQ le_rfl Θ)).trans (Order.le_succ c)))).not_gt (Order.lt_succ c)
  refine ⟨le, fun i hi => ?_⟩
  obtain ⟨κ, b⟩ := exists_base hQ le_rfl i
  have b' : Base R i κ := ⟨(root κ (b.2.1.trans hi.le)).2 b.1, b.2.1, fun κ' r' l => b.2.2 κ' ((root κ' (l.trans hi.le)).1 r') l⟩
  obtain ⟨l, e⟩ := law i (hi.trans_le le) κ b'
  obtain ⟨l₁, e₁⟩ := law₁ i hi κ b
  rw [e, e₁, l.unique (last κ (b.2.1.trans_lt hi) _ l₁)]

/-- **Orders n ≥ 2: the wall with number Θ₁ is the least target of a proper pair of row two.** -/
theorem at_first (hR : presents (· ≤ n) true R) (h2 : 2 ≤ n) {Θ Θ₁ : O} {w : O → O} (hΘ : Top Q Θ₁)
    (m : StrictMonoOn w (Set.Iio Θ)) (im : w '' Set.Iio Θ = {H | HardWall R H}) :
    Θ₁ < Θ ∧ IsLeast {y | ∃ x, x < y ∧ R 2 x y} (w Θ₁) := by
  have h1 : 1 ≤ n := by omega
  have ex : {y : O | ∃ x, x < y ∧ R 2 x y}.Nonempty := by
    obtain ⟨a, -, ha⟩ := exists_reflecting_above R (· ≤ n) true 0
    obtain ⟨b, ab, hb⟩ := exists_reflecting_above R (· ≤ n) true a
    exact ⟨b, a, ab, presenting_row_of_closed hR ab.le ha hb two_pos h2⟩
  obtain ⟨t, ht, mt⟩ := wellFounded_lt.has_min _ ex
  have lt : IsLeast {y : O | ∃ x, x < y ∧ R 2 x y} t := ⟨ht, fun y hy => le_of_not_gt (mt y hy)⟩
  have none : ∀ x y, x < y → R 2 x y → t ≤ y := fun x y l r => lt.2 ⟨x, l, r⟩
  obtain ⟨t', tt', none'⟩ := top_one_lt hR h2 hΘ
  obtain ⟨a, at', e⟩ := ht
  have Tt : Θ₁ < t := tt'.trans_le (none' a t at' e)
  have ag := agree hR h2 none
  have rt : Root R Θ₁ := ⟨(top_root hQ le_rfl hΘ).1, fun u hu => (top_root hQ le_rfl hΘ).2 u ((ag _ Tt.le u).1 hu)⟩
  have reach : R 1 Θ₁ t := (ag t le_rfl Θ₁).2 (hΘ.1 t Tt.le)
  have stop : ¬ R 1 Θ₁ (Order.succ t) := fun r => by
    obtain ⟨g, B, _, L, H, _⟩ := ((rowOne_iff_finiteCopy hR h1 _ _).1 r).2 {a, t} fun z hz => by
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact at'.trans (Order.lt_succ _)
      · exact (Finset.mem_singleton.1 hz) ▸ Order.lt_succ _
    have l := lt_of_not_ge ((L t (by simp) a (by simp)).not.1 at'.not_ge)
    have := none _ _ l ((H 2 h2 a (by simp) t (by simp)).1 e)
    exact ((B t (by simp)).trans Tt).not_ge this
  have last : Last R Θ₁ t := ⟨reach, fun y hy => le_of_not_gt fun l => stop (rowOne_between hR h1 (Tt.le.trans (Order.le_succ t)) (Order.succ_le_of_lt l) hy)⟩
  obtain ⟨T, hT, -, h⟩ := walls_enumerated hR h1
  obtain ⟨rfl, -, law⟩ := h Θ w m im
  have l : Θ₁ < Θ := by
    by_contra no
    have no := not_lt.1 no
    rcases no.eq_or_lt with e' | l
    · exact stop (hT.1 (Order.succ t) (e' ▸ Tt.le.trans (Order.le_succ t)) |> fun r => e' ▸ r)
    · refine l.not_ge (hΘ.2 fun y hy => ?_)
      rcases le_total y Θ₁ with c | c
      · exact (ag y (c.trans Tt.le) Θ).1 (hT.1 y hy)
      · exact rowOne_transitive hQ le_rfl ((ag Θ₁ Tt.le Θ).1 (hT.1 Θ₁ l.le)) (hΘ.1 y c)
  exact ⟨l, (law Θ₁ l Θ₁ ⟨rt, le_rfl, fun _ _ h => h⟩).1.unique last ▸ lt⟩

#print axioms at_first
#print axioms walls_enumerated
#print axioms cap_veblen
#print axioms law_one
#print axioms below_first

end LogicUnity.CrossRepo.RoadWallsAddLaw
