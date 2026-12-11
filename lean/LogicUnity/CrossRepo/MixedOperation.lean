import LogicUnity.CrossRepo.NestedOperation

/-! Literal fundamental sequences of mixed open rows and their original
additive-reflection minima. The retained prefix contributes an ordinal sum. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.AstraA2.Operators LogicUnity.Lanes.AstraA3 LogicUnity.Lanes.OpusA4
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

private theorem high_append (d : ℕ) (es fs : List ℕ) (l : Forest) :
    highMarkersD d (es ++ fs) l = highMarkersD d fs (highMarkersD d es l) := by
  induction es generalizing l with
  | nil => rfl
  | cons _ _ ih => exact ih _

private theorem high_replicate (d e n : ℕ) (l : Forest) :
    highMarkersD d (List.replicate n e) l = Term.rep (fun j => .mark j (pendingBodyD d e)) n l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ', high_append, ih, Term.rep_succ]; rfl

/-- The final marker loses one ordinary leaf and the resulting marker
is copied `2^m` times. The entire previously placed prefix is retained. -/
theorem mixed_fundamental_rows (d : ℕ) (es : List ℕ) (e : ℕ) :
    Raw.case (openRowsD d (es ++ [e+1])) = .limit ∧
      ∀ m, Raw.E (openRowsD d (es ++ [e+1])) m =
        some (openRowsD d (es ++ List.replicate (2^m) e)) := by
  let l := highMarkersD d es .nil
  let b := pendingBodyD d e
  have H : Term.Lim (atUnit .nil .nil (.mark l (.node b .nil)))
      (fun m => atUnit .nil .nil (Term.rep (fun j => .mark j b) (2^m) l)) :=
    .node (.node (.unit (.markLeaf l b)))
  have h := H.raw Cursor.root Placed.root.bound
  have bsucc : pendingBodyD d (e+1) = .node b .nil := by
    exact Term.rep_succ _ _ _
  simp only [openRowsD, high_append, highMarkersD, high_replicate, bsucc]
  exact h

private theorem epsilon_add_closed {a : O} (ea : (ω:O)^a = a) : IsPrincipal (·+·) a :=
  ea ▸ isPrincipal_add_omega0_opow _

private theorem shape_lt_epsilon {a : O} (ea : (ω:O)^a = a) (es : List ℕ) : shapeOrd es < a := by
  induction es with
  | nil => exact epsilon_pos ea
  | cons e es ih =>
    exact epsilon_add_closed ea
      (((isNormal_opow one_lt_omega0).strictMono ((natCast_lt_omega0 e).trans
        (omega_lt_of_epsilon ea))).trans_eq ea) ih

private theorem positive_shape {es : List ℕ} (he : es ≠ []) : 0 < shapeOrd es := by
  cases es with
  | nil => contradiction
  | cons e es => exact (opow_pos (e:O) omega0_pos).trans_le le_self_add

private theorem shape_replicate (es : List ℕ) (e n : ℕ) :
    shapeOrd (es ++ List.replicate n e) = shapeOrd es + (ω:O)^(e:O)*(n:O) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ', ← List.append_assoc, shapeOrd_append, ih,
      Nat.cast_succ, mul_add, mul_one, add_assoc]

private noncomputable abbrev levelAt (d : ℕ) (c : O) := Lv (Sd d) (scale 0) c

/-- The raw rank at any limit shape of a finite mixed list is the least
original epsilon source reaching that coefficient of its own power. -/
theorem original_mixed_limit_minimum (hR : presents (· ≤ 1) true R)
    (d : ℕ) (es : List ℕ) (hl : IsSuccLimit (shapeOrd es)) :
    HasRankRaw (openRowsD d es) (levelAt d (shapeOrd es) 0) ∧
      IsLeast (nestedCoefficientSources R d (shapeOrd es)) (levelAt d (shapeOrd es) 0) := by
  let c := shapeOrd es
  have cp : 0 < c := pos_of_ne_zero hl.ne_bot
  have H := Lv_least_common (good_all d) (calibrates 0) hl
  have eps : (ω:O)^(levelAt d c 0) = levelAt d c 0 := by
    have h := H.1 0 cp
    rw [Lv_zero] at h
    exact h
  have chart {a : O} (ea : (ω:O)^a = a) :
      R 1 a (nestedPower a d * c) ↔ ∀ j < c, levelAt d j a = a := by
    rw [original_all_ordinal_power_coefficients hR d ea cp (shape_lt_epsilon ea es).le,
      coefficientTest, if_pos hl, range_Lv_limit (good_all d) (calibrates 0) hl]
  exact ⟨raw_mixed_level d es hl, ⟨⟨eps, (chart eps).mpr H.1⟩,
    fun a ha => H.2 ((chart ha.1).mp ha.2)⟩⟩

/-- At positive copied height, the child is still a limit shape and a
single power coefficient describes its original reflection target. -/
theorem original_mixed_positive_fundamental (hR : presents (· ≤ 1) true R)
    (d : ℕ) (es : List ℕ) (e m : ℕ) :
    let child := es ++ List.replicate (2^m) (e+1)
    let c := shapeOrd es + (ω:O)^((e+1:ℕ):O)*((2^m:ℕ):O)
    Raw.E (openRowsD d (es ++ [e+2])) m = some (openRowsD d child) ∧
      HasRankRaw (openRowsD d child) (levelAt d c 0) ∧
      IsLeast (nestedCoefficientSources R d c) (levelAt d c 0) := by
  dsimp only
  have eq : shapeOrd (es ++ List.replicate (2^m) (e+1)) =
      shapeOrd es + (ω:O)^((e+1:ℕ):O)*((2^m:ℕ):O) := by
    exact shape_replicate es (e+1) (2^m)
  have ex : IsSuccLimit ((ω:O)^((e+1:ℕ):O)) := by
    apply isSuccLimit_opow_left isSuccLimit_omega0
    exact ne_of_gt (by exact_mod_cast (show 0 < e+1 by omega))
  have kp : (0:O) < ((2^m:ℕ):O) := by exact_mod_cast (Nat.two_pow_pos m)
  have hl : IsSuccLimit (shapeOrd (es ++ List.replicate (2^m) (e+1))) := by
    rw [eq]
    exact isSuccLimit_add _ (isSuccLimit_mul_left ex kp)
  have H := original_mixed_limit_minimum hR d _ hl
  rw [eq] at H
  exact ⟨(mixed_fundamental_rows d es (e+1)).2 m, H⟩

private theorem wide_square_limit_range (hR : presents (· ≤ 1) true R)
    {c a : O} (hc : 1 < c) (ea : (ω:O)^a = a) (ca : c < a) :
    R 1 a (nestedPower a 0*c + a*ω) ↔ a ∈ Set.range (veblenWith (levelAt 0 c) ω) := by
  let P := PowerContext.hole 0
  have floor : max c P.floor = c := by simp [P, PowerContext.floor]
  have top (u b : O) : P.sourceTop c u b = nestedPower b 0*c + b*u := by
    simp [P, PowerContext.sourceTop, PowerContext.top, PowerContext.prefix]
  have cp := zero_lt_one.trans hc
  have C := (calibrationG (good_all 0) (calibrates 0) c).1
  have base {b : O} (eb : (ω:O)^b = b) (cb : max c P.floor < b) :
      R 1 b (P.sourceTop c 0 b) ↔ b ∈ Set.range (veblenWith (levelAt 0 c) (squarePhaseShift c)) := by
    rw [floor] at cb
    rw [top, mul_zero, add_zero, original_all_ordinal_power_coefficients hR 0 eb cp cb.le]
    exact relative_coefficient_range (good_all 0) (calibrates 0) c b
  have shift : squarePhaseShift c = 0 ∨ squarePhaseShift c = 1 := by
    unfold squarePhaseShift
    split <;> simp
  have H := (P.source_chart hR cp (Or.inl hc)).phase hR C.normal shift
    (relative_coefficient_stage_eps (good_all 0) (calibrates 0) c)
    (fun {b} => base (b:=b)) ω a ea (floor.symm ▸ ca) (omega_lt_of_epsilon ea).le
  rcases shift with h | h <;>
    simpa only [top, h, zero_add, one_add_of_omega0_le (le_rfl : (ω:O) ≤ ω)] using H

private theorem mixed_finite_lower_tail (hR : presents (· ≤ 1) true R)
    (d : ℕ) {c : O} (hc : 1 < c) (n : ℕ)
    {a : O} (ea : (ω:O)^a = a) (ca : c < a) :
    R 1 a (nestedPower a (d+1)*c + nestedPower a d*(n:O)) ↔
      if n=0 then coefficientTest (Sd (d+1)) (scale 0) c a
      else Lv (Sd d) (levelAt (d+1) c) (n:O) a = a := by
  have cp := zero_lt_one.trans hc
  induction n generalizing a with
  | zero =>
    rw [Nat.cast_zero, mul_zero, add_zero, if_pos (show (0:ℕ)=0 from rfl)]
    exact original_all_ordinal_power_coefficients hR (d+1) ea cp ca.le
  | succ n ih =>
    let P := (PowerContext.hole (d+1)).extend (n:O)
    have floor : P.floor = (n:O) := by simp [P, PowerContext.floor]
    have top (b : O) : P.top c b = nestedPower b (d+1)*c + nestedPower b d*(n:O) := by
      simp [P, PowerContext.top, PowerContext.prefix]
    have C₀ := (calibrationG (good_all (d+1)) (calibrates 0) c).1
    have C := (calibrationG (good_all d) C₀ (n:O)).1
    have Psmall : max c P.floor < a := by
      rw [floor]
      exact max_lt ca ((natCast_lt_omega0 n).trans (omega_lt_of_epsilon ea))
    let start : O := if n=0 then squarePhaseShift c else 1
    have shift : start=0 ∨ start=1 := by
      unfold start squarePhaseShift
      split
      · split <;> simp
      · exact Or.inr rfl
    have eps (u i : O) :
        (ω:O)^(veblenWith (Lv (Sd d) (levelAt (d+1) c) (n:O)) (start+u) i) =
          veblenWith (Lv (Sd d) (levelAt (d+1) c) (n:O)) (start+u) i := by
      by_cases hn : n=0
      · simp only [start, hn, Nat.cast_zero, Lv_zero]
        exact relative_coefficient_stage_eps (good_all (d+1)) (calibrates 0) c u i
      · simpa only [start, if_neg hn, squarePhaseShift, if_neg (not_isSuccLimit_natCast n)] using
          relative_coefficient_stage_eps (good_all d) C₀ (n:O) u i
    have base {b : O} (eb : (ω:O)^b = b) (fb : max c P.floor < b) :
        R 1 b (P.top c b) ↔ b ∈ Set.range (veblenWith (Lv (Sd d) (levelAt (d+1) c) (n:O)) start) := by
      have K := ih eb ((le_max_left _ _).trans_lt fb)
      rw [top]
      by_cases hn : n=0
      · have L : Lv (Sd d) (levelAt (d+1) c) (n:O) = levelAt (d+1) c := by
          rw [hn, Nat.cast_zero, Lv_zero]
        rw [show start=squarePhaseShift c from if_pos hn, L]
        apply Iff.trans _ (relative_coefficient_range (good_all (d+1)) (calibrates 0) c b)
        simpa only [if_pos hn] using K
      · rw [show start=1 from if_neg hn, veblenWith_one C.normal, mem_range_deriv C.normal]
        simpa only [if_neg hn] using K
    have H := P.carry hR d cp C shift eps (fun h => (ne_of_gt hc h.1).elim) base ea Psmall
    simpa only [top, Nat.cast_succ, mul_add, mul_one, add_assoc, Lv_succ,
      if_neg (Nat.succ_ne_zero n)] using H

private theorem mixed_limit_lower_tail (hR : presents (· ≤ 1) true R)
    (d : ℕ) {c : O} (hc : 1 < c)
    {a : O} (ea : (ω:O)^a = a) (ca : c < a) :
    R 1 a (nestedPower a (d+1)*c + nestedPower a d*ω) ↔
      a ∈ Set.range (Lv (Sd d) (levelAt (d+1) c) ω) := by
  let Y (u : O) := nestedPower a (d+1)*c + nestedPower a d*u
  have N : IsNormal Y := (isNormal_add_right _).comp (isNormal_mul_right (nestedPower_pos_of_epsilon ea d))
  have low : a ≤ Y 0 := by
    change a ≤ nestedPower a (d+1)*c + nestedPower a d*0
    rw [mul_zero, add_zero]
    have low := mul_le_mul_right (Order.one_le_iff_pos.mpr (zero_lt_one.trans hc)) (nestedPower a (d+1))
    rw [mul_one] at low
    exact (epsilon_lt_nestedPower ea (d+1)).le.trans low
  have C := (calibrationG (good_all (d+1)) (calibrates 0) c).1
  rw [range_Lv_limit (good_all d) C isSuccLimit_omega0]
  constructor
  · intro reach j hj
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp hj
    have H := (mixed_finite_lower_tail hR d hc (n+1) ea ca).mp
      (rowOne_between hR le_rfl (low.trans (N.monotone zero_le))
        (N.monotone (natCast_lt_omega0 (n+1)).le) reach)
    rw [if_neg (Nat.succ_ne_zero n)] at H
    exact (calibrationG (good_all d) C ((n+1:ℕ):O)).2.2 a H (n:O)
      (Nat.cast_le.mpr (Nat.le_succ n))
  · intro fixed
    have limit := N.map_isSuccLimit isSuccLimit_omega0
    apply rowOne_right_at_limit hR le_rfl (low.trans_lt (N.strictMono omega0_pos))
      (fun _ h => limit.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro b ab bu
    obtain ⟨j,jω,bj⟩ := (N.lt_iff_exists_lt isSuccLimit_omega0).mp bu
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp jω
    apply rowOne_between hR le_rfl ab
      (bj.le.trans (N.monotone (Nat.cast_le.mpr (Nat.le_succ n))))
    apply (mixed_finite_lower_tail hR d hc (n+1) ea ca).mpr
    rw [if_neg (Nat.succ_ne_zero n)]
    exact fixed _ (natCast_lt_omega0 (n+1))

/-- Ordinal value of the open mixed forest at a given coefficient. -/
noncomputable def mixedOpenValue (d : ℕ) (c : O) : O := it (B (d+1)) c (action 0) 0

private theorem mixed_successor_epsilon (d : ℕ) (c : O) :
    (ω:O)^(mixedOpenValue d (c+1)) = mixedOpenValue d (c+1) := by
  rw [mixedOpenValue, stgG_succ_wrk (good_all d) (calibrates 0).expansive]
  have C := (calibrationG (good_all d) (calibrates 0) c).1
  exact C.epsilon _ ((good_all d).fixT C 0)

theorem mixed_successor_rank (d : ℕ) (es : List ℕ) (c : O)
    (h : shapeOrd es = c+1) : HasRankRaw (openRowsD d es) (mixedOpenValue d (c+1)) := by
  have rank := (atUnit .nil .nil (highMarkersD d es .nil)).rank
  simp only [atUnit_val, Term.eval, zero_add, highD_op] at rank
  change HasRankRaw (openRowsD d es) ((ω:O)^(ω^(mixedOpenValue d (shapeOrd es)))) at rank
  rwa [h, mixed_successor_epsilon, mixed_successor_epsilon] at rank

/-- An open successor coefficient keeps its predecessor and then has an
omega coefficient of the next lower power. -/
theorem original_mixed_successor_minimum (hR : presents (· ≤ 1) true R)
    (d : ℕ) {c : O} (hc : 1 < c)
    (bound : ∀ {a : O}, (ω:O)^a = a → c < a) :
    IsLeast {a : O | (ω:O)^a = a ∧ R 1 a (nestedPower a d*c + a^((d+1:ℕ):O)*ω)}
      (mixedOpenValue d (c+1)) := by
  have ea := mixed_successor_epsilon d c
  cases d with
  | zero =>
    have C := (calibrationG (good_all 0) (calibrates 0) c).1
    have v : mixedOpenValue 0 (c+1) = veblenWith (levelAt 0 c) ω 0 := by
      rw [mixedOpenValue, stgG_succ_wrk (good_all 0) (calibrates 0).expansive]
      exact push_zero C
    refine ⟨⟨ea, ?_⟩, ?_⟩
    · simpa only [Nat.zero_add, Nat.cast_one, opow_one] using
        (wide_square_limit_range hR hc ea (bound ea)).mpr ⟨0,v.symm⟩
    · rintro a ⟨eps, reach⟩
      simp only [Nat.zero_add, Nat.cast_one, opow_one] at reach
      obtain ⟨j,rfl⟩ := (wide_square_limit_range hR hc eps (bound eps)).mp reach
      rw [v]
      exact (isNormal_veblenWith C.normal ω).monotone zero_le
  | succ d =>
    have C := (calibrationG (good_all (d+1)) (calibrates 0) c).1
    have v : mixedOpenValue (d+1) (c+1) = Lv (Sd d) (levelAt (d+1) c) ω 0 := by
      rw [mixedOpenValue, stgG_succ_wrk (good_all (d+1)) (calibrates 0).expansive]
      exact Tx_zero (good_all d) C
    refine ⟨⟨ea, (mixed_limit_lower_tail hR d hc ea (bound ea)).mpr ⟨0,v.symm⟩⟩, ?_⟩
    rintro a ⟨eps, reach⟩
    obtain ⟨j,rfl⟩ := (mixed_limit_lower_tail hR d hc eps (bound eps)).mp reach
    rw [v]
    exact (calibrationG (good_all d) C ω).1.normal.monotone zero_le

/-- A fundamental step at height one keeps any nonempty prefix and puts the
last of the copied blocks at the omega limit of the next lower power. -/
theorem original_mixed_one_fundamental (hR : presents (· ≤ 1) true R)
    (d : ℕ) (es : List ℕ) (he : es ≠ []) (m : ℕ) :
    let k := 2^(m+1)
    let child := es ++ List.replicate k 0
    let c := shapeOrd es + ((k-1:ℕ):O)
    Raw.E (openRowsD d (es ++ [1])) (m+1) = some (openRowsD d child) ∧
      HasRankRaw (openRowsD d child) (mixedOpenValue d (c+1)) ∧
      IsLeast {a : O | (ω:O)^a = a ∧ R 1 a (nestedPower a d*c + a^((d+1:ℕ):O)*ω)}
        (mixedOpenValue d (c+1)) := by
  dsimp only
  let k := 2^(m+1)
  let c := shapeOrd es + ((k-1:ℕ):O)
  have hk : 2 ≤ k := by
    dsimp [k]
    rw [pow_succ]
    have := Nat.one_le_two_pow (n:=m)
    omega
  have positive : 0 < k-1 := by omega
  have hc : 1 < c := (Order.one_le_iff_pos.mpr (positive_shape he)).trans_lt
    ((lt_add_iff_pos_right _).mpr (by exact_mod_cast positive))
  have bound {a : O} (ea : (ω:O)^a = a) : c < a :=
    epsilon_add_closed ea (shape_lt_epsilon ea es)
      ((natCast_lt_omega0 (k-1)).trans (omega_lt_of_epsilon ea))
  have shape : shapeOrd (es ++ List.replicate k 0) = c+1 := by
    rw [shape_replicate, Nat.cast_zero, opow_zero, one_mul]
    dsimp [c]
    rw [add_assoc]
    congr 1
    exact_mod_cast (show k = k-1+1 by omega)
  exact ⟨(mixed_fundamental_rows d es 0).2 (m+1), mixed_successor_rank d _ c shape,
    original_mixed_successor_minimum hR d hc bound⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.mixed_fundamental_rows
#print axioms LogicUnity.CrossRepo.original_mixed_limit_minimum
#print axioms LogicUnity.CrossRepo.original_mixed_positive_fundamental
#print axioms LogicUnity.CrossRepo.original_mixed_successor_minimum
#print axioms LogicUnity.CrossRepo.original_mixed_one_fundamental
