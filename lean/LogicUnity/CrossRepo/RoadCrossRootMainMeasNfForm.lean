import LogicUnity.CrossRepo.RoadCrossRootMainMeasNfRight
import LogicUnity.CrossRepo.RoadCrossRootMainBenchExpDef

/-!
# Finite orders, normal patterns, and the comparison in all worlds

* `fullB_iff`: a fast test for decomposed patterns.
* `direct_fin`: a decomposed pattern has a copy along an order with m elements iff the direct program finds a tuple that uses only seeds below m.
* `seeds_bound`: the least copy uses at most as many seeds as there are points that the pattern calls closed.
* `finite_bound`: **every pattern with a copy along some order has one along every order with at least k elements**, where k is the number of its points
  with a positive fact "closed"; so n elements are enough for n points. `finite_sharp`: for each n this number is needed.
* `npat`: the normal pattern of a point along ω; `npat_least`: its first point has the given value in the least copy; `npat_iff`: two names give the
  same point iff the normal patterns are equal. `nform`: the normal pattern of a pointed pattern, from the direct program.
* `directTest_eq`, `direct_tests`: the comparison by the direct program decides the order of names in all worlds of the level `decomp`; as a function it is
  the test `decompTest`, so it is primitive recursive.
-/

namespace LogicUnity.CrossRepo.MainMeasNf
open Ordinal Set Cardinal
open LogicUnity.CrossRepo.MainCoitPart (W W_pos)
open LogicUnity.CrossRepo.MainMeasCalc (val val_dl norm Nm nf nf_idem nlt ren)
open LogicUnity.CrossRepo.MainMeasSum
open LogicUnity.CrossRepo.MainMeasPat
open LogicUnity.CrossRepo.MainMeasExp
open LogicUnity.CrossRepo.MainBench (cop_map alk_map DPat decomp world_least decompTest decompTest_primrec Iterate)

set_option autoImplicit false

universe u v w

/-! ### A fast test for decomposed patterns -/

/-- A point has a word after k rounds iff it is built after k rounds. -/
theorem rnd_stage (D : Dat) (ρ : List ℕ) : ∀ k a, ((rnd D ρ k).getD a none).isSome = true ↔ a ∈ stage D k := by
  intro k
  induction k with
  | zero => intro a; simp [rnd, stage]
  | succ k ih =>
    intro a
    rw [rnd, getD_range, mem_stage]
    by_cases ha : a < D.1
    swap
    · simp [ha]
    rw [if_pos ha, List.findSome?_isSome_iff]
    simp only [ha, true_and]
    refine exists_congr fun f => and_congr_right fun _ => ?_
    unfold tr Shows
    by_cases c1 : f.2 = true ∧ In D.1 f.1
    swap
    · rw [if_neg c1]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun h => c1 ⟨h.1, h.2.1⟩
    rw [if_pos c1]
    simp only [c1.1, c1.2, true_and]
    by_cases c2 : f.1.1 = 4 ∧ f.1.2.1 = a
    · rw [if_pos c2]; simp [c2]
    rw [if_neg c2]
    simp only [c2, false_or]
    by_cases c3 : f.1.1 = 1 ∧ f.1.2.2.2 = a
    swap
    · rw [if_neg c3]; simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact fun h => c3 ⟨h.1, h.2.1⟩
    rw [if_pos c3]
    simp only [c3.1, c3.2, true_and]
    by_cases c4 : f.1.2.1 = a ∧ f.1.2.2.1 = a
    · rw [if_pos c4]; simp [c4]
    rw [if_neg c4]
    simp only [c4, false_or]
    rw [← ih, ← ih]
    cases (rnd D ρ k).getD f.1.2.1 none <;> cases (rnd D ρ k).getD f.1.2.2.1 none <;> simp

/-- **A fast test for decomposed patterns**: all points have words, and indecomposable points are ordered. -/
def fullB (D : Dat) : Bool :=
  let W := rnd D [] D.1
  ((List.range D.1).all fun a => (W.getD a none).isSome) && decide (∀ f ∈ D.2, ∀ g ∈ D.2, Dcd D f g)

theorem fullB_iff (D : Dat) : fullB D = true ↔ IsFull D := by
  simp only [fullB, Bool.and_eq_true, List.all_eq_true, List.mem_range, decide_eq_true_eq, rnd_stage]
  exact Iff.rfl

/-! ### Finite orders -/

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) {D : Dat}

/-- **Occurrence along finite orders by the direct program.** -/
theorem direct_fin (F : IsFull D) (m : ℕ) : (∃ x : Fin D.1 → (plus r h).Iter (Fin m), Cop r h (patx D) x) ↔
    ∃ v, direct D = some v ∧ Before D.1 m v := by
  have hσ : StrictMono (Fin.val : Fin m → ℕ) := fun _ _ l => l
  constructor
  · rintro ⟨x, hx⟩
    choose X hX using fun a => all_named r h (x a)
    obtain rfl : (fun a => pt r h (X a)) = x := funext hX
    have hy := (cop_map r h r h hσ X _).mpr hx
    obtain ⟨v, e, l⟩ := (direct_iff r h F).mp ⟨_, hy⟩
    refine ⟨v, e, fun a ha => (cmp_iff r h _ _).mpr ((l.2 _ hy ⟨a, ha⟩).trans_lt ((before_iff r h _ m).mpr fun t ht i hi => ?_))⟩
    obtain ⟨⟨_ | j, k⟩, -, rfl⟩ := List.mem_map.mp ht
    · exact absurd hi (by simp [ren])
    · rw [← Option.some.inj hi]; exact j.2
  · rintro ⟨v, e, b⟩
    have l := direct_some r h F e
    have ex (a : Fin D.1) : ∃ K : Tm (Fin m), K.map (ren Fin.val) = nrm (nmA v a) := by
      refine pull _ ((before_iff r h _ m).mp ?_)
      rw [(pt_eq_iff r h _ _).mpr (nrm_idem _)]
      exact (cmp_iff r h _ _).mp (b a a.2)
    choose K hK using ex
    refine ⟨fun a => pt r h (K a), (cop_map r h r h hσ K _).mp ?_⟩
    have : (fun a => pt r h ((K a).map (ren Fin.val))) = pts r h D.1 v := funext fun a => by
      rw [hK]; exact (pt_eq_iff r h _ _).mpr (nrm_idem _)
    rw [this]; exact l.1

end

/-- Below a multiple of ω^ω one can add ω^j. -/
theorem below_V {a : Ordinal.{u}} {p : ℕ} (j : ℕ) (h : a < V * ((p + 1 : ℕ) : Ordinal.{u})) : a + W j < V * ((p + 1 : ℕ) : Ordinal.{u}) := by
  have v : (V : Ordinal.{u}) ≠ 0 := (opow_pos _ omega0_pos).ne'
  have q : a / V < ((p + 1 : ℕ) : Ordinal.{u}) := (lt_mul_iff_div_lt v).mp h
  have pr : IsPrincipal (· + ·) (V : Ordinal.{u}) := isPrincipal_add_omega0_opow _
  have e : a + W j = V * (a / V) + (a % V + W j) := by rw [← add_assoc, div_add_mod]
  rw [e]
  refine lt_of_lt_of_le ((add_lt_add_iff_left _).mpr (pr (mod_lt _ v) (W_lt_V j))) ?_
  rw [← mul_add_one]
  exact mul_le_mul_right (Order.add_one_le_of_lt q) _

open Classical in
/-- **The greedy sequence uses at most one block for each closed exponent.** -/
theorem grd_block {S : Sys} {G : ℕ → ℕ → ℕ → Prop} {g : ℕ → Ordinal.{u}} (lt : ∀ {c i f}, G c i f → c < f) (H : Grd S G g) :
    ∀ d, g d < V * ((((Finset.range (d+1)).filter S.Cl).card + 1 : ℕ) : Ordinal.{u}) := by
  have mono {p q : ℕ} (l : p ≤ q) : V * ((p + 1 : ℕ) : Ordinal.{u}) ≤ V * ((q + 1 : ℕ) : Ordinal.{u}) :=
    mul_le_mul_right (Nat.cast_le.mpr (by omega)) _
  have pos (p : ℕ) : 0 < V * ((p + 1 : ℕ) : Ordinal.{u}) := mul_pos (opow_pos _ omega0_pos) (by exact_mod_cast Nat.succ_pos p)
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    have up {c : ℕ} (hc : c < d) : ((Finset.range (c+1)).filter S.Cl).card ≤ ((Finset.range d).filter S.Cl).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hc))
    have up' : ((Finset.range d).filter S.Cl).card ≤ ((Finset.range (d+1)).filter S.Cl).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono (Nat.le_succ d)))
    have base {b} (hb : Base G g d b) : b < V * ((((Finset.range d).filter S.Cl).card + 1 : ℕ) : Ordinal.{u}) := by
      rcases hb.one with ⟨-, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨c, i, k, rfl⟩
      · exact pos _
      · rw [← W_zero]; exact below_V 0 ((ih e (Nat.lt_succ_self e)).trans_le (mono (up (Nat.lt_succ_self e))))
      · exact below_V i ((ih c (lt k)).trans_le (mono (up (lt k))))
    rcases H d with ⟨c, j, hc, -, e⟩ | ⟨b, hb, cl, k⟩ | ⟨-, b, hb, -, n, e, -⟩
    · rw [e]; exact below_V j ((ih c hc).trans_le (mono ((up hc).trans up')))
    · rcases k with ⟨-, -, e⟩ | ⟨-, -, -, k⟩
      · rw [e]; exact pos _
      · refine (k _ (dvd_mul_right _ _) (base hb)).trans_lt ((mul_lt_mul_iff_right₀ (opow_pos _ omega0_pos)).mpr (Nat.cast_lt.mpr ?_))
        have : (Finset.range (d+1)).filter S.Cl = insert d ((Finset.range d).filter S.Cl) := by
          rw [Finset.range_add_one, Finset.filter_insert, if_pos cl]
        rw [this, Finset.card_insert_of_notMem (by simp)]
        omega
    · have : ∀ n : ℕ, b + n < V * ((((Finset.range d).filter S.Cl).card + 1 : ℕ) : Ordinal.{u}) := by
        intro n
        induction n with
        | zero => simpa using base hb
        | succ n ihn => rw [Nat.cast_succ, ← add_assoc, ← W_zero]; exact below_V 0 ihn
      rw [e]; exact (this n).trans_le (mono up')

/-- The points with a positive fact "closed". -/
def clp (D : Dat) : List ℕ := (List.range D.1).filter fun a => D.2.any fun f => f.2 && decide (f.1.1 = 2 ∧ f.1.2.1 = a ∧ In D.1 f.1)

/-- **The least copy of a decomposed pattern uses at most as many seeds as there are closed points.** -/
theorem seeds_bound {D : Dat} (F : IsFull D) {v : List (Tm ℕ)} (e : direct D = some v) {m : ℕ} (hm : (clp D).length ≤ m) : Before D.1 m v := by
  classical
  have r₁ := isRegular_aleph_one.{0}
  have h₁ := aleph0_lt_aleph_one.{0}
  obtain ⟨_, -, cw⟩ := copy_words r₁ h₁ F (direct_some r₁ h₁ F e).1
  unfold direct at e
  simp only at e
  split_ifs at e
  obtain rfl := Option.some.inj e
  set Q := dta D (wrds D) with hQ
  let G := gaps Q.P Q.N
  have hG := gaps_rules Q
  have B := grd_block (S := Q.sys) hG.lt (vals_grd Q G fun _ _ _ k => hG.lt k)
  -- each closed rank comes from a closed point
  have few (d : ℕ) : ((Finset.range (d+1)).filter Q.sys.Cl).card ≤ (clp D).length := by
    have sub : (Finset.range (d+1)).filter Q.sys.Cl ⊆ (clp D).toFinset.image fun a => (sing (nmA (wrds D) a)).getD 0 := by
      intro c hc
      have hc : c ∈ uns D (wrds D) 2 true := (Finset.mem_filter.mp hc).2
      obtain ⟨f, hf, h1, h2, h3, h4⟩ := mem_uns.mp hc
      refine Finset.mem_image.mpr ⟨f.1.2.1, List.mem_toFinset.mpr ?_, by rw [h4]; rfl⟩
      simp only [clp, List.mem_filter, List.mem_range, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨h3.1, f, hf, h1, h2, rfl, h3⟩
    exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (List.toFinset_card_le _))
  have ixb (d : ℕ) : ix (gv Q G d) ≤ m := by
    have := (B d).trans_le (mul_le_mul_right (Nat.cast_le.mpr (Nat.succ_le_succ (few d))) _)
    have l : V * (ix (gv Q G d) : Ordinal.{0}) < V * (((clp D).length + 1 : ℕ) : Ordinal.{0}) := le_self_add.trans_lt this
    have := Nat.cast_lt.mp ((mul_lt_mul_iff_right₀ V_pos).mp l)
    omega
  intro a ha
  refine (cmp_iff r₁ h₁ _ _).mpr ((before_iff r₁ h₁ _ m).mpr fun t ht i hi => ?_)
  rw [cand, nmA_map] at ht
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp ht
  obtain ⟨c, rfl⟩ := (cw a ha).1.seeds y hy
  have val : ix ((expo D (wrds D)).getD c (none, [])) ≤ m := by
    by_cases hc : c < (reps D).length + 1
    · rw [show expo D (wrds D) = vals Q G ((reps D).length + 1) from rfl, vals_get Q G hc]; exact ixb c
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [show expo D (wrds D) = vals Q G ((reps D).length + 1) from rfl, vals_length]; omega)]
      exact Nat.zero_le m
  have hi : ((expo D (wrds D)).getD c (none, [])).1 = some i := hi
  rw [ix, hi] at val
  exact val

/-- The code of a list of signed facts. -/
def codeP {n : ℕ} (P : List (Fx n × Bool)) : Dat := (n, P.map fun f => (codex f.1, f.2))

theorem patx_codeP {n : ℕ} (P : List (Fx n × Bool)) : (patx (codeP P) : List (Fx n × Bool)) = P := patx_code P

theorem built_mono {n : ℕ} {P Q : List (Fx n × Bool)} (h1 : ∀ a, (.ind a, true) ∈ P → (.ind a, true) ∈ Q)
    (h2 : ∀ a b c, (.base (.sum a b c), true) ∈ P → (.base (.sum a b c), true) ∈ Q) {a : Fin n} (B : Built P a) : Built Q a := by
  induction B with
  | zero a m => exact .zero a (h2 _ _ _ m)
  | ind a m => exact .ind a (h1 _ m)
  | sum a b c m _ _ iha ihb => exact .sum a b c (h2 _ _ _ m) iha ihb

open Classical in
/-- The number of points with a positive fact "closed". -/
noncomputable def nclosed {n : ℕ} (P : List (Fx n × Bool)) : ℕ := (Finset.univ.filter fun a : Fin n => ((.base (.closed a), true) : Fx n × Bool) ∈ P).card

theorem nclosed_le {n : ℕ} (P : List (Fx n × Bool)) : nclosed P ≤ n := (Finset.card_le_univ _).trans (Fintype.card_fin n).le

section
variable {θ θ' : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) (r' : θ'.IsRegular) (h' : ℵ₀ < θ')

/-- **The bound for finite orders**: a pattern with a copy along some order has a copy along every order with at least as many elements as the
pattern has points with a positive fact "closed". So n elements are enough for n points. The pattern need not be decomposed. -/
theorem finite_bound {n : ℕ} {P : List (Fx n × Bool)} {I : Type v} [LinearOrder I] (x : Fin n → (plus r h).Iter I) (hx : Cop r h P x)
    {J : Type w} [LinearOrder J] (hJ : (nclosed P : Cardinal.{w}) ≤ #J) : ∃ y : Fin n → (plus r' h').Iter J, Cop r' h' P y := by
  classical
  have all {m : ℕ} (P : List (Fx m × Bool)) : ∀ f ∈ P, f.1.In fun _ => True := fun f _ => by rcases f with ⟨f | a | ⟨j, a, b⟩, c⟩ <;> trivial
  obtain ⟨y, al⟩ := alk_infinite r h r' h' (J := ℕ) x
  have hy := al.copy (all P) hx
  obtain ⟨N, hN⟩ := exists_bound P
  obtain ⟨m, Q, e, X, inj, F, -, hX, eX, sub⟩ := in_closed r' h' hN y hy
  -- the closed pattern without the facts "closed" that P does not have
  let keep (f : Fx m × Bool) : Prop := ∀ b, f = (.base (.closed b), true) → ∃ a, ((.base (.closed a), true) : Fx n × Bool) ∈ P ∧ e a = b
  let Q' := Q.filter fun f => decide (keep f)
  have memQ {f} : f ∈ Q' ↔ f ∈ Q ∧ keep f := by rw [List.mem_filter, decide_eq_true_iff]
  have F' : Full Q' := by
    refine ⟨fun a => built_mono (fun a k => memQ.mpr ⟨k, fun b c => by simp at c⟩) (fun a b c k => memQ.mpr ⟨k, fun b c => by simp at c⟩) (F.1 a),
      fun a b ne ha hb => ?_⟩
    obtain ⟨c, hc⟩ := F.2 a b ne (memQ.mp ha).1 (memQ.mp hb).1
    exact ⟨c, memQ.mpr ⟨hc, fun b c => by simp at c⟩⟩
  have F2 : IsFull (codeP Q') := (isFull_iff _).mpr (by
    have := F'
    rw [← patx_codeP Q'] at this
    exact this)
  have cQ : Cop r' h' (patx (codeP Q') : List (Fx m × Bool)) X := by
    rw [patx_codeP]; exact fun f hf => hX f (memQ.mp hf).1
  have few : (clp (codeP Q')).length ≤ nclosed P := by
    have nd : (clp (codeP Q')).Nodup := (List.nodup_range).filter _
    rw [← List.toFinset_card_of_nodup nd]
    refine (Finset.card_le_card (t := (Finset.univ.filter fun a : Fin n => ((.base (.closed a), true) : Fx n × Bool) ∈ P).image fun a => (e a).val)
      fun c hc => ?_).trans Finset.card_image_le
    simp only [clp, List.mem_toFinset, List.mem_filter, List.mem_range, List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
    obtain ⟨-, f, hf, h1, h2, h3, -⟩ := hc
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hf
    obtain ⟨g, s⟩ := g
    obtain rfl : s = true := h1
    rcases g with (⟨a, b⟩ | ⟨a, b, d⟩ | a | a) | a | ⟨j, a, b⟩
    · exact absurd h2 (by simp [codex, code])
    · exact absurd h2 (by simp [codex, code])
    · obtain ⟨a', ha', e'⟩ := (memQ.mp hg).2 a rfl
      exact Finset.mem_image.mpr ⟨a', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, by rw [e']; exact h3⟩
    · exact absurd h2 (by simp [codex, code])
    · exact absurd h2 (by simp [codex])
    · exact absurd h2 (by simp [codex])
  obtain ⟨v, ev, -⟩ := (direct_iff r' h' F2).mp ⟨X, cQ⟩
  obtain ⟨Y, hY⟩ := (direct_fin r' h' F2 (nclosed P)).mpr ⟨v, ev, seeds_bound F2 ev few⟩
  -- the points of P along the first elements, and then along J
  obtain ⟨A, hA⟩ := Cardinal.exists_finset_le_card J (nclosed P) hJ
  obtain ⟨B, -, hB⟩ := Finset.exists_subset_card_eq hA
  let σ := B.orderEmbOfFin hB
  have hY' : Cop r' h' P (Y ∘ e) := fun f hf => by
    have : ((f.1.map e, f.2) : Fx m × Bool) ∈ Q' := memQ.mpr ⟨sub f hf, fun b c => by
      obtain ⟨(⟨a, b⟩ | ⟨a, b, d⟩ | a | a) | a | ⟨j, a, b⟩, s⟩ := f <;> simp [Fx.map] at c
      exact ⟨a, c.2 ▸ hf, c.1⟩⟩
    rw [← fholds_map]
    exact hY _ ((patx_codeP Q').symm ▸ this)
  choose K hK using fun a => all_named r' h' ((Y ∘ e) a)
  rw [← (funext hK : (fun a => pt r' h' (K a)) = Y ∘ e)] at hY'
  exact ⟨_, (cop_map r' h' r' h' σ.strictMono K P).mpr hY'⟩

/-- n closed points in increasing order, not 0 and not 1. -/
def chainP (n : ℕ) : List (Fx n × Bool) := (List.finRange n).flatMap fun a => [(.base (.closed a), true), (.ind a, true), (.base (.one a), false)] ++
  (List.finRange n).map fun b => (.base (.lt a b), decide (a < b))

/-- **The bound is the right one**: n closed points above 1 need n indices, and n are enough. -/
theorem finite_sharp (n : ℕ) (J : Type w) [LinearOrder J] : (∃ y : Fin n → (plus r h).Iter J, Cop r h (chainP n) y) ↔ (n : Cardinal.{w}) ≤ #J := by
  have mem {f : Fx n × Bool} : f ∈ chainP n ↔ ∃ a, f = (.base (.closed a), true) ∨ f = (.ind a, true) ∨ f = (.base (.one a), false) ∨
      ∃ b, f = (.base (.lt a b), decide (a < b)) := by
    simp [chainP, eq_comm]
  constructor
  · rintro ⟨y, H⟩
    have ex (a : Fin n) : ∃ j : J, y a = (plus r h).seed j := by
      have c : Closed r h (y a) := (H _ (mem.mpr ⟨a, .inl rfl⟩)).mpr rfl
      have i : Ind r h (y a) := (H _ (mem.mpr ⟨a, .inr (.inl rfl)⟩)).mpr rfl
      have o : y a ≠ pt r h [(none, [])] := fun e => Bool.false_ne_true ((H _ (mem.mpr ⟨a, .inr (.inr (.inl rfl))⟩)).mp e)
      rcases (closed_iff r h _).mp c with e | e | e
      · exact absurd e (ind_ne r h i)
      · exact absurd e o
      · exact e
    choose f hf using ex
    have inj : Function.Injective f := fun a b e => by
      have eq : y a = y b := by rw [hf, hf, e]
      rcases lt_trichotomy a b with l | l | l
      · exact absurd ((H _ (mem.mpr ⟨a, .inr (.inr (.inr ⟨b, rfl⟩))⟩)).mpr (decide_eq_true l)) (by rw [fholds, holds, eq]; exact lt_irrefl _)
      · exact l
      · exact absurd ((H _ (mem.mpr ⟨b, .inr (.inr (.inr ⟨a, rfl⟩))⟩)).mpr (decide_eq_true l)) (by rw [fholds, holds, eq]; exact lt_irrefl _)
    have := Cardinal.mk_le_of_injective (α := ULift.{w} (Fin n)) (β := J) (f := fun a => f a.down) fun a b e => ULift.ext _ _ (inj e)
    simpa using this
  · intro hJ
    obtain ⟨A, hA⟩ := Cardinal.exists_finset_le_card J n hJ
    obtain ⟨B, -, hB⟩ := Finset.exists_subset_card_eq hA
    let σ := B.orderEmbOfFin hB
    refine ⟨fun a => pt r h [(some (σ a), [])], fun f hf => ?_⟩
    obtain ⟨a, rfl | rfl | rfl | ⟨b, rfl⟩⟩ := mem.mp hf
    · exact iff_of_true (closed_base r h _) rfl
    · exact iff_of_true (ind_pt r h _) rfl
    · refine iff_of_false (fun e => ?_) Bool.false_ne_true
      have := (pt_eq_iff r h _ _).mp e
      have : ([(some (σ a), [])] : Tm J) = [(none, [])] := this
      simp at this
    · refine (cmp_iff r h _ _).symm.trans ?_
      rw [decide_eq_true_iff, ← σ.lt_iff_lt]
      change ltG nlt [((some (σ a), []) : Nm J)] [(some (σ b), [])] = true ↔ _
      rw [ltG_cons, ltG_nil]
      simp [nlt_iff]

end

/-! ### Normal patterns -/

/-- The number of the seeds that are needed. -/
def sdt (L : Tm ℕ) : ℕ := ((nrm L).map ix).foldr max 0

/-- The name, and the seeds up to the last one that occurs. -/
def npV (L : Tm ℕ) : List (Tm ℕ) := nrm L :: (List.range (sdt L)).map fun i => [(some i, [])]

/-- A bound for the powers. -/
def npN (L : Tm ℕ) : ℕ := ((nrm L).flatMap Prod.snd).foldr max 0 + 1

/-- **The normal pattern of a name**: all facts about the closure of the name and its seeds, with j up to the powers that occur. Its point is 0. -/
def npat (L : Tm ℕ) : Dat := tyN (npN L) (npV L)

theorem npat_pos (L : Tm ℕ) : 0 < (npat L).1 := by
  change 0 < (clo (npV L)).length
  simp [clo, npV]

theorem npat_full (L : Tm ℕ) : IsFull (npat L) := (isFull_iff _).mpr (tyN_full isRegular_aleph_one.{0} aleph0_lt_aleph_one.{0} _ _).1

section
variable {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ)

/-- **Every point along ω is the value of its normal pattern.** -/
theorem npat_least (L : Tm ℕ) : ∃ X : Fin (npat L).1 → (plus r h).Iter ℕ, IsLeast' r h (patx (npat L)) X ∧ X ⟨0, npat_pos L⟩ = pt r h L := by
  refine ⟨ptl r h (clo (npV L)), tyN_least r h (fun K hK t ht k hk => ?_) (fun i hi k hk => ?_), (pt_eq_iff r h _ _).mpr (nrm_idem L)⟩
  · rcases List.mem_cons.mp hK with rfl | hK
    · rw [nrm_idem] at ht
      exact Nat.lt_succ_of_le (le_foldr_max (List.mem_flatMap.mpr ⟨t, ht, hk⟩))
    · obtain ⟨i, -, rfl⟩ := List.mem_map.mp hK
      have ht : t ∈ ([(some i, [])] : Tm ℕ) := ht
      rw [List.mem_singleton.mp ht] at hk
      exact absurd hk List.not_mem_nil
  · have hi : i < sdt L := by
      obtain ⟨K, hK, t, ht, e⟩ := hi
      rcases List.mem_cons.mp hK with rfl | hK
      · rw [nrm_idem] at ht
        have : ix t ≤ sdt L := le_foldr_max (List.mem_map_of_mem ht)
        rw [ix, e] at this
        exact this
      · obtain ⟨i', hi', rfl⟩ := List.mem_map.mp hK
        have ht : t ∈ ([(some i', [])] : Tm ℕ) := ht
        rw [List.mem_singleton.mp ht] at e
        rw [← Option.some.inj e]; exact List.mem_range.mp hi'
    exact ⟨[(some k, [])], List.mem_cons_of_mem _ (List.mem_map.mpr ⟨k, List.mem_range.mpr (hk.trans hi), rfl⟩), (some k, []), List.mem_cons_self, rfl⟩

theorem npat_value (L : Tm ℕ) : ∃ v, direct (npat L) = some v ∧ pt r h (nmA v 0) = pt r h L := by
  obtain ⟨X, hX, e⟩ := npat_least r h L
  obtain ⟨v, ev, l⟩ := (direct_iff r h (npat_full L)).mp ⟨X, hX.1⟩
  refine ⟨v, ev, ?_⟩
  rw [← e, least_unique r h hX l]; rfl

/-- **Two names give the same point iff their normal patterns are equal.** -/
theorem npat_iff (L L' : Tm ℕ) : npat L = npat L' ↔ pt r h L = pt r h L' := by
  constructor
  · intro e
    obtain ⟨v, h1, h2⟩ := npat_value r h L
    obtain ⟨v', h3, h4⟩ := npat_value r h L'
    rw [e, h3] at h1
    rw [← h2, ← h4, Option.some.inj h1]
  · intro e
    have e := (pt_eq_iff r h _ _).mp e
    simp only [npat, npN, npV, sdt, e]

/-- **The normal pattern of a pointed pattern**, by the direct program. -/
def nform (D : Dat) (a : ℕ) : Dat := npat (nmA ((direct D).getD []) a)

/-- **Two pointed patterns name the same point iff their normal patterns are equal.** -/
theorem nform_iff {D D' : Dat} (F : IsFull D) (F' : IsFull D') {x : Fin D.1 → (plus r h).Iter ℕ} {y : Fin D'.1 → (plus r h).Iter ℕ}
    (hx : IsLeast' r h (patx D) x) (hy : IsLeast' r h (patx D') y) (a : Fin D.1) (b : Fin D'.1) : nform D a = nform D' b ↔ x a = y b := by
  obtain ⟨v, e, l⟩ := (direct_iff r h F).mp ⟨x, hx.1⟩
  obtain ⟨w, e', l'⟩ := (direct_iff r h F').mp ⟨y, hy.1⟩
  rw [least_unique r h hx l, least_unique r h hy l', nform, nform, npat_iff r h, e, e']
  exact Iff.rfl

end

/-! ### The comparison in all worlds -/

/-- The test of names by the direct program. -/
def directTest (q : (DPat × ℕ) × (DPat × ℕ)) : Bool := !cmpD q.2.1.1 q.2.2 q.1.1.1 q.1.2

theorem direct_length {D : Dat} {v : List (Tm ℕ)} (e : direct D = some v) : v.length = D.1 := by
  unfold direct at e
  simp only at e
  split_ifs at e
  rw [← Option.some.inj e, cand, List.length_map, wrds, List.length_map]
  cases h : D.1 with
  | zero => simp [rnd]
  | succ n => simp [rnd, h]

theorem leastOf_length {D : Dat} {v : List (Tm ℕ)} (e : leastOf D = some v) : v.length = D.1 :=
  (mem_words.mp (List.mem_filter.mp (List.mem_of_mem_head? e)).1).1

theorem same_names {D : Dat} (F : IsFull D) (a : ℕ) {θ : Cardinal.{u}} (r : θ.IsRegular) (h : ℵ₀ < θ) :
    pt r h (nmA ((direct D).getD []) a) = pt r h (nmA ((leastOf D).getD []) a) := by
  have := direct_leastOf r h F
  cases e : direct D with
  | none =>
    rw [e] at this
    cases e' : leastOf D with
    | none => rfl
    | some w => rw [e'] at this; exact absurd this (by simp)
  | some v =>
    rw [e] at this
    cases e' : leastOf D with
    | none => rw [e'] at this; exact absurd this (by simp)
    | some w =>
      rw [e'] at this
      by_cases ha : a < D.1
      · exact congrFun (Option.some.inj this) ⟨a, ha⟩
      · have l1 := direct_length e
        have l2 := leastOf_length e'
        have o {v : List (Tm ℕ)} (l : v.length = D.1) : nmA v a = [] := by
          rw [nmA, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
        rw [Option.getD_some, Option.getD_some, o l1, o l2]

/-- **The direct comparison is the same function as the comparison by search**, on all pairs of pointed decomposed patterns. -/
theorem directTest_eq : directTest = decompTest := by
  have r₁ := isRegular_aleph_one.{0}
  have h₁ := aleph0_lt_aleph_one.{0}
  funext ⟨⟨D, a⟩, ⟨D', b⟩⟩
  change (!cmp _ _) = !cmp _ _
  congr 1
  rw [Bool.eq_iff_iff, cmp_iff r₁ h₁, cmp_iff r₁ h₁, same_names D'.2 b r₁ h₁, same_names D.2 a r₁ h₁]
  exact Iff.rfl

/-- So it is primitive recursive. -/
theorem directTest_primrec : Primrec directTest := directTest_eq ▸ decompTest_primrec

/-- **The direct program compares the names in every world**: along all well-orders, for all regular uncountable θ. -/
theorem direct_tests (w : Iterate.{u, v}) : decomp.Tests directTest w := by
  intro D D' o o'
  obtain ⟨F, l, hF⟩ := world_least w.reg w.unc w.I
  obtain ⟨x, y, hx, hy, e⟩ := hF D D' o o'
  refine ⟨_, _, l D o, l D' o', fun a b => ?_⟩
  refine Iff.trans ?_ (((e a b).trans (cmpD_iff w.reg w.unc D'.2 D.2 hy hx b a).symm).not.symm.trans not_lt)
  change (!cmpD D'.1 b D.1 a) = true ↔ _
  simp

/-- One comparison for all worlds, by the direct program. -/
theorem direct_uniform : (decomp.{u, v}).Uniform := ⟨directTest, directTest_primrec.to_comp, direct_tests⟩

end LogicUnity.CrossRepo.MainMeasNf
