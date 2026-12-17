import LogicUnity.CrossRepo.Gain2SvoCollapse

/-!
# Exact Calibration of `BOCutSeries.gain 2 = ψ_S(SVO_Ω)`

Establishes unconditionally in ZFC the exact equality:

  `BOCutSeries.gain 2 = Gain2SvoCollapse.psiS Gain2SvoCollapse.svoOmega 0`

by proving the matching single-cardinal (`Ω = ω₁`) collapsing upper bound
`BOCutSeries.gain 2 ≤ psiS svoOmega 0` directly on `Gain2SvoCollapse`'s finite-arity Veblen
collapsing system (`HullS`, `ReflectS`, `psiS`, `peel`, `FiniteArityVeblen.Sec`) and combining
it with A-R1178 (`Gain2SvoCollapse.psiS_svoOmega_le_gain2`).

## Architecture
1. **Section 1 (`SafeS`, `CapS`, `dialogS`, `AllS`, `runCapS`)**: Lifts `O13Gain2`'s cap
   semantics to `Gain2SvoCollapse.HullS`/`ReflectS`/`psiS` at `Ω = ω₁`.
2. **Section 2 (`BoundDS`)**: Structural non-circular `D`-bound `BoundDS → AllS` with closure
   under `hang`, `request`, and `seed`.
3. **Section 3 (`BoundUS`, `BoundCS`)**: Higher-order bounds indexed directly by
   `Sec m (peel m band l) α (ξ + 1)`, with the exact definitional shift
   `BoundUS (m + 1) q l γ u ↔ BoundUS m q (l ++ [γ]) 0 u`, calibrating `seed`, `wood`, `query`,
   `mu` (`m = 1`), `bark`, `queryB`, and `nu` (`m → m + 1`).
4. **Section 4 (`boundDS_inner`, `gain2_eq_psiS_svoOmega`)**: Shows
   `BoundDS 0 svoOmega O15Gain2.inner`, deduces `BOCutSeries.gain 2 ≤ psiS svoOmega 0`, and
   combines with `Gain2SvoCollapse.psiS_svoOmega_le_gain2` for the exact equality and full
   landmark chain.
-/

namespace LogicUnity.CrossRepo.Gain2SvoExact

open Ordinal Order O6Gain2 O10Gain2 O13Gain2
open O12Gain2 (Fan View)
open O15Gain2 (U C wood bark query queryB seed mu nu inner)
open Gain2KPrimePath (KPRoot)
open Gain2KPrimeProduct (r)
open LogicUnity.CrossRepo.FiniteArityVeblen (Sec V sec_zero)
open LogicUnity.CrossRepo.RnSmallVeblenOrdinal (sec_normal sec_pos sec_fix_of_lt sec_le_of_le
  sec_diag_normal)
open LogicUnity.CrossRepo.Gain2VeblenCollapse
open LogicUnity.CrossRepo.Gain2SvoCollapse
open scoped Ordinal

/-! ### Section 1: Single-Cardinal `HullS`/`ReflectS` Cap Semantics (`AllS`, `runCapS`) -/

section CapSemanticsS

abbrev PaidS (p t : O) := HullS (p + 1) t
abbrev TestCapS (α : Type) := O → O → α → Prop

structure CapS (α : Type) where
  sees : View α
  same : ∀ x v, sees x v (fun _ => v)
  ok : TestCapS α
  up : ∀ {p q t v}, p ≤ q → ok p t v → ok q t v
  more : ∀ {p t w v}, t ≤ w → ok p t v → ok p w v
  join : ∀ {p t v}, (∀ x, ht x < Ω → ∃ w, sees x v w ∧ ∀ n, ok (max p (ht x)) t (w n)) → ok p t v

def SafeS : TestCapS F := fun p t g => ∀ ⦃a⦄, a < Ω → p < a → ReflectS a t →
  ∀ x, ht x < a → ht (g x) ≤ a

def floorCapS : CapS F where
  sees x g w := ht (g x) ≤ ⨆ n, ht (w n x)
  same _ _ := Ordinal.le_iSup _ 0
  ok := SafeS
  up l h := fun _ k j => h k (l.trans_lt j)
  more l h := fun _ k j b => h k j (b.down l)
  join := by
    intro p t g sub a k pa b x l
    obtain ⟨w, r, h⟩ := sub x (l.trans k)
    exact r.trans (Ordinal.iSup_le fun n => h n k (max_lt pa l) b x l)

def ApplyCapS (A : CapS α) (op : α → β → α) : TestCapS β := fun p t b =>
  ∀ ⦃q v g⦄, p ≤ q → PaidS q v → A.ok q v g → A.ok q (v + ω ^ t) (op g b)

def promoteCapS (A : CapS α) (op : α → β → α) (r : View β) (re : ∀ x v, r x v (fun _ => v))
    (mo : ∀ {x v w}, r x v w → ∀ g, A.sees x (op g v) (fun n => op g (w n))) : CapS β where
  sees := r
  same := re
  ok := ApplyCapS A op
  up := by intro p q t v pq d j u g l; exact d (pq.trans l)
  more := by
    intro p t w v l d q u g pq f h
    exact A.more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone l)) (d pq f h)
  join := by
    intro p t v sub q u g pq f h
    apply A.join; intro x l
    obtain ⟨w, rw, d⟩ := sub x l
    exact ⟨_, mo rw g, fun n => d n (max_le_max pq le_rfl)
      (f.up (add_le_add (le_max_left ..) le_rfl)) (A.up (le_max_left ..) h)⟩

def stemsS : CapS B := promoteCapS floorCapS (fun g b => b g)
  (fun x b w => ∀ g, floorCapS.sees x (b g) (fun n => w n g))
  (fun x b g => floorCapS.same x (b g)) (fun h => h)

private theorem fanCopyS {x v w} (h : Fan x v w) (b : B) :
    stemsS.sees x (copy b v) (fun n => copy b (w n)) := by
  induction h with
  | same => exact stemsS.same x _
  | lim w => intro g; change ht _ ≤ ⨆ n, ht _; rw [copy.eq_3, ht]
  | ask _ ih => intro g; change ht _ ≤ ⨆ n, ht _; rw [copy.eq_4]; exact ih g

private theorem fanReqS {x v w} (h : Fan x v w) (u : D) :
    Fan x (request u v) (fun n => request u (w n)) := by
  induction h with
  | same => exact .same _
  | lim w => rw [request.eq_3]; exact .lim _
  | ask _ ih => rw [request.eq_4]; exact .ask ih

def levelsS : ℕ → {A : CapS D // A.sees = Fan}
  | 0 => ⟨promoteCapS stemsS copy Fan (fun _ => Fan.same) fanCopyS, rfl⟩
  | n + 1 => ⟨promoteCapS (levelsS n).1 request Fan (fun _ => Fan.same)
      (by rw [(levelsS n).2]; exact fanReqS), rfl⟩

abbrev dialogS (n : ℕ) := (levelsS n).1

theorem fanS (n : ℕ) : (dialogS n).sees = Fan := (levelsS n).2

private theorem repeatCapS (A : CapS α) (f : α → α) {p t w : O} {g} (c : PaidS p t) (d : A.ok p t g)
    (u : PaidS p w) (step : ∀ {v h}, PaidS p v → A.ok p v h → A.ok p (v + ω ^ w) (f h)) (n : ℕ) :
    A.ok p (t + ω ^ (w + 1)) (f^[n] g) := by
  have h : PaidS p (t + ω ^ w * (n : O)) ∧ A.ok p (t + ω ^ w * (n : O)) (f^[n] g) := by
    induction n with
    | zero => simpa using And.intro c d
    | succ n ih =>
      rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
      exact ⟨.add ih.1 (.exp u), step ih.1 ih.2⟩
  rw [opow_add_one]
  exact A.more (add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 n).le _)) h.2

private theorem riseCapS (A : CapS α) (op : α → β → α) {p t : O} {b c : β} (u : PaidS p t)
    (d : ApplyCapS A op p t b) (sel : ∀ x g, A.sees x (op g c) (dy (fun v => op v b) g)) :
    ApplyCapS A op p (t + 1) c := by
  intro q v g pq f h
  apply A.join; intro x _
  exact ⟨_, sel x g, fun n => A.up (le_max_left ..) (repeatCapS A _ f h
    (u.up (add_le_add pq le_rfl)) (fun j r => d pq j r) (2 ^ n))⟩

structure NodesCapS (A : CapS α) (op : α → S → α) : Prop where
  lim : ∀ x g v, A.sees x (op g (.lim v)) (fun n => op g (v n))
  suc : ∀ x g y, A.sees x (op g (.s y)) (dy (fun u => op u y) g)
  zero : ∀ {p t g}, PaidS p t → A.ok p t g → A.ok p (t + 1) (op g .z)

private theorem indexedCapS {A : CapS α} {op : α → S → α} (m : NodesCapS A op) {p t : O} {y : S}
    (l : ht y ≤ p) {g : α} (c : PaidS p t) (d : A.ok p t g) : A.ok p (t + ω ^ ht y) (op g y) := by
  induction y generalizing t g with
  | z => rw [ht, opow_zero]; exact m.zero c d
  | s y ih =>
    have j : ht y ≤ p := (lt_add_one _).le.trans l
    rw [ht]; apply A.join; intro x _
    exact ⟨_, m.suc x g y, fun n => A.up (le_max_left ..) (repeatCapS A _ c d
      (.old (j.trans_lt (lt_add_one _))) (fun f r => ih j f r) (2 ^ n))⟩
  | lim v ih =>
    apply A.join; intro x _
    refine ⟨_, m.lim x g v, fun n => A.up (le_max_left ..) ?_⟩
    have j : ht (v n) ≤ ht (.lim v) := Ordinal.le_iSup (fun i => ht (v i)) n
    exact A.more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone j)) (ih n (j.trans l) c d)

private theorem diagonalCapS {A : CapS α} {op : α → S → α} (m : NodesCapS A op) {p t : O} {g v : α}
    (c : PaidS p t) (d : A.ok p t g) (sel : ∀ x, A.sees x v (fun _ => op g x)) :
    A.ok p (t + ω ^ Ω) v := by
  apply A.join; intro x l
  exact ⟨_, sel x, fun _ => A.more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone l.le))
    (indexedCapS m (le_max_right ..) (c.up (add_le_add (le_max_left ..) le_rfl)) (A.up (le_max_left ..) d))⟩

private theorem forestsCapS : NodesCapS floorCapS forest := by
  constructor
  · intro x g v; change ht _ ≤ ⨆ n, ht _; rw [forest.eq_3, ht]
  · intro x g y; change ht _ ≤ ⨆ n, ht _; rw [forest.eq_2, ht]
  intro p t g c d a k pa r x xa
  have l (j : ℕ) : ht (g^[j] x) < a := by
    induction j with
    | zero => exact xa
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨b, h, ba, s⟩ := r.sub (lt_add_one _) (c.up (add_one_le_of_lt pa)) (max_lt pa ih)
      exact (d (ba.trans k) ((le_max_left ..).trans_lt h) s _ ((le_max_right ..).trans_lt h)).trans_lt ba
  rw [forest, ht]; exact Ordinal.iSup_le fun n => (l (2 ^ n)).le

private theorem bodiesCapS : NodesCapS stemsS body := by
  constructor
  · intro x b v g; change ht _ ≤ ⨆ n, ht _; rw [body.eq_3, ht]
  · intro x b y g; change ht _ ≤ ⨆ n, ht _; rw [body.eq_2, ht]
  intro p t b c d
  exact riseCapS floorCapS (fun g (b : B) => b g) c d (fun x g => by
    change ht _ ≤ ⨆ n, ht _; rw [body.eq_1, ht])

private theorem hangingCapS (k : ℕ) : NodesCapS (dialogS k) hang := by
  constructor
  · rw [fanS]; intro x u v; rw [hang.eq_3]; exact .lim _
  · rw [fanS]; intro x u y; rw [hang.eq_2]; exact .lim _
  intro p t u c d
  rw [hang]
  cases k with
  | zero => exact riseCapS stemsS copy c d (fun x b g => by
      change ht _ ≤ ⨆ n, ht _; rw [copy.eq_2, ht])
  | succ k => exact riseCapS (dialogS k) request c d (fun x v => by
      rw [fanS, request.eq_2]; exact .lim _)

theorem deltaCapS : stemsS.ok 0 Ω delta := by
  intro p v g _ t d; exact diagonalCapS forestsCapS t d (fun x => floorCapS.same x (forest g x))

theorem originCapS (k : ℕ) : (dialogS k).ok 0 Ω D.z := by
  cases k with
  | zero =>
    intro p t b _ c d
    apply diagonalCapS bodiesCapS c d
    intro x g; change ht _ ≤ ⨆ n, ht _; rw [copy]; exact Ordinal.le_iSup _ 0
  | succ k =>
    intro p t u _ c d
    apply diagonalCapS (hangingCapS k) c d
    intro x; rw [fanS, request]; exact .ask (.same _)

theorem kCapS : SafeS 0 kBill K := by
  have baseCap : SafeS 0 Ω base := by
    intro a _ _ r x l; rw [base, O12Gain2.nodeEq]; exact (plus r.e l (pow r.e l)).le
  have z : (dialogS 0).ok 0 (Ω + ω ^ Ω) (.ask (hang .z)) := by
    apply diagonalCapS (hangingCapS 0) .top (originCapS 0)
    intro x; rw [fanS]; exact .ask (.same _)
  have h := z (q := 0) le_rfl .top deltaCapS
  have r := h (q := 0) le_rfl .top baseCap
  intro a e pa b x l
  have j := r e pa b x l
  rw [copy.eq_4] at j; exact j

abbrev AllS (p t : O) (u : D) := ∀ k, (dialogS k).ok p t u

theorem allS_succ {p t : O} {v : D} (c : PaidS p t) (d : AllS p t v) : AllS p (t + 1) (.s v) := by
  intro k
  cases k with
  | zero =>
    exact riseCapS stemsS copy c (d 0) (fun x b g => by
      change ht _ ≤ ⨆ n, ht _; rw [copy.eq_2, ht])
  | succ k =>
    exact riseCapS (dialogS k) request c (d (k + 1)) (fun x u => by
      rw [fanS, request.eq_2]; exact .lim _)

theorem runCapS {p t : O} {u : D} (d : AllS p t u) :
    SafeS p (bill kBill (bill Ω t)) (O12Gain2.run u) := by
  have r : ApplyCapS stemsS copy p t u := d 0
  have h := r le_rfl .top (stemsS.up zero_le deltaCapS)
  exact h le_rfl (.add .top (.exp (.add .top (.exp (.add .top (.exp .top))))))
    (floorCapS.up zero_le kCapS)

end CapSemanticsS

/-! ### Section 2: Structural `BoundDS` Predicate and `BoundDS → AllS` -/

section BoundDSection

inductive BoundDS : O → O → D → Prop
  | z {p α : O} : Ω ≤ α → BoundDS p α .z
  | s {p α β : O} {v : D} : β < α → PaidS p β → BoundDS p β v → BoundDS p α (.s v)
  | lim {p α : O} {f : ℕ → D} : (∀ n, BoundDS p α (f n)) → BoundDS p α (.lim f)
  | ask {p α : O} {f : S → D} :
      (∀ x : S, ht x < Ω → BoundDS (max p (ht x)) α (f x)) → BoundDS p α (.ask f)
  | up {p q α : O} {v : D} : p ≤ q → BoundDS p α v → BoundDS q α v
  | more {p α β : O} {v : D} : α ≤ β → BoundDS p α v → BoundDS p β v

theorem boundDS_to_allS {p α : O} {d : D} (h : BoundDS p α d) : AllS p α d := by
  induction h with
  | z hα =>
    intro k
    exact (dialogS k).more hα ((dialogS k).up zero_le (originCapS k))
  | s hβα hp _ ih =>
    intro k
    exact (dialogS k).more (Order.add_one_le_of_lt hβα) (allS_succ hp ih k)
  | lim _ ih =>
    intro k
    apply (dialogS k).join; intro x _
    refine ⟨_, ?_, fun n => (dialogS k).up (le_max_left ..) (ih n k)⟩
    rw [fanS]; exact .lim _
  | @ask _ _ f _ ih =>
    intro k
    apply (dialogS k).join; intro x hx
    refine ⟨fun _ => f x, ?_, fun _ => ih x hx k⟩
    rw [fanS]; exact .ask (.same _)
  | up hpq _ ih =>
    intro k
    exact (dialogS k).up hpq (ih k)
  | more hαβ _ ih =>
    intro k
    exact (dialogS k).more hαβ (ih k)

private theorem paidS_add_opow_mul_nat {p α γ : O} (hα : PaidS p α) (hγ : PaidS p γ) (n : ℕ) :
    PaidS p (α + ω ^ γ * (n : O)) := by
  induction n with
  | zero => simpa using hα
  | succ n ih =>
    rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc]
    exact .add ih (.exp hγ)

theorem boundDS_hang {p α : O} {u : D} {y : S} (hα : PaidS p α) (hu : BoundDS p α u)
    (hy : ht y ≤ p) : BoundDS p (α + ω ^ ht y) (hang u y) := by
  induction y generalizing α u with
  | z =>
    rw [ht, opow_zero, hang]
    exact .s (lt_add_one α) hα hu
  | s y ih =>
    have hy' : ht y ≤ p := (lt_add_one _).le.trans hy
    rw [hang]
    apply BoundDS.lim; intro n
    have hiter : ∀ k : ℕ, BoundDS p (α + ω ^ ht y * (k : O)) ((fun w => hang w y)^[k] u) := by
      intro k
      induction k with
      | zero => simpa using hu
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact ih (paidS_add_opow_mul_nat hα (.old (hy'.trans_lt (lt_add_one _))) k) ihk hy'
    refine .more ?_ (hiter (2 ^ n))
    rw [ht, opow_add_one]
    exact add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _)
  | lim f ih =>
    rw [hang]
    apply BoundDS.lim; intro n
    have hn : ht (f n) ≤ ht (.lim f) := Ordinal.le_iSup (fun i => ht (f i)) n
    exact .more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hn))
      (ih n hα hu (hn.trans hy))

theorem boundDS_request {p q α β : O} {u d : D} (hpq : p ≤ q) (hα : PaidS q α) (hu : BoundDS q α u)
    (hd : BoundDS p β d) : BoundDS q (α + ω ^ β) (request u d) := by
  induction hd generalizing q α u with
  | z hβ =>
    rw [request]
    apply BoundDS.ask; intro x hx
    have h1 := boundDS_hang (hα.up (add_le_add (le_max_left q (ht x)) le_rfl))
      (.up (le_max_left q (ht x)) hu) (le_max_right q (ht x))
    exact .more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone (hx.le.trans hβ))) h1
  | @s p' β' γ v hγβ hγ0 hv ih =>
    rw [request]
    apply BoundDS.lim; intro n
    have hγq : PaidS q γ := hγ0.up (add_le_add hpq le_rfl)
    have hiter : ∀ k : ℕ, BoundDS q (α + ω ^ γ * (k : O)) ((fun a => request a v)^[k] u) := by
      intro k
      induction k with
      | zero => simpa using hu
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact ih hpq (paidS_add_opow_mul_nat hα hγq k) ihk
    refine .more ?_ (hiter (2 ^ n))
    have hle : ω ^ γ * (2 ^ n : ℕ) ≤ ω ^ β' :=
      (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _).trans
        ((opow_add_one ω γ).symm.trans_le
          ((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hγβ)))
    exact add_le_add le_rfl hle
  | lim _ ih =>
    rw [request]
    exact .lim fun n => ih n hpq hα hu
  | ask _ ih =>
    rw [request]
    apply BoundDS.ask; intro x hx
    exact ih x hx (max_le_max hpq le_rfl)
      (hα.up (add_le_add (le_max_left q (ht x)) le_rfl)) (.up (le_max_left q (ht x)) hu)
  | up hp _ ih =>
    exact ih (hp.trans hpq) hα hu
  | more hβ _ ih =>
    exact .more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hβ)) (ih hpq hα hu)

theorem boundDS_seed {p α : O} {v : D} (hα : PaidS p α) (hv : BoundDS p α v) :
    BoundDS p (α + ω ^ α) (seed v) := by
  unfold seed; rw [send]
  apply BoundDS.ask; intro x _
  exact .up (le_max_left p (ht x)) (boundDS_request le_rfl hα hv hv)

end BoundDSection

/-! ### Section 3: Higher-Order Bounds `BoundUS` and `BoundCS` on `FiniteArityVeblen.Sec` -/

section HigherOrderSvoBounds

private theorem sec_peel_E (m : ℕ) (l : List O) (α x : O) :
    E (Sec m (peel m band l) α x) := by
  rw [sec_peel_eq_V m bandNormal band_pos l α]
  exact V_band_E _ x

private theorem paidS_sec_peel {m : ℕ} {q : O} {l : List O} {α x : O}
    (hl : ∀ e ∈ l, PaidS q e) (hα : PaidS q α) (hx : PaidS q x) :
    PaidS q (Sec m (peel m band l) α x) := by
  rw [sec_peel_eq_V m bandNormal band_pos l α]
  refine HullS.veb (fun c hc => ?_) hx
  rcases List.mem_append.mp hc with hmem | hcons
  · exact hl c hmem
  · rcases List.mem_cons.mp hcons with rfl | hrep
    · exact hα
    · rw [List.eq_of_mem_replicate hrep]; exact .zero

private theorem succ_lt_sec_peel (m : ℕ) (l : List O) (α ξ : O) :
    ξ + 1 < Sec m (peel m band l) α (ξ + 1) := by
  have hgn := peel_normal m bandNormal band_pos l
  have hgp := peel_pos m bandNormal band_pos l
  have hle : ξ + 1 ≤ Sec m (peel m band l) α (ξ + 1) :=
    (sec_normal m hgn hgp α).strictMono.id_le (ξ + 1)
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hlim : IsSuccLimit (Sec m (peel m band l) α (ξ + 1)) :=
    isSuccLimit_of_E (sec_peel_E m l α (ξ + 1))
  rw [← heq] at hlim
  exact not_isSuccLimit_succ ξ (by rwa [Order.succ_eq_add_one])

/-- Uniform bound on `u : U = D → D` at arity `m`, prefix list `l`, and index `α`. -/
def BoundUS (m : ℕ) (p : O) (l : List O) (α : O) (u : U) : Prop :=
  ∀ ⦃q ξ : O⦄ ⦃v : D⦄,
    p ≤ q → PaidS q ξ → BoundDS q ξ v →
    BoundDS q (Sec m (peel m band l) α (ξ + 1)) (u v)

theorem BoundUS.up {m : ℕ} {p₁ p₂ : O} {l : List O} {α : O} {u : U}
    (hp : p₁ ≤ p₂) (hu : BoundUS m p₁ l α u) : BoundUS m p₂ l α u :=
  fun _ _ _ pq hξ hv => hu (hp.trans pq) hξ hv

theorem BoundUS.more {m : ℕ} {p : O} {l : List O} {α β : O} {u : U}
    (hαβ : α ≤ β) (hu : BoundUS m p l α u) : BoundUS m p l β u :=
  fun _ _ _ pq hξ hv =>
    .more (sec_le_of_le m (peel_normal m bandNormal band_pos l)
      (peel_pos m bandNormal band_pos l) hαβ _) (hu pq hξ hv)

/-- Exact definitional shift between arity `m + 1` at index `γ` and arity `m` with `γ`
pushed onto the prefix list at index `0`. -/
theorem boundUS_shift_iff (m : ℕ) (p : O) (l : List O) (γ : O) (u : U) :
    BoundUS (m + 1) p l γ u ↔ BoundUS m p (l ++ [γ]) 0 u := by
  have hfun : Sec m (peel m band (l ++ [γ])) 0 = Sec (m + 1) (peel (m + 1) band l) γ := by
    rw [sec_zero m (peel_normal m bandNormal band_pos (l ++ [γ]))
      (peel_pos m bandNormal band_pos (l ++ [γ])),
      peel_append_singleton m band l γ]
  constructor <;> intro h q ξ v pq hξ hv
  · rw [hfun]; exact h pq hξ hv
  · rw [← hfun]; exact h pq hξ hv

theorem boundUS_seed (m : ℕ) (l : List O) : BoundUS m 0 l 0 seed := by
  intro q ξ v _ hξ hv
  have hY : E (Sec m (peel m band l) 0 (ξ + 1)) := sec_peel_E m l 0 (ξ + 1)
  have hξY : ξ < Sec m (peel m band l) 0 (ξ + 1) :=
    (lt_add_one ξ).trans (succ_lt_sec_peel m l 0 ξ)
  exact .more (plus hY hξY (pow hY hξY)).le (boundDS_seed hξ hv)

theorem boundUS_wood {p : O} {l : List O} {α : O} {u : U} {y : S}
    (hl : ∀ e ∈ l, PaidS p e) (hα : PaidS p α) (hu : BoundUS 0 p l α u) (hy : ht y ≤ p) :
    BoundUS 0 p l (α + ω ^ ht y) (wood u y) := by
  induction y generalizing α u with
  | z =>
    rw [ht, opow_zero]
    intro q ξ v pq hξ hv
    rw [wood]
    apply BoundDS.lim; intro n
    let g := peel 0 band l
    have hgn := peel_normal 0 bandNormal band_pos l
    have hgp := peel_pos 0 bandNormal band_pos l
    let Y := Sec 0 g (α + 1) (ξ + 1)
    have hYE : E Y := sec_peel_E 0 l (α + 1) (ξ + 1)
    have hYlim : IsSuccLimit Y := isSuccLimit_of_E hYE
    have hYfix : Sec 0 g α Y = Y := sec_fix_of_lt 0 hgn hgp (lt_add_one α) (ξ + 1)
    have hlq : ∀ e ∈ l, PaidS q e := fun e he => (hl e he).up (add_le_add pq le_rfl)
    have hαq : PaidS q α := hα.up (add_le_add pq le_rfl)
    have hiter : ∀ k : ℕ, ∃ β < Y, PaidS q β ∧ BoundDS q β (u^[k] v) := by
      intro k
      induction k with
      | zero => exact ⟨ξ, (lt_add_one ξ).trans (succ_lt_sec_peel 0 l (α + 1) ξ), hξ, hv⟩
      | succ k ih =>
        obtain ⟨β, hβY, hβp, hβd⟩ := ih
        rw [Function.iterate_succ_apply']
        refine ⟨Sec 0 g α (β + 1), ?_, paidS_sec_peel hlq hαq (.add hβp HullS.one), hu pq hβp hβd⟩
        calc Sec 0 g α (β + 1)
            < Sec 0 g α Y := (sec_normal 0 hgn hgp α).strictMono (hYlim.add_one_lt hβY)
          _ = Y := hYfix
    obtain ⟨β, hβY, _, hβd⟩ := hiter (2 ^ n)
    exact .more hβY.le hβd
  | s y ih =>
    have hy' : ht y ≤ p := (lt_add_one _).le.trans hy
    have hiter : ∀ k : ℕ, BoundUS 0 p l (α + ω ^ ht y * (k : O)) ((fun a => wood a y)^[k] u) := by
      intro k
      induction k with
      | zero => simpa using hu
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact ih (paidS_add_opow_mul_nat hα (.old (hy'.trans_lt (lt_add_one _))) k) ihk hy'
    intro q ξ v pq hξ hv
    rw [wood]
    apply BoundDS.lim; intro n
    have hle : α + ω ^ ht y * ((2 ^ n : ℕ) : O) ≤ α + ω ^ ht (.s y) := by
      rw [ht, opow_add_one]
      exact add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _)
    exact (hiter (2 ^ n)).more hle pq hξ hv
  | lim f ih =>
    intro q ξ v pq hξ hv
    rw [wood]
    apply BoundDS.lim; intro n
    have hn : ht (f n) ≤ ht (.lim f) := Ordinal.le_iSup (fun i => ht (f i)) n
    exact (ih n hα hu (hn.trans hy)).more
      (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hn)) pq hξ hv

theorem boundUS_query {p' p : O} {l : List O} {α β : O} {u : U} {d : D}
    (hp : p' ≤ p) (hl : ∀ e ∈ l, PaidS p e) (hα : PaidS p α) (hu : BoundUS 0 p l α u)
    (hd : BoundDS p' β d) : BoundUS 0 p l (α + ω ^ β) (query u d) := by
  induction hd generalizing p α u with
  | z hβ =>
    intro q ξ v pq hξ hv
    rw [query]
    apply BoundDS.ask; intro x hx
    let q' := max q (ht x)
    have hle_q : q ≤ q' := le_max_left q (ht x)
    have hpq' : p ≤ q' := pq.trans hle_q
    have hw := boundUS_wood (p := q') (l := l) (α := α) (u := u) (y := x)
      (fun e he => (hl e he).up (add_le_add hpq' le_rfl))
      (hα.up (add_le_add hpq' le_rfl))
      (hu.up hpq')
      (le_max_right q (ht x))
    exact hw.more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone (hx.le.trans hβ)))
      le_rfl (hξ.up (add_le_add hle_q le_rfl)) (.up hle_q hv)
  | @s p0 β' γ d' hγβ hγ0 _ ih =>
    have hγp : PaidS p γ := hγ0.up (add_le_add hp le_rfl)
    have hiter : ∀ k : ℕ, BoundUS 0 p l (α + ω ^ γ * (k : O)) ((fun a => query a d')^[k] u) := by
      intro k
      induction k with
      | zero => simpa using hu
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact ih hp hl (paidS_add_opow_mul_nat hα hγp k) ihk
    intro q ξ v pq hξ hv
    rw [query]
    apply BoundDS.lim; intro n
    have hle : α + ω ^ γ * ((2 ^ n : ℕ) : O) ≤ α + ω ^ β' :=
      add_le_add le_rfl ((mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _).trans
        ((opow_add_one ω γ).symm.trans_le
          ((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hγβ))))
    exact (hiter (2 ^ n)).more hle pq hξ hv
  | lim _ ih =>
    intro q ξ v pq hξ hv
    rw [query]
    exact .lim fun n => ih n hp hl hα hu pq hξ hv
  | ask _ ih =>
    intro q ξ v pq hξ hv
    rw [query]
    apply BoundDS.ask; intro x hx
    have hle_p : p ≤ max p (ht x) := le_max_left p (ht x)
    have hle_q : q ≤ max q (ht x) := le_max_left q (ht x)
    exact ih x hx (max_le_max hp le_rfl)
      (fun e he => (hl e he).up (add_le_add hle_p le_rfl))
      (hα.up (add_le_add hle_p le_rfl))
      (hu.up hle_p)
      (max_le_max pq le_rfl)
      (hξ.up (add_le_add hle_q le_rfl))
      (.up hle_q hv)
  | up hp' _ ih =>
    exact ih (hp'.trans hp) hl hα hu
  | more hβ _ ih =>
    exact (ih hp hl hα hu).more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hβ))

/-- Core inequality used by both `boundCS_mu` (`m = 0`) and `boundCS_nu` (`m → m + 1`):
if `β < Sec (m + 1) (peel (m + 1) band l) (α + 1) (ξ + 1)`, then
`Sec m (peel m band (l ++ [α])) β (ξ + 1) < Sec (m + 1) (peel (m + 1) band l) (α + 1) (ξ + 1)`. -/
private theorem sec_peel_step_lt (m : ℕ) (l : List O) (α β ξ : O)
    (hβ : β < Sec (m + 1) (peel (m + 1) band l) (α + 1) (ξ + 1)) :
    Sec m (peel m band (l ++ [α])) β (ξ + 1) <
      Sec (m + 1) (peel (m + 1) band l) (α + 1) (ξ + 1) := by
  let g := peel (m + 1) band l
  have hgn := peel_normal (m + 1) bandNormal band_pos l
  have hgp := peel_pos (m + 1) bandNormal band_pos l
  let h := Sec (m + 1) g α
  have hhn := sec_normal (m + 1) hgn hgp α
  have hhp := sec_pos (m + 1) hgn hgp α
  let Y := Sec (m + 1) g (α + 1) (ξ + 1)
  have hYfix0 : Sec m h Y 0 = Y :=
    stepFn_fix_of_lt (m + 1) hgn hgp (lt_add_one α) (ξ + 1)
  have hYfix : Sec m h β Y = Y := by
    conv_lhs => rw [← hYfix0]
    rw [sec_fix_of_lt m hhn hhp hβ 0, hYfix0]
  rw [peel_append_singleton m band l α]
  calc Sec m h β (ξ + 1)
      < Sec m h β Y := (sec_normal m hhn hhp β).strictMono (succ_lt_sec_peel (m + 1) l (α + 1) ξ)
    _ = Y := hYfix

/-- Uniform bound on `c : C = U → U` at arity `m` and exponent `t`. -/
def BoundCS (m : ℕ) (p t : O) (c : C) : Prop :=
  ∀ ⦃q : O⦄ ⦃l : List O⦄ ⦃α : O⦄ ⦃u : U⦄,
    p ≤ q → (∀ e ∈ l, PaidS q e) → PaidS q α →
    BoundUS m q l α u →
    BoundUS m q l (α + ω ^ t) (c u)

theorem BoundCS.up {m : ℕ} {p₁ p₂ t : O} {c : C}
    (hp : p₁ ≤ p₂) (hc : BoundCS m p₁ t c) : BoundCS m p₂ t c :=
  fun _ _ _ _ pq hl hα hu => hc (hp.trans pq) hl hα hu

theorem BoundCS.more {m : ℕ} {p t₁ t₂ : O} {c : C}
    (ht : t₁ ≤ t₂) (hc : BoundCS m p t₁ c) : BoundCS m p t₂ c :=
  fun _ _ _ _ pq hl hα hu =>
    (hc pq hl hα hu).more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone ht))

theorem boundCS_mu : BoundCS 1 0 0 mu := by
  intro q l α u _ hl hα hu
  rw [opow_zero]
  intro q' ξ v qq' hξ hv
  have hl' : ∀ e ∈ l ++ [α], PaidS q' e := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact (hl e h1).up (add_le_add qq' le_rfl)
    · rw [List.mem_singleton.mp h2]; exact hα.up (add_le_add qq' le_rfl)
  have hu0 : BoundUS 0 q' (l ++ [α]) 0 u := (boundUS_shift_iff 0 q' l α u).mp (hu.up qq')
  have hq : BoundUS 0 q' (l ++ [α]) (0 + ω ^ ξ) (query u v) :=
    boundUS_query le_rfl hl' .zero hu0 hv
  have hres := hq le_rfl hξ hv
  rw [zero_add] at hres
  have hYE : E (Sec 1 (peel 1 band l) (α + 1) (ξ + 1)) := sec_peel_E 1 l (α + 1) (ξ + 1)
  have hξY : ξ < Sec 1 (peel 1 band l) (α + 1) (ξ + 1) :=
    (lt_add_one ξ).trans (succ_lt_sec_peel 1 l (α + 1) ξ)
  exact .more (sec_peel_step_lt 0 l α (ω ^ ξ) ξ (pow hYE hξY)).le hres

theorem boundCS_bark {m : ℕ} {p t : O} {c : C} {y : S}
    (htp : PaidS p t) (hc : BoundCS m p t c) (hy : ht y ≤ p) :
    BoundCS m p (t + ω ^ ht y) (bark c y) := by
  induction y generalizing t c with
  | z =>
    rw [ht, opow_zero]
    intro q l α u pq hl hα hu
    have htq : PaidS q t := htp.up (add_le_add pq le_rfl)
    have hiter : ∀ k : ℕ, BoundUS m q l (α + ω ^ t * (k : O)) (c^[k] u) := by
      intro k
      induction k with
      | zero => simpa using hu
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact hc pq hl (paidS_add_opow_mul_nat hα htq k) ihk
    intro q' ξ v qq' hξ hv
    rw [bark]
    apply BoundDS.lim; intro n
    have hle : α + ω ^ t * ((2 ^ n : ℕ) : O) ≤ α + ω ^ (t + 1) := by
      rw [opow_add_one]
      exact add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _)
    exact (hiter (2 ^ n)).more hle qq' hξ hv
  | s y ih =>
    have hy' : ht y ≤ p := (lt_add_one _).le.trans hy
    have hiter : ∀ k : ℕ, BoundCS m p (t + ω ^ ht y * (k : O)) ((fun a => bark a y)^[k] c) := by
      intro k
      induction k with
      | zero => simpa using hc
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact ih (paidS_add_opow_mul_nat htp (.old (hy'.trans_lt (lt_add_one _))) k) ihk hy'
    intro q l α u pq hl hα hu q' ξ v qq' hξ hv
    rw [bark]
    apply BoundDS.lim; intro n
    have hle : t + ω ^ ht y * ((2 ^ n : ℕ) : O) ≤ t + ω ^ ht (.s y) := by
      rw [ht, opow_add_one]
      exact add_le_add le_rfl (mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _)
    exact ((hiter (2 ^ n)).more hle pq hl hα hu) qq' hξ hv
  | lim f ih =>
    intro q l α u pq hl hα hu q' ξ v qq' hξ hv
    rw [bark]
    apply BoundDS.lim; intro n
    have hn : ht (f n) ≤ ht (.lim f) := Ordinal.le_iSup (fun i => ht (f i)) n
    exact ((ih n htp hc (hn.trans hy)).more
      (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hn)) pq hl hα hu) qq' hξ hv

theorem boundCS_queryB {m : ℕ} {p' p t β : O} {c : C} {d : D}
    (hp : p' ≤ p) (htp : PaidS p t) (hc : BoundCS m p t c) (hd : BoundDS p' β d) :
    BoundCS m p (t + ω ^ β) (queryB c d) := by
  induction hd generalizing p t c with
  | z hβ =>
    intro q l α u pq hl hα hu q' ξ v qq' hξ hv
    rw [queryB]
    apply BoundDS.ask; intro x hx
    let q'' := max q' (ht x)
    have hle_q' : q' ≤ q'' := le_max_left q' (ht x)
    have hqq'' : q ≤ q'' := qq'.trans hle_q'
    have hpq'' : p ≤ q'' := pq.trans hqq''
    have hb := boundCS_bark (m := m) (p := q'') (t := t) (c := c) (y := x)
      (htp.up (add_le_add hpq'' le_rfl))
      (hc.up hpq'')
      (le_max_right q' (ht x))
    exact (hb.more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone (hx.le.trans hβ)))
      le_rfl (fun e he => (hl e he).up (add_le_add hqq'' le_rfl))
      (hα.up (add_le_add hqq'' le_rfl))
      (hu.up hqq''))
      le_rfl (hξ.up (add_le_add hle_q' le_rfl)) (.up hle_q' hv)
  | @s p0 β' γ d' hγβ hγ0 _ ih =>
    have hγp : PaidS p γ := hγ0.up (add_le_add hp le_rfl)
    have hiter : ∀ k : ℕ, BoundCS m p (t + ω ^ γ * (k : O)) ((fun a => queryB a d')^[k] c) := by
      intro k
      induction k with
      | zero => simpa using hc
      | succ k ihk =>
        rw [Nat.cast_succ, mul_add, mul_one, ← add_assoc, Function.iterate_succ_apply']
        exact ih hp (paidS_add_opow_mul_nat htp hγp k) ihk
    intro q l α u pq hl hα hu q' ξ v qq' hξ hv
    rw [queryB]
    apply BoundDS.lim; intro n
    have hle : t + ω ^ γ * ((2 ^ n : ℕ) : O) ≤ t + ω ^ β' :=
      add_le_add le_rfl ((mul_le_mul_right (natCast_lt_omega0 (2 ^ n)).le _).trans
        ((opow_add_one ω γ).symm.trans_le
          ((isNormal_opow one_lt_omega0).monotone (Order.add_one_le_of_lt hγβ))))
    exact ((hiter (2 ^ n)).more hle pq hl hα hu) qq' hξ hv
  | lim _ ih =>
    intro q l α u pq hl hα hu q' ξ v qq' hξ hv
    rw [queryB]
    exact .lim fun n => ih n hp htp hc pq hl hα hu qq' hξ hv
  | ask _ ih =>
    intro q l α u pq hl hα hu q' ξ v qq' hξ hv
    rw [queryB]
    apply BoundDS.ask; intro x hx
    have hle_p : p ≤ max p (ht x) := le_max_left p (ht x)
    have hle_q : q ≤ max q (ht x) := le_max_left q (ht x)
    have hle_q' : q' ≤ max q' (ht x) := le_max_left q' (ht x)
    exact (ih x hx (max_le_max hp le_rfl) (htp.up (add_le_add hle_p le_rfl)) (hc.up hle_p)
      (max_le_max pq le_rfl)
      (fun e he => (hl e he).up (add_le_add hle_q le_rfl))
      (hα.up (add_le_add hle_q le_rfl))
      (hu.up hle_q))
      (max_le_max qq' le_rfl)
      (hξ.up (add_le_add hle_q' le_rfl))
      (.up hle_q' hv)
  | up hp' _ ih =>
    exact ih (hp'.trans hp) htp hc
  | more hβ _ ih =>
    exact (ih hp htp hc).more (add_le_add le_rfl ((isNormal_opow one_lt_omega0).monotone hβ))

theorem boundCS_nu {m : ℕ} {c : C} (hc : BoundCS m 0 0 c) : BoundCS (m + 1) 0 0 (nu c) := by
  intro q l α u _ hl hα hu
  rw [opow_zero]
  intro q' ξ v qq' hξ hv
  have hl' : ∀ e ∈ l ++ [α], PaidS q' e := by
    intro e he
    rcases List.mem_append.mp he with h1 | h2
    · exact (hl e h1).up (add_le_add qq' le_rfl)
    · rw [List.mem_singleton.mp h2]; exact hα.up (add_le_add qq' le_rfl)
  have hu_m : BoundUS m q' (l ++ [α]) 0 u := (boundUS_shift_iff m q' l α u).mp (hu.up qq')
  have hqb : BoundCS m q' (0 + ω ^ ξ) (queryB c v) :=
    boundCS_queryB le_rfl .zero (hc.up zero_le) hv
  have hu_res : BoundUS m q' (l ++ [α]) (0 + ω ^ (0 + ω ^ ξ)) (queryB c v u) :=
    hqb le_rfl hl' .zero hu_m
  have hres := hu_res le_rfl hξ hv
  rw [zero_add, zero_add] at hres
  have hYE : E (Sec (m + 1) (peel (m + 1) band l) (α + 1) (ξ + 1)) :=
    sec_peel_E (m + 1) l (α + 1) (ξ + 1)
  have hξY : ξ < Sec (m + 1) (peel (m + 1) band l) (α + 1) (ξ + 1) :=
    (lt_add_one ξ).trans (succ_lt_sec_peel (m + 1) l (α + 1) ξ)
  exact .more (sec_peel_step_lt m l α (ω ^ (ω ^ ξ)) ξ (pow hYE (pow hYE hξY))).le hres

theorem boundCS_nu_iter (k : ℕ) : BoundCS (k + 1) 0 0 (nu^[k] mu) := by
  induction k with
  | zero => exact boundCS_mu
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact boundCS_nu ih

end HigherOrderSvoBounds

/-! ### Section 4: Exact Value `BOCutSeries.gain 2 = psiS svoOmega 0` -/

section ExactValue

theorem sec_one_omega_succ_lt_next (m : ℕ) :
    Sec m band 1 (Ω + 1) < Sec (m + 1) band 1 0 := by
  let Y := Sec (m + 1) band 1 0
  have hYE : E Y := by
    have h := sec_peel_E (m + 1) [] 1 0
    simpa only [peel] using h
  have hYlim : IsSuccLimit Y := isSuccLimit_of_E hYE
  have hΩ_lt_Y : Ω < Y := by
    calc Ω = band 0 := band_zero_eq_Omega.symm
      _ = Sec 0 band 0 0 := (congrFun (sec_zero 0 bandNormal band_pos) 0).symm
      _ ≤ Sec 0 band 1 0 := sec_le_of_le 0 bandNormal band_pos (zero_le (a := 1)) 0
      _ < Sec (m + 1) band 1 0 := sec_one_zero_strictMono (Nat.succ_pos m)
  have h1_lt_Y : (1 : O) < Y := (one_lt_omega0.trans omega0_lt_omega_one).trans hΩ_lt_Y
  have hYfix0 : Sec m band Y 0 = Y := by
    have h := stepFn_fix_of_lt (m + 1) bandNormal band_pos zero_lt_one 0
    change Sec m (Sec (m + 1) band 0) Y 0 = Y at h
    rwa [sec_zero (m + 1) bandNormal band_pos] at h
  have hYfix : Sec m band 1 Y = Y := by
    conv_lhs => rw [← hYfix0]
    rw [sec_fix_of_lt m bandNormal band_pos h1_lt_Y 0, hYfix0]
  calc Sec m band 1 (Ω + 1)
      < Sec m band 1 Y := (sec_normal m bandNormal band_pos 1).strictMono (hYlim.add_one_lt hΩ_lt_Y)
    _ = Y := hYfix

theorem boundDS_dy_nu_mu (n : ℕ) : BoundDS 0 svoOmega (dy nu mu n seed .z) := by
  let k := 2 ^ n
  have hc : BoundCS (k + 1) 0 0 (nu^[k] mu) := boundCS_nu_iter k
  have hu : BoundUS (k + 1) 0 [] (0 + ω ^ (0 : O)) (nu^[k] mu seed) :=
    hc le_rfl (fun _ h => False.elim (List.not_mem_nil h)) .zero (boundUS_seed (k + 1) [])
  rw [opow_zero, zero_add] at hu
  have hd : BoundDS 0 (Sec (k + 1) band 1 (Ω + 1)) (nu^[k] mu seed .z) := by
    simpa only [peel] using hu le_rfl .top (.z le_rfl)
  have hlt : Sec (k + 1) band 1 (Ω + 1) < svoOmega :=
    (sec_one_omega_succ_lt_next (k + 1)).trans (sec_one_zero_lt_svoOmega (k + 2))
  exact .more hlt.le hd

theorem boundDS_inner : BoundDS 0 svoOmega inner :=
  BoundDS.lim boundDS_dy_nu_mu

theorem svoOmega_E : E svoOmega := by
  refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
  rw [svoOmega, Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
  apply Ordinal.iSup_le; intro m
  have hE : E (Sec m band 1 0) := by
    have h := sec_peel_E m [] 1 0
    simpa only [peel] using h
  rw [hE]
  exact Ordinal.le_iSup (fun n : ℕ => Sec n band 1 0) m

theorem omega_lt_svoOmega : Ω < svoOmega := by
  calc Ω = band 0 := band_zero_eq_Omega.symm
    _ = Sec 0 band 0 0 := (congrFun (sec_zero 0 bandNormal band_pos) 0).symm
    _ ≤ Sec 0 band 1 0 := sec_le_of_le 0 bandNormal band_pos (zero_le (a := 1)) 0
    _ < svoOmega := sec_one_zero_lt_svoOmega 0

theorem bill_kBill_svoOmega : bill kBill (bill Ω svoOmega) = svoOmega := by
  have hE : E svoOmega := svoOmega_E
  have hΩ : Ω < svoOmega := omega_lt_svoOmega
  have hk_lt : kBill < svoOmega := by
    have h1 : Ω + ω ^ Ω < svoOmega := plus hE hΩ (pow hE hΩ)
    have h2 : Ω + ω ^ (Ω + ω ^ Ω) < svoOmega := plus hE hΩ (pow hE h1)
    exact plus hE hΩ (pow hE h2)
  have hbillΩ : bill Ω svoOmega = svoOmega := by
    rw [O13Gain2.bill, hE]
    have hlt : Ω < ω ^ svoOmega := by rwa [hE]
    simpa only [hE] using add_omega0_opow hlt
  rw [hbillΩ, O13Gain2.bill, hE]
  have hlt : kBill < ω ^ svoOmega := by rwa [hE]
  simpa only [hE] using add_omega0_opow hlt

theorem ht_run_inner_le_psiS_svoOmega :
    ht (O12Gain2.run inner .z) ≤ psiS svoOmega 0 := by
  have hsafe : SafeS 0 (bill kBill (bill Ω svoOmega)) (O12Gain2.run inner) :=
    runCapS (boundDS_to_allS boundDS_inner)
  rw [bill_kBill_svoOmega] at hsafe
  have hspec := psiSSpec svoOmega (omega_pos 1)
  exact hsafe hspec.2.1 hspec.1 hspec.2.2 .z (by rw [ht]; exact hspec.1)

/-- **Matching Upper Bound**: unconditionally in ZFC, `BOCutSeries.gain 2 ≤ psiS svoOmega 0`. -/
theorem gain2_le_psiS_svoOmega : BOCutSeries.gain 2 ≤ psiS svoOmega 0 := by
  rw [O15Gain2.blockExact]
  have hE : E (psiS svoOmega 0) := (psiSSpec svoOmega (omega_pos 1)).2.2.e
  change ω ^ (ω ^ ht (O12Gain2.run inner .z)) ≤ psiS svoOmega 0
  calc ω ^ (ω ^ ht (O12Gain2.run inner .z))
      ≤ ω ^ (ω ^ psiS svoOmega 0) :=
        (isNormal_opow one_lt_omega0).monotone
          ((isNormal_opow one_lt_omega0).monotone ht_run_inner_le_psiS_svoOmega)
    _ = psiS svoOmega 0 := by rw [hE, hE]

/-- **Exact Calibration of `BOCutSeries.gain 2`**: unconditionally in ZFC,
`BOCutSeries.gain 2` is identically equal to the Small Veblen Ordinal collapse
`psiS svoOmega 0` above `Ω = ω₁`. -/
theorem gain2_eq_psiS_svoOmega : BOCutSeries.gain 2 = psiS svoOmega 0 :=
  le_antisymm gain2_le_psiS_svoOmega psiS_svoOmega_le_gain2

/-- **Complete Unconditional Exact Landmark Chain**: combines A-R1178's strict lower chain
with the exact identification `BOCutSeries.gain 2 = psiS svoOmega 0 < ω₁`. -/
theorem gain2_svo_exact_chain :
    howardThreshold < r KPRoot ∧
    r KPRoot ≤ psiV (deriv gammaΩ 0) 0 ∧
    psiV (deriv gammaΩ 0) 0 < psiS (Sec 2 band 1 0) 0 ∧
    (∀ m : ℕ, psiS (Sec m band 1 0) 0 < psiS (Sec (m + 1) band 1 0) 0) ∧
    (∀ m : ℕ, psiS (Sec m band 1 0) 0 < BOCutSeries.gain 2) ∧
    BOCutSeries.gain 2 = psiS svoOmega 0 ∧
    BOCutSeries.gain 2 < Ω := by
  have h := gain2_svo_landmark_chain
  have heq := gain2_eq_psiS_svoOmega
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
    fun m => heq ▸ h.2.2.2.2.1 m,
    heq,
    heq ▸ (psiSSpec svoOmega (omega_pos 1)).2.1⟩

end ExactValue

end LogicUnity.CrossRepo.Gain2SvoExact

#print axioms LogicUnity.CrossRepo.Gain2SvoExact.boundDS_inner
#print axioms LogicUnity.CrossRepo.Gain2SvoExact.gain2_le_psiS_svoOmega
#print axioms LogicUnity.CrossRepo.Gain2SvoExact.gain2_eq_psiS_svoOmega
#print axioms LogicUnity.CrossRepo.Gain2SvoExact.gain2_svo_exact_chain
