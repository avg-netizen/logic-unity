import LogicUnity.CrossRepo.AppDyadicOutputBound
import LogicUnity.CrossRepo.QiEvaluatorPrefixControl
import Mathlib.Computability.Ackermann

/-! # The converse direction: from Qi's numeric f back to Laver's F

`AppDyadicCritical.total_of_F` and `AppDyadicOutputBound.pow_output_le_F`
give the forward bridge `2^f(P,m) ≤ F(m+|P|)`. This file studies the
converse target

    F(r) < g(f(P_r, r+c+1))      (explicit valid tapes P_r, constant c, explicit g)

which would give "Qi f total ⇒ Laver F total".

1. `Supplier`: the converse target, stated so that it does not presuppose
   F total. `ftotal_of_supplier`: a supplier together with Qi totality gives
   F total; `supplier_iff_lt`: under total F the supplier is *exactly* the
   pointwise inequality, with no slack. `ftotal_of_ranked_supplier`: a supplier
   on a family with raw ranks gives F total outright.
2. Every valid tape has a valid successor extension (`succExt`), whose
   numeric function iterates the old one `2^x` times.
3. Obstruction (`ack_lt_F_eventually`, `no_constant_supplier`): under total F,
   for every valid stable tape Q, every shift c and every `M`,
   `ack M (f(Q, r+c+1)) < F(r)` for all large r. Hence no constant family
   (and no family numerically dominated by one stable tape) realizes the
   converse with a primitive recursive g; for a stable tape with total f
   this is refuted outright, with no F hypothesis.
-/
namespace LogicUnity.CrossRepo.AppReverseF

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LaverFBridge AppDyadicCritical RawBLPWellFormed QiEvaluator RawOrderedCopy

/-! ## 1. The converse target -/

/-- Laver F total, in the repository's form. -/
def FTotal : Prop := ∀ k, ∃ n, evalL n (uL k) ≠ 2^n

/-- Qi's numeric f total on valid tapes. -/
def QiTotal : Prop := ∀ P : Pat, Valid P → ∀ m, 0 < m → ∃ v, Computes P m v

/-- The shifted converse: every numeric value of the tape `P r` at input
`r+c+1` bounds, via `g`, a table level at which `u_r` is not the identity.
This is "F(r) < g(f(P r, r+c+1))" without presupposing that F(r) exists. -/
structure Supplier (P : ℕ → Pat) (c : ℕ) (g : ℕ → ℕ) : Prop where
  valid : ∀ r, Valid (P r)
  supplies : ∀ r v, Computes (P r) (r+c+1) v → ∃ n ≤ g v, evalL n (uL r) ≠ 2^n

theorem leveled_iff_ftotal : Leveled ↔ FTotal :=
  ⟨fun H k => ⟨Nat.find (H (uL k)), laver_val_ne_zero.mp (Nat.find_spec (H (uL k)))⟩,
    leveled_of_F⟩

/-- A supplier plus totality of f on its own tapes gives Laver F total. -/
theorem ftotal_of_supplier {P : ℕ → Pat} {c : ℕ} {g : ℕ → ℕ} (S : Supplier P c g)
    (tot : ∀ r, ∃ v, Computes (P r) (r+c+1) v) : FTotal := by
  intro r
  obtain ⟨v,hv⟩ := tot r
  obtain ⟨n,_,hn⟩ := S.supplies r v hv
  exact ⟨n,hn⟩

/-- **Converse from Qi totality, given the supplier.** -/
theorem ftotal_of_qiTotal {P : ℕ → Pat} {c : ℕ} {g : ℕ → ℕ} (S : Supplier P c g)
    (Q : QiTotal) : FTotal :=
  ftotal_of_supplier S (fun r => Q (P r) (S.valid r) (r+c+1) (Nat.succ_pos _))

/-- A supplier on tapes that already have raw ranks proves F total outright,
with no totality hypothesis at all. -/
theorem ftotal_of_ranked_supplier {P : ℕ → Pat} {c : ℕ} {g : ℕ → ℕ} (S : Supplier P c g)
    (rank : ∀ r, ∃ a, HasRankRaw (P r) a) : FTotal :=
  ftotal_of_supplier S (fun r => by
    obtain ⟨a,h⟩ := rank r
    exact computes_of_rank h (r+c+1) (Nat.succ_pos _))

/-- The supplier gives the numerical converse `F(r) < g(f(P r, r+c+1))`. -/
theorem F_lt_of_supplier (H : Leveled) {P : ℕ → Pat} {c : ℕ} {g : ℕ → ℕ}
    (S : Supplier P c g) {r v : ℕ} (run : Computes (P r) (r+c+1) v) :
    sig H (uL r) < g v := by
  obtain ⟨n,le,ne⟩ := S.supplies r v run
  have : ¬ n ≤ sig H (uL r) := fun h => ne ((sig_zero H _ n).mpr h)
  omega

/-- Under total F the supplier is exactly the pointwise inequality. -/
theorem supplier_iff_lt (H : Leveled) {P : ℕ → Pat} {c : ℕ} {g : ℕ → ℕ}
    (valid : ∀ r, Valid (P r)) :
    Supplier P c g ↔ ∀ r v, Computes (P r) (r+c+1) v → sig H (uL r) < g v := by
  constructor
  · exact fun S r v run => F_lt_of_supplier H S run
  · intro h
    refine ⟨valid,fun r v run => ⟨sig H (uL r)+1,h r v run,fun e => ?_⟩⟩
    have := (sig_zero H (uL r) _).mp e
    omega

/-! ## 2. Iteration and the successor tower (pure arithmetic) -/

/-- `it f k x = f^[k] x`. -/
def it (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | k+1, x => f (it f k x)

theorem it_add (f : ℕ → ℕ) (a b x : ℕ) : it f (a+b) x = it f a (it f b x) := by
  induction a with
  | zero => simp [it]
  | succ a ih => rw [show a+1+b = (a+b)+1 by omega, it, ih, it]

theorem it_mono {f : ℕ → ℕ} (mon : Monotone f) (k : ℕ) : Monotone (it f k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih => exact fun _ _ h => mon (ih h)

theorem it_ge {f : ℕ → ℕ} (exp : ∀ x, x < f x) (k x : ℕ) : x + k ≤ it f k x := by
  induction k with
  | zero => simp [it]
  | succ k ih => have := exp (it f k x); simp only [it]; omega

theorem it_count_mono {f : ℕ → ℕ} (exp : ∀ x, x < f x) (x : ℕ) {a b : ℕ} (h : a ≤ b) :
    it f a x ≤ it f b x := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_comm, it_add]
  exact (it_ge exp d _).trans' (by omega)

/-- The successor tower: level `k+1` iterates level `k` exactly `2^x` times. -/
def tower (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => f
  | k+1 => fun x => it (tower f k) (2^x) x

structure Good (f : ℕ → ℕ) : Prop where
  mono : Monotone f
  exp : ∀ x, x < f x

theorem tower_good {f : ℕ → ℕ} (G : Good f) : ∀ k, Good (tower f k)
  | 0 => G
  | k+1 => by
    have T := tower_good G k
    refine ⟨fun x y h => ?_, fun x => ?_⟩
    · change it (tower f k) (2^x) x ≤ it (tower f k) (2^y) y
      exact (it_mono T.mono _ h).trans
        (it_count_mono T.exp y (Nat.pow_le_pow_right (by decide) h))
    · change x < it (tower f k) (2^x) x
      have := it_ge T.exp (2^x) x
      have := Nat.two_pow_pos x
      omega

theorem tower_step_le {f : ℕ → ℕ} (G : Good f) (k x : ℕ) :
    tower f k x ≤ tower f (k+1) x := by
  change tower f k x ≤ it (tower f k) (2^x) x
  exact it_count_mono (tower_good G k).exp x (Nat.one_le_two_pow) |>.trans' (le_of_eq rfl)

theorem base_le_tower {f : ℕ → ℕ} (G : Good f) : ∀ k x, f x ≤ tower f k x
  | 0, _ => le_rfl
  | k+1, x => (base_le_tower G k x).trans (tower_step_le G k x)

/-- Ackermann at level `m` sits strictly below tower level `m`, input shifted by one. -/
theorem ack_lt_tower {f : ℕ → ℕ} (G : Good f) : ∀ m y, ack m y < tower f m (y+1)
  | 0, y => by rw [ack_zero]; exact G.exp (y+1)
  | m+1, 0 => by
    have T := tower_good G m
    rw [ack_succ_zero]
    calc ack m 1 < tower f m 2 := ack_lt_tower G m 1
      _ ≤ tower f m (tower f m 1) := T.mono (T.exp 1)
      _ = tower f (m+1) 1 := rfl
  | m+1, y+1 => by
    have T := tower_good G m
    have ih := ack_lt_tower G (m+1) y
    rw [ack_succ_succ]
    calc ack m (ack (m+1) y) < tower f m (ack (m+1) y + 1) := ack_lt_tower G m _
      _ ≤ tower f m (tower f (m+1) (y+1)) := T.mono ih
      _ = it (tower f m) (2^(y+1)+1) (y+1) := rfl
      _ ≤ it (tower f m) (2^(y+1)+1) (y+1+1) := it_mono T.mono _ (Nat.le_succ _)
      _ ≤ it (tower f m) (2^(y+1+1)) (y+1+1) :=
          it_count_mono T.exp _ (by rw [pow_succ 2 (y+1)]; have := Nat.two_pow_pos (y+1); omega)
      _ = tower f (m+1) (y+1+1) := rfl

/-- One tower level above `M` beats `ack M ∘ f` at an input shifted by `d`,
as soon as `2^x ≥ d+3`. -/
theorem ack_after_shift_lt {f : ℕ → ℕ} (G : Good f) (M d x : ℕ) (big : d+3 ≤ 2^x) :
    ack M (f (x+d)) < tower f (M+1) x := by
  have T := tower_good G M
  have e1 : ack M (f (x+d)) < tower f M (f (x+d) + 1) := ack_lt_tower G M _
  have e2 : f (x+d) + 1 ≤ tower f M (tower f M (x+d)) :=
    Nat.succ_le_of_lt ((base_le_tower G M _).trans_lt (T.exp _))
  have e3 : it (tower f M) 3 (x+d) ≤ it (tower f M) 3 (it (tower f M) d x) :=
    it_mono T.mono 3 (it_ge T.exp d x)
  calc ack M (f (x+d)) < tower f M (f (x+d) + 1) := e1
    _ ≤ tower f M (tower f M (tower f M (x+d))) := T.mono e2
    _ = it (tower f M) 3 (x+d) := rfl
    _ ≤ it (tower f M) 3 (it (tower f M) d x) := e3
    _ = it (tower f M) (3+d) x := (it_add _ 3 d x).symm
    _ ≤ it (tower f M) (2^x) x := it_count_mono T.exp x (by omega)
    _ = tower f (M+1) x := rfl

/-! ## 3. Successor extensions of literal tapes -/

/-- Append the root node row `(0,1,2,n+1,n+2)/2` to a tape with `n` rows. -/
def succExt (P : Pat) : Pat := P ++ [nodeRow 0 (P.length+1)]

theorem succExt_length (P : Pat) : (succExt P).length = P.length + 1 := by
  simp [succExt]

theorem succExt_dropLast (P : Pat) : (succExt P).dropLast = P := by
  simp [succExt]

theorem nodeRow_rowAt {j : ℕ} (hj : 3 ≤ j) : RowAt j (nodeRow 0 j) := by
  simp only [nodeRow, if_true]
  refine ⟨?_, by simp, by simp [fromEnd], by simp [fromEnd], Or.inl (by simp)⟩
  simp [Increasing, List.pairwise_cons]
  omega

theorem succExt_valid {P : Pat} (v : Valid P) : Valid (succExt P) := by
  have L := v.base_len
  refine ⟨v.starts.trans (List.prefix_append _ _), fun i h => ?_⟩
  rw [succExt_length] at h
  by_cases hi : i < P.length
  · have e : (succExt P)[i] = P[i] := by
      simp only [succExt]; rw [List.getElem_append_left hi]
    rw [e]; exact v.rows i hi
  · have hi' : i = P.length := by omega
    have e : (succExt P)[i] = nodeRow 0 (P.length+1) := by
      simp only [succExt]; rw [List.getElem_append_right (by omega)]; simp [hi']
    rw [e, hi']
    exact nodeRow_rowAt (by omega)

theorem succExt_case {P : Pat} (v : Valid P) : Raw.case (succExt P) = .successor := by
  obtain ⟨X,hX⟩ := v.starts
  have := case_node X 0 (P.length+1)
  simp only [if_true] at this
  rw [succExt, ← hX]
  rw [hX] at this ⊢
  simpa [hX] using this

/-- If `f` is the numeric function of `P` at positive inputs and stays
positive, then `x ↦ f^[2^x] x` is the numeric function of `succExt P`. -/
theorem succExt_computes {P : Pat} (v : Valid P) {f : ℕ → ℕ}
    (run : ∀ x, 0 < x → Computes P x (f x)) (G : Good f) {x : ℕ} (hx : 0 < x) :
    Computes (succExt P) x (it f (2^x) x) := by
  refine .succ (succExt_case v) (fun i => it f i x) rfl (fun i _ => ?_) rfl
  rw [succExt_dropLast]
  exact run _ (hx.trans_le (by have := it_ge G.exp i x; omega))

/-- Iterated successor extension. -/
def succExtN (Q : Pat) : ℕ → Pat
  | 0 => Q
  | k+1 => succExt (succExtN Q k)

theorem succExtN_valid {Q : Pat} (v : Valid Q) : ∀ k, Valid (succExtN Q k)
  | 0 => v
  | k+1 => succExt_valid (succExtN_valid v k)

theorem succExtN_length (Q : Pat) : ∀ k, (succExtN Q k).length = Q.length + k
  | 0 => rfl
  | k+1 => by rw [succExtN, succExt_length, succExtN_length Q k]; omega

theorem succExtN_computes {Q : Pat} (v : Valid Q) {f : ℕ → ℕ}
    (run : ∀ x, 0 < x → Computes Q x (f x)) (G : Good f) :
    ∀ k x, 0 < x → Computes (succExtN Q k) x (tower f k x)
  | 0, x, hx => run x hx
  | k+1, _, hx =>
    succExt_computes (succExtN_valid v k) (fun y hy => succExtN_computes v run G k y hy)
      (tower_good G k) hx

/-! ## 4. The obstruction under total F -/

open LogicUnity.Lanes.AstraA2 in
/-- The numeric function of a valid stable tape under total F,
padded by `1` at input `0`. -/
noncomputable def fnum (H : Leveled) {Q : Pat} (v : Valid Q) (x : ℕ) : ℕ :=
  if h : 0 < x then (total_of_leveled H v h).exists.choose else 1

theorem fnum_run (H : Leveled) {Q : Pat} (v : Valid Q) {x : ℕ} (hx : 0 < x) :
    Computes Q x (fnum H v x) := by
  simpa only [fnum, dif_pos hx] using (total_of_leveled H v hx).exists.choose_spec

open LogicUnity.Lanes.AstraA2 in
theorem fnum_good (H : Leveled) {Q : Pat} (v : Valid Q) (s : Stable Q) : Good (fnum H v) := by
  have e0 : fnum H v 0 = 1 := by simp [fnum]
  have pos : ∀ y, 0 < y → y < fnum H v y := fun y hy => (fnum_run H v hy).input_lt_output
  refine ⟨fun x y h => ?_, fun x => ?_⟩
  · by_cases x0 : 0 < x
    · rcases eq_or_lt_of_le h with rfl | lt
      · exact le_rfl
      · exact ((fnum_run H v x0).input_strictMono (fnum_run H v (x0.trans lt)) v s lt).le
    · have : x = 0 := by omega
      subst x
      by_cases y0 : 0 < y
      · have := pos y y0; omega
      · have : y = 0 := by omega
        subst y; exact le_rfl
  · by_cases x0 : 0 < x
    · exact pos x x0
    · have : x = 0 := by omega
      subst x; omega

open LogicUnity.Lanes.AstraA2 in
/-- **Fixed-tape obstruction.** Under total F, for every valid stable tape Q,
shift c and Ackermann level M, from `r0 = Q.length + M + 1 + (Q.length+M+c+5)`
on, `ack M (f(Q, r+c+1)) < F(r)`. -/
theorem ack_lt_F_eventually (H : Leveled) {Q : Pat} (v : Valid Q) (s : Stable Q)
    (c M : ℕ) {r w : ℕ} (big : Q.length + M + 1 + (Q.length + M + c + 5) ≤ r)
    (run : Computes Q (r+c+1) w) : ack M w < sig H (uL r) := by
  set f := fnum H v
  have G := fnum_good H v s
  set ℓ := Q.length + (M+1)
  set x := r - ℓ
  set d := ℓ + c + 1
  have hx : 0 < x := by omega
  have rx : r = x + ℓ := by omega
  have pow : d + 3 ≤ 2^x := by
    have := Nat.lt_two_pow_self (n := x)
    omega
  have wf : w = f (x+d) := by
    have e : x + d = r + c + 1 := by omega
    rw [e]; exact run.functional (fnum_run H v (by omega))
  have key := ack_after_shift_lt G M d x pow
  have S := succExtN_computes v (fun y hy => fnum_run H v hy) G (M+1) x hx
  have F := AppDyadicOutputBound.pow_output_le_F H (succExtN_valid v (M+1)) hx S
  rw [succExtN_length, ← rx] at F
  rw [wf]
  exact key.trans ((Nat.lt_two_pow_self).trans_le F)

open LogicUnity.Lanes.AstraA2 in
/-- The same with any primitive recursive bound `g`. -/
theorem primrec_lt_F_eventually (H : Leveled) {Q : Pat} (v : Valid Q) (s : Stable Q)
    (c : ℕ) {g : ℕ → ℕ} (pr : Nat.Primrec g) :
    ∃ r0, ∀ r ≥ r0, ∀ w, Computes Q (r+c+1) w → g w < sig H (uL r) := by
  obtain ⟨M,hM⟩ := exists_lt_ack_of_nat_primrec pr
  exact ⟨_, fun r big w run => (hM w).trans (ack_lt_F_eventually H v s c M big run)⟩

open LogicUnity.Lanes.AstraA2 in
/-- Families numerically dominated by one valid stable tape cannot realize the
converse with a primitive recursive `g`, under total F. -/
theorem no_dominated_supplier (H : Leveled) {Q : Pat} (vQ : Valid Q) (sQ : Stable Q)
    {P : ℕ → Pat} {c : ℕ} {g : ℕ → ℕ} (pr : Nat.Primrec g)
    (dom : ∀ r v w, Computes (P r) (r+c+1) v → Computes Q (r+c+1) w → v ≤ w)
    (S : Supplier P c g) : False := by
  obtain ⟨M,hM⟩ := exists_lt_ack_of_nat_primrec pr
  obtain ⟨r,hr⟩ : ∃ r, r = Q.length + M + 1 + (Q.length + M + c + 5) := ⟨_,rfl⟩
  obtain ⟨v,run⟩ := (total_of_leveled H (S.valid r) (Nat.succ_pos (r+c))).exists
  have runQ := fnum_run H vQ (Nat.succ_pos (r+c))
  have up := F_lt_of_supplier H S run
  have down := ack_lt_F_eventually H vQ sQ c M hr.ge runQ
  have := (hM v).trans_le (ack_mono_right M (dom r v _ run runQ))
  omega

open LogicUnity.Lanes.AstraA2 in
/-- **No constant converse, unconditionally.** If a valid stable tape Q has
total f (for instance, a raw rank), then no primitive recursive g and shift c
make the constant family Q a supplier. No F hypothesis is used: the supplier
itself would make F total, and then the obstruction applies. -/
theorem no_constant_supplier {Q : Pat} (vQ : Valid Q) (sQ : Stable Q)
    (tot : ∀ m, 0 < m → ∃ v, Computes Q m v) {c : ℕ} {g : ℕ → ℕ} (pr : Nat.Primrec g)
    (S : Supplier (fun _ => Q) c g) : False := by
  have FT := ftotal_of_supplier S (fun r => tot (r+c+1) (Nat.succ_pos _))
  exact no_dominated_supplier (leveled_of_F FT) vQ sQ pr
    (fun _ _ _ a b => le_of_eq (a.functional b)) S

open LogicUnity.Lanes.AstraA2 in
/-- In particular a constant supplier on a valid stable tape refutes Qi totality. -/
theorem constant_supplier_refutes_qiTotal {Q : Pat} (vQ : Valid Q) (sQ : Stable Q)
    {c : ℕ} {g : ℕ → ℕ} (pr : Nat.Primrec g) (S : Supplier (fun _ => Q) c g) : ¬ QiTotal :=
  fun T => no_constant_supplier vQ sQ (T Q vQ) pr S

end LogicUnity.CrossRepo.AppReverseF

#print axioms LogicUnity.CrossRepo.AppReverseF.ftotal_of_qiTotal
#print axioms LogicUnity.CrossRepo.AppReverseF.ftotal_of_ranked_supplier
#print axioms LogicUnity.CrossRepo.AppReverseF.supplier_iff_lt
#print axioms LogicUnity.CrossRepo.AppReverseF.succExt_valid
#print axioms LogicUnity.CrossRepo.AppReverseF.succExtN_computes
#print axioms LogicUnity.CrossRepo.AppReverseF.ack_lt_tower
#print axioms LogicUnity.CrossRepo.AppReverseF.ack_lt_F_eventually
#print axioms LogicUnity.CrossRepo.AppReverseF.primrec_lt_F_eventually
#print axioms LogicUnity.CrossRepo.AppReverseF.no_dominated_supplier
#print axioms LogicUnity.CrossRepo.AppReverseF.no_constant_supplier
#print axioms LogicUnity.CrossRepo.AppReverseF.constant_supplier_refutes_qiTotal
