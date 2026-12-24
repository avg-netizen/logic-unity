import LogicUnity.CrossRepo.RoadCrossRootStandInsSquare
import LogicUnity.CrossRepo.DotCrossRootCrossingCopySplice
/-!
# CROSS-ROOT: tails of rows (h,j,·,·)/1 and closing rows, 1: the laws

A *tail* is built from rows `(h,j,i,i+1)/1` (place `i`, fixed `h < j`) by `cat` (one after the other), `cap` (a closing row over a tail) and `lap` (and one more closing row over that closing row): `Tl`, `Tl.rows`.

* **`idle_tail`**, **`dead_tail`**: after a row `(b,c,j,j+1)/1` in place `j` a tail with `h = c` directly behind it, or a tail with `h = b` anywhere behind it, does not change the rank.
* **`square_tail`**: after `(0,1,2,3,j,j+1)/3` a tail with `4 ≤ h < j` changes the factor `ω` to `act y ω`: each row squares the factor, closing rows give suprema of iterates.
-/
set_option linter.unusedSectionVars false
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open scoped Ordinal
private abbrev O := Ordinal.{0}
namespace Tail
open StandIns
open DotCrossRootCrossingCopy (optMap_cat)
open OutsideFour (sh_up sh_low lift_node_low)
variable {U V W A B P Q : Pat} {a m x y b' : O} {b c h i j n k d : ℕ}

inductive Tl | row | cat (a b : Tl) | cap (a : Tl) | lap (a : Tl)
namespace Tl
def len : Tl → ℕ | row => 1 | cat a b => a.len + b.len | cap a => a.len + 1 | lap a => a.len + 2
def rows (h j : ℕ) : Tl → ℕ → Pat
  | row, i => [four h j i]
  | cat a b, i => a.rows h j i ++ b.rows h j (i + a.len)
  | cap a, i => a.rows h j i ++ [nodeRow i (i + a.len)]
  | lap a, i => a.rows h j i ++ [nodeRow i (i + a.len)] ++ [nodeRow (i + a.len) (i + a.len + 1)]
@[simp] theorem rows_len : ∀ (y : Tl) (i : ℕ), (y.rows h j i).length = y.len
  | row, _ => rfl
  | cat a b, i => by simp [rows,len,a.rows_len,b.rows_len]
  | cap a, i => by simp [rows,len,a.rows_len]
  | lap a, i => by simp [rows,len,a.rows_len]
theorem pos : ∀ y : Tl, 0 < y.len
  | row => Nat.one_pos
  | cat a _ => by have := a.pos; unfold len; omega
  | cap _ => by unfold len; omega
  | lap _ => by unfold len; omega
end Tl

theorem lift_four (ci : c ≤ i) (d : ℕ) : liftAt c d [four h j i] = [four (sh c d h) (sh c d j) (i+d)] := by
  simp only [liftAt,List.map_cons,List.map_nil,mapRow,four,sh_up ci,sh_up (show c ≤ i+1 by omega)]
  simp; omega
/-- A tail moves with its place. -/
theorem lift_rows (c4 : 4 < c) (d : ℕ) : ∀ (y : Tl) (i : ℕ), c ≤ i → liftAt c d (y.rows h j i) = y.rows (sh c d h) (sh c d j) (i+d)
  | .row, i, l => lift_four l d
  | .cat a b, i, l => by
    simp only [Tl.rows,lift_append,lift_rows c4 d a i l,lift_rows c4 d b (i+a.len) (by omega)]
    rw [show i+a.len+d = i+d+a.len by omega]
  | .cap a, i, l => by
    simp only [Tl.rows,lift_append,lift_rows c4 d a i l,OutsideFour.lift_node c4 l (show i ≤ i+a.len by omega) d]
    rw [show i+a.len+d = i+d+a.len by omega]
  | .lap a, i, l => by
    simp only [Tl.rows,lift_append,lift_rows c4 d a i l,OutsideFour.lift_node c4 l (show i ≤ i+a.len by omega) d,
      OutsideFour.lift_node c4 (show c ≤ i+a.len by omega) (show i+a.len ≤ i+a.len+1 by omega) d]
    rw [show i+a.len+d = i+d+a.len by omega,show i+a.len+1+d = i+d+a.len+1 by omega]

/-- Tails one after the other. -/
def lens : List Tl → ℕ | [] => 0 | y::x => y.len + lens x
def rowsL (h j : ℕ) : List Tl → ℕ → Pat | [], _ => [] | y::x, i => y.rows h j i ++ rowsL h j x (i + y.len)
@[simp] theorem rowsL_len : ∀ (x : List Tl) (i : ℕ), (rowsL h j x i).length = lens x
  | [], _ => rfl
  | y::x, i => by simp [rowsL,lens,rowsL_len x]
theorem lens_append (x y : List Tl) : lens (x++y) = lens x + lens y := by
  induction x with
  | nil => simp [lens]
  | cons a x ih => simp [lens,ih]; omega
theorem rowsL_append : ∀ (x y : List Tl) (i : ℕ), rowsL h j (x++y) i = rowsL h j x i ++ rowsL h j y (i + lens x)
  | [], _, _ => by simp [rowsL,lens]
  | a::x, y, i => by simp only [List.cons_append,rowsL,rowsL_append x y,lens,List.append_assoc]; rw [show i+a.len+lens x = i+(a.len+lens x) by omega]
theorem rowsL_one (y : Tl) (i : ℕ) : rowsL h j [y] i = y.rows h j i := by simp [rowsL]
theorem rowsL_snoc (x : List Tl) (y : Tl) (i : ℕ) : rowsL h j (x++[y]) i = rowsL h j x i ++ y.rows h j (i + lens x) := by rw [rowsL_append,rowsL_one]
theorem lens_one (y : Tl) : lens [y] = y.len := by simp [lens]

/-! ## Closing rows -/

section Close
variable (hj : h < j) (jB : j < slot B)
include hj jB

theorem fixed (y : Tl) (hB : 4 < slot B) (d : ℕ) (i : ℕ) (l : slot B ≤ i) : liftAt (slot B) d (y.rows h j i) = y.rows h j (i+d) := by
  rw [lift_rows hB d y i l,sh_low (by omega),sh_low jB]

theorem seq_rows (hB : 4 < slot B) (x : List Tl) (y : Tl) (n : ℕ) :
    sequence (B ++ rowsL h j x (slot B)) (y.rows h j (slot B + lens x)) n = B ++ rowsL h j (x ++ List.replicate n y) (slot B) := by
  have sl : slot (B ++ rowsL h j x (slot B)) = slot B + lens x := by rw [slot_add,rowsL_len]
  induction n with
  | zero => simp [sequence_zero]
  | succ n ih =>
    rw [sequence_step,ih,sl,lift_rows (by omega) _ y _ le_rfl,sh_low (by omega),sh_low (by omega),List.replicate_succ',← List.append_assoc x,rowsL_snoc,
      List.append_assoc B,Tl.rows_len]
    congr 3
    rw [lens_append]
    have : lens (List.replicate n y) = y.len*n := by
      clear ih
      induction n with
      | zero => rfl
      | succ n ih => rw [List.replicate_succ,lens,ih]; ring
    rw [this]; omega

/-- **A closing row over the last tail.** -/
theorem cap_weak (hB : 4 < slot B) {x : List Tl} {y : Tl} {g : ℕ → O} (k : ∀ n, Weak (B ++ rowsL h j (x ++ List.replicate n y) (slot B)) (g n)) :
    Weak (B ++ rowsL h j (x ++ [y.cap]) (slot B)) (⨆ n, g (2^(n+1))) := by
  have sl : slot (B ++ rowsL h j x (slot B)) = slot B + lens x := by rw [slot_add,rowsL_len]
  have one := k 1
  rw [← seq_rows hj jB hB x y 1,sequence_step,sequence_zero,Nat.mul_zero,sl,lift_rows (by omega) _ y _ le_rfl,sh_low (by omega),sh_low (by omega),Nat.add_zero] at one
  have C := Weak.close one (by rw [Tl.rows_len]; exact y.pos) (g:=fun n => g (2^(n+1))) fun n => by rw [seq_rows hj jB hB x y]; exact k _
  have e : closeAt (B ++ rowsL h j x (slot B)) (y.rows h j (slot B + lens x)) = B ++ rowsL h j (x ++ [y.cap]) (slot B) := by
    rw [closeAt,sl,slot_add,sl,rowsL_snoc,Tl.rows,Tl.rows_len]
    simp only [List.append_assoc]
  rwa [e] at C

omit hj jB in
theorem caps_len (y : Tl) (n : ℕ) : (Tl.cap^[n] y).len = y.len + n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply',Tl.len,ih]; rfl

/-- **One more closing row over the closing row.** -/
theorem lap_weak (hB : 4 < slot B) {x : List Tl} {y : Tl} {g : ℕ → O} (k : ∀ n, Weak (B ++ rowsL h j (x ++ [Tl.cap^[n] y]) (slot B)) (g n)) :
    Weak (B ++ rowsL h j (x ++ [y.lap]) (slot B)) (⨆ n, g (2^(n+1))) := by
  have sl : ∀ z : Tl, slot (B ++ rowsL h j (x++[z]) (slot B)) = slot B + lens x + z.len := fun z => by rw [slot_add,rowsL_len,lens_append,lens_one]; omega
  have yp := y.pos
  have seq : ∀ n, sequence (B ++ rowsL h j (x++[y]) (slot B)) [nodeRow (slot B + lens x) (slot B + lens x + y.len)] n = B ++ rowsL h j (x ++ [Tl.cap^[n] y]) (slot B) := by
    intro n
    induction n with
    | zero => rw [sequence_zero]; rfl
    | succ n ih =>
      rw [sequence_step,ih,sl,lift_node_low (by omega) (by omega) (by omega) le_rfl,Function.iterate_succ_apply',rowsL_snoc,rowsL_snoc,Tl.rows,caps_len]
      simp only [List.append_assoc,List.length_singleton]
      rw [show slot B + lens x + y.len + 1*n = slot B + lens x + (y.len+n) by omega]
  have one := k 1
  rw [← seq 1,sequence_step,sequence_zero,Nat.mul_zero,sl,lift_node_low (by omega) (by omega) (by omega) le_rfl,Nat.add_zero] at one
  have C := Weak.close one (by simp) (g:=fun n => g (2^(n+1))) fun n => by rw [seq]; exact k _
  have e : closeAt (B ++ rowsL h j (x++[y]) (slot B)) [nodeRow (slot B + lens x) (slot B + lens x + y.len)] = B ++ rowsL h j (x ++ [y.lap]) (slot B) := by
    rw [closeAt,sl,slot_add _ [nodeRow _ _],sl,rowsL_snoc,rowsL_snoc,Tl.rows]
    simp only [List.append_assoc,List.length_singleton,Nat.add_assoc]
  rwa [e] at C
end Close

/-! ## The action of a tail -/

/-- The supremum of the iterates at `2, 4, 8, …`. -/
noncomputable def capF (F : O → O) (m : O) : O := ⨆ n : ℕ, F^[2^(n+1)] m
/-- What a tail does to a value if one row does `f`. -/
noncomputable def act (f : O → O) : Tl → O → O
  | .row => f
  | .cat a b => act f b ∘ act f a
  | .cap a => capF (act f a)
  | .lap a => fun m => ⨆ n : ℕ, (capF^[2^(n+1)] (act f a)) m
theorem act_caps (f : O → O) (y : Tl) : ∀ n, act f (Tl.cap^[n] y) = capF^[n] (act f y)
  | 0 => rfl
  | n+1 => by rw [Function.iterate_succ_apply',Function.iterate_succ_apply',act,act_caps f y n]

/-- `K x m`: a context in which the tails `x` stand and the value is `m`. -/
theorem act_all {f : O → O} (K : List Tl → O → Prop) (row : ∀ x m, K x m → K (x++[.row]) (f m))
    (cat : ∀ x y z m, K (x++[y]++[z]) m → K (x++[.cat y z]) m)
    (cap : ∀ x y (g : ℕ → O), (∀ n, K (x++List.replicate n y) (g n)) → K (x++[.cap y]) (⨆ n, g (2^(n+1))))
    (lap : ∀ x y (g : ℕ → O), (∀ n, K (x++[Tl.cap^[n] y]) (g n)) → K (x++[.lap y]) (⨆ n, g (2^(n+1)))) :
    ∀ (y : Tl) (x : List Tl) (m : O), K x m → K (x++[y]) (act f y m) := by
  have capS : ∀ y, (∀ x m, K x m → K (x++[y]) (act f y m)) → ∀ x m, K x m → K (x++[.cap y]) (capF (act f y) m) := by
    intro y iy x m k
    refine cap x y (fun n => (act f y)^[n] m) fun n => ?_
    induction n with
    | zero => simpa using k
    | succ n ih => rw [List.replicate_succ',← List.append_assoc,Function.iterate_succ_apply']; exact iy _ _ ih
  intro y
  induction y with
  | row => exact row
  | cat a b ia ib => exact fun x m k => cat _ _ _ _ (ib _ _ (ia _ _ k))
  | cap a ia => exact capS a ia
  | lap a ia =>
    intro x m k
    refine lap x a (fun n => (capF^[n] (act f a)) m) fun n => ?_
    have all : ∀ n, ∀ x m, K x m → K (x++[Tl.cap^[n] a]) (act f (Tl.cap^[n] a) m) := fun n => by
      induction n with
      | zero => exact ia
      | succ n ih => rw [Function.iterate_succ_apply']; exact capS _ ih
    have := all n x m k
    rwa [act_caps] at this

theorem act_id : ∀ y : Tl, act (fun m => m) y = fun m => m := by
  have c : capF (fun m => m) = fun m => m := by
    funext m; unfold capF; simp only [show ∀ n : ℕ, (fun m : O => m)^[n] m = m from fun n => Function.iterate_fixed rfl n]; simp
  have cs : ∀ n, capF^[n] (fun m => m) = fun m => m := fun n => by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',ih,c]
  intro y
  induction y with
  | row => rfl
  | cat a b ia ib => funext m; simp [act,ia,ib]
  | cap a ia => rw [act,ia,c]
  | lap a ia => funext m; simp only [act,ia,cs]; simp

theorem rows_cat (x : List Tl) (y z : Tl) (i : ℕ) : rowsL h j (x++[y]++[z]) i = rowsL h j (x++[.cat y z]) i := by
  rw [rowsL_snoc,rowsL_snoc,rowsL_snoc,lens_append,lens_one,Tl.rows,List.append_assoc,Nat.add_assoc]

/-! ## Copies of a tail -/

theorem remap_rows (c3 : 3 ≤ c) (cj : c < j) : ∀ (y : Tl) (n : ℕ), j+1+n+y.len ≤ i →
    optMap (remap (four c j i)) (y.rows c j (j+1+n)) = some (y.rows j i (i+1+n)) := by
  have node : ∀ q n, q < n → j+1+n < i → optMap (remap (four c j i)) [nodeRow (j+1+q) (j+1+n)] = some [nodeRow (i+1+q) (i+1+n)] := fun q n l u => by
    have := remap_rw c3 cj (some q) u (fun _ e => by cases e; exact l)
    simp only [StandIns.rw] at this
    simp [optMap,this]
  intro y
  induction y with
  | row =>
    intro n l
    have := remap_rw c3 cj none (n:=n) (i:=i) (by simpa [Tl.len] using l) (fun _ e => by cases e)
    simp only [StandIns.rw] at this
    simp [Tl.rows,optMap,this]
  | cat a b ia ib =>
    intro n l
    rw [Tl.len] at l
    have q := ib (n+a.len) (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc] at q
    rw [Tl.rows,optMap_cat,ia n (by omega),q]; rfl
  | cap a ia =>
    intro n l
    rw [Tl.len] at l
    have q := node n (n+a.len) (by have := a.pos; omega) (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc] at q
    rw [Tl.rows,optMap_cat,ia n (by omega),q]; rfl
  | lap a ia =>
    intro n l
    rw [Tl.len] at l
    have q := node n (n+a.len) (by have := a.pos; omega) (by omega)
    have r := node (n+a.len) (n+a.len+1) (by omega) (by omega)
    simp only [← Nat.add_assoc] at q r
    rw [Tl.rows,optMap_cat,optMap_cat,ia n (by omega),q,r]; rfl
theorem remap_rowsL (c3 : 3 ≤ c) (cj : c < j) : ∀ (x : List Tl) (n : ℕ), j+1+n+lens x ≤ i →
    optMap (remap (four c j i)) (rowsL c j x (j+1+n)) = some (rowsL j i x (i+1+n)) := by
  intro x
  induction x with
  | nil => intro n _; rfl
  | cons y x ih =>
    intro n l
    rw [lens] at l
    have q := ih (n+y.len) (by omega)
    rw [← Nat.add_assoc,← Nat.add_assoc] at q
    rw [rowsL,optMap_cat,remap_rows c3 cj y n (by omega),q]; rfl

/-- **One row `(h,j,i,i+1)` behind a row `t` in place `j` and tails copies all of this**, if the copy has a rank. -/
theorem copy_row {t t' : Row×ℕ} {x : List Tl} {y z : O} (h3 : 3 ≤ h) (hj : h < slot A)
    (R : Weak (A++[t]++rowsL h (slot A) x (slot A+1)) y) (r : remap (four h (slot A) (slot A+1+lens x)) t = some t')
    (Z : Weak (A++[t]++rowsL h (slot A) x (slot A+1)++[t']++rowsL (slot A) (slot A+1+lens x) x (slot A+1+lens x+1)) z) :
    Weak (A++[t]++rowsL h (slot A) (x++[.row]) (slot A+1)) z := by
  have len : slot (A++[t]++rowsL h (slot A) x (slot A+1)) = slot A+1+lens x := by rw [slot_add,slot_add,rowsL_len]; rfl
  have ji : slot A < slot A+1+lens x := by omega
  rw [rowsL_snoc,← List.append_assoc]
  have rowA : RowAt (slot (A++[t]++rowsL h (slot A) x (slot A+1))) (four h (slot A) (slot A+1+lens x)) := by
    rw [len]; exact four_at (by omega) hj ji
  have v := valid_snoc R.valid (by rw [← slot_eq']; exact rowA)
  have cp : copied (stem++(A++[t]++rowsL h (slot A) x (slot A+1))++[four h (slot A) (slot A+1+lens x)]) =
      some (stem++(A++[t]++rowsL h (slot A) x (slot A+1)++[t']++rowsL (slot A) (slot A+1+lens x) x (slot A+1+lens x+1))) := by
    rw [copy_stem v (show 4 ≤ slot A by omega),Product.body,four_span]
    have e : (stem++(A++[t]++rowsL h (slot A) x (slot A+1))).drop (slot A-1) = t :: rowsL h (slot A) x (slot A+1) := by
      rw [List.append_assoc A,← List.append_assoc stem A,← StandIns.slot_len A,List.drop_left]; rfl
    rw [e,List.take_of_length_le (by simp; omega)]
    have q := remap_rowsL h3 hj x 0 (i:=slot A+1+lens x) (by omega)
    simp only [Nat.add_zero] at q
    simp only [optMap]
    rw [r,q]
    simp [List.append_assoc]
  have tag : Raw.case (stem++(A++[t]++rowsL h (slot A) x (slot A+1))++[four h (slot A) (slot A+1+lens x)]) = .M := by
    rw [Raw.case,if_neg (by simp; omega),cp,if_neg (by simp)]
    exact kind_concat (q:=stem++(A++[t]++rowsL h (slot A) x (slot A+1))) (s:=[h,slot A,slot A+1+lens x,slot A+1+lens x+1]) (l:=1) (by simp; omega) |>.trans
      (by rw [if_neg (by simp),if_neg (by simp)])
  have step := M_of_triv cp (fun r m z => by simpa using Z.stable [] r m z)
  exact R.snoc rowA (by show suitable (four _ _ _).1 = false; simp [suitable,four]) (four_form (by omega) hj ji) (.trans tag step Z.rank)

/-! ## The three laws -/

/-- **A tail with the first entry `b` anywhere behind the row `(b,c,j,j+1)`: the rank stays.** -/
theorem dead_tail (y : Tl) (H : Weak (A++[four b c (slot A)]++W) a) (b3 : 3 ≤ b) (bc : b < c) (cj : c < slot A) :
    Weak (A++[four b c (slot A)]++W++y.rows b (slot A) (slot (A++[four b c (slot A)]++W))) a := by
  have g : 4 < slot A := by omega
  have jB : slot A < slot (A++[four b c (slot A)]++W) := by rw [slot_add,slot_add]; simp; omega
  have bj : b < slot A := by omega
  have := act_all (f:=fun m => m) (fun x m => Weak (A++[four b c (slot A)]++W++rowsL b (slot A) x (slot (A++[four b c (slot A)]++W))) m)
    (fun x m k => by
      rw [List.append_assoc (A++_)] at k
      have := k.four_dead b3 bc cj
      rw [← List.append_assoc] at this
      rwa [rowsL_snoc,← List.append_assoc,Tl.rows,show slot (A++[four b c (slot A)]++W)+lens x = slot (A++[four b c (slot A)]++W++rowsL b (slot A) x (slot (A++[four b c (slot A)]++W))) by
        rw [slot_add _ (rowsL _ _ _ _),rowsL_len]])
    (fun x y z m k => by rwa [rows_cat] at k) (fun x y g' k => cap_weak bj jB (by omega) k) (fun x y g' k => lap_weak bj jB (by omega) k)
    y [] a (by simpa [rowsL] using H)
  rwa [act_id,List.nil_append,rowsL_one] at this

/-- **A tail with the first entry `c` directly behind the row `(b,c,j,j+1)`: the rank stays.** -/
theorem idle_tail (y : Tl) (H : Weak (A++[four b c (slot A)]) a) (b3 : 3 ≤ b) (bc : b < c) (cj : c < slot A) :
    Weak (A++[four b c (slot A)]++y.rows c (slot A) (slot A+1)) a := by
  let K : List Tl → O → Prop := fun x m => m = 1 ∧ ∀ ⦃A b c a⦄, 3 ≤ b → b < c → c < slot A → Weak (A++[four b c (slot A)]) a →
    Weak (A++[four b c (slot A)]++rowsL c (slot A) x (slot A+1)) a
  have one : ∀ {g : ℕ → O}, (∀ n, g n = 1) → (⨆ n, g (2^(n+1))) = 1 := fun h => by simp only [h]; simp
  have k1 : ∀ A : Pat, ∀ t : Row×ℕ, slot (A++[t]) = slot A+1 := fun A t => by rw [slot_add]; rfl
  have := act_all (f:=fun m => m) K
    (fun x m k => ⟨k.1,fun A b c a b3 bc cj H => by
      have R := k.2 b3 bc cj H
      have len : slot (A++[four b c (slot A)]++rowsL c (slot A) x (slot A+1)) = slot A+1+lens x := by rw [slot_add,slot_add,rowsL_len]; rfl
      have D := R.four_dead b3 bc cj
      rw [len] at D
      have Z := k.2 (A:=A++[four b c (slot A)]++rowsL c (slot A) x (slot A+1)) b3 (by omega : b < slot A) (by omega) (by rw [len]; exact D)
      rw [len] at Z
      exact copy_row (by omega) cj R (remap_first bc cj (by omega)) Z⟩)
    (fun x y z m k => ⟨k.1,fun A b c a b3 bc cj H => by have := k.2 b3 bc cj H; rwa [rows_cat] at this⟩)
    (fun x y g k => ⟨one fun n => (k n).1,fun A b c a b3 bc cj H => by
      have := cap_weak (B:=A++[four b c (slot A)]) (h:=c) (j:=slot A) (x:=x) (y:=y) (g:=fun _ => a) cj (by rw [k1]; omega) (by rw [k1]; omega) (fun n => by rw [k1]; exact (k n).2 b3 bc cj H)
      rwa [ciSup_const,k1] at this⟩)
    (fun x y g k => ⟨one fun n => (k n).1,fun A b c a b3 bc cj H => by
      have := lap_weak (B:=A++[four b c (slot A)]) (h:=c) (j:=slot A) (x:=x) (y:=y) (g:=fun _ => a) cj (by rw [k1]; omega) (by rw [k1]; omega) (fun n => by rw [k1]; exact (k n).2 b3 bc cj H)
      rwa [ciSup_const,k1] at this⟩)
    y [] 1 ⟨rfl,fun A b c a _ _ _ H => by simpa [rowsL] using H⟩
  have := this.2 b3 bc cj H
  rwa [List.nil_append,rowsL_one] at this

/-- **A tail behind `(0,1,2,3,j,j+1)`: the factor `ω` becomes `act y ω`**, where a row squares the factor. -/
theorem square_tail (y : Tl) (H : Weak A a) (h4 : 4 ≤ h) (hj : h < slot A) :
    Weak (A++[nodeRow 3 (slot A)]++y.rows h (slot A) (slot A+1)) (a*act (fun m => m*m) y ω) := by
  let K : List Tl → O → Prop := fun x m => ∀ ⦃A a h⦄, 4 ≤ h → h < slot A → Weak A a →
    Weak (A++[nodeRow 3 (slot A)]++rowsL h (slot A) x (slot A+1)) (a*m)
  have k1 : ∀ A : Pat, ∀ t : Row×ℕ, slot (A++[t]) = slot A+1 := fun A t => by rw [slot_add]; rfl
  have := act_all (f:=fun m => m*m) K
    (fun x m k A a h h4 hj H => by
      have R := k h4 hj H
      have len : slot (A++[nodeRow 3 (slot A)]++rowsL h (slot A) x (slot A+1)) = slot A+1+lens x := by rw [slot_add,slot_add,rowsL_len]; rfl
      have Z := k (A:=A++[nodeRow 3 (slot A)]++rowsL h (slot A) x (slot A+1)) (h:=slot A) (by omega) (by omega) R
      rw [len,mul_assoc] at Z
      exact copy_row (by omega) hj R (remap_three h4 hj (by omega)) Z)
    (fun x y z m k A a h h4 hj H => by have := k h4 hj H; rwa [rows_cat] at this)
    (fun x y g k A a h h4 hj H => by
      have := cap_weak (B:=A++[nodeRow 3 (slot A)]) (h:=h) (j:=slot A) (x:=x) (y:=y) (g:=fun n => a*g n) hj (by rw [k1]; omega) (by rw [k1]; omega) (fun n => by rw [k1]; exact k n h4 hj H)
      rwa [← Ordinal.mul_iSup,k1] at this)
    (fun x y g k A a h h4 hj H => by
      have := lap_weak (B:=A++[nodeRow 3 (slot A)]) (h:=h) (j:=slot A) (x:=x) (y:=y) (g:=fun n => a*g n) hj (by rw [k1]; omega) (by rw [k1]; omega) (fun n => by rw [k1]; exact k n h4 hj H)
      rwa [← Ordinal.mul_iSup,k1] at this)
    y [] ω fun A a h _ _ H => by simpa [rowsL] using H.first
  have := this h4 hj H
  rwa [List.nil_append,rowsL_one] at this

/-! ## The factor as a block -/

/-- The exponent: a tail turns the factor `m` into `m^(ex y)`. -/
noncomputable def ex : Tl → O
  | .row => 2
  | .cat a b => ex a * ex b
  | .cap a => (ex a)^(ω:O)
  | .lap a => (ex a)^((ω:O)^(ω:O))
theorem pow_big (l : 1 < x) (n : y ≠ 0) : 1 < x^y := one_lt_opow.mpr ⟨l,n⟩
theorem ww_ne : (ω:O)^(ω:O) ≠ 0 := (opow_pos _ omega0_pos).ne'
theorem ex_big : ∀ y : Tl, 1 < ex y
  | .row => by unfold ex; exact one_lt_two
  | .cat a b => by unfold ex; exact (ex_big a).trans_le (le_mul_left _ (zero_lt_one.trans (ex_big b)))
  | .cap a => pow_big (ex_big a) omega0_pos.ne'
  | .lap a => pow_big (ex_big a) ww_ne

theorem sup_dy (l : 1 < a) : (⨆ n : ℕ, a^((2^(n+1) : ℕ) : O)) = a^(ω:O) := by simpa using dyadic l 1
theorem capF_pow {F : O → O} (e : O) (l : 1 < e) (h : ∀ m, 1 < m → F m = m^e) : ∀ m, 1 < m → capF F m = m^(e^(ω:O)) := by
  intro m hm
  have it : ∀ n : ℕ, F^[n] m = m^(e^(n:O)) := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih,h _ (pow_big hm (opow_pos _ (zero_lt_one.trans l)).ne'),← opow_mul,Nat.cast_succ,opow_add_one]
  unfold capF
  simp only [it]
  rw [← (isNormal_opow hm).map_iSup bddAbove_of_small,sup_dy l]
theorem act_ex : ∀ (y : Tl) (m : O), 1 < m → act (fun m => m*m) y m = m^(ex y)
  | .row, m, _ => by unfold act ex; rw [show (2:O) = 1+1 by norm_num,opow_add,opow_one]
  | .cat a b, m, h => by
    unfold act ex
    rw [Function.comp_apply,act_ex a m h,act_ex b _ (pow_big h (zero_lt_one.trans (ex_big a)).ne'),opow_mul]
  | .cap a, m, h => capF_pow _ (ex_big a) (act_ex a) m h
  | .lap a, m, h => by
    have it : ∀ n : ℕ, ∀ m, 1 < m → (capF^[n] (act (fun m => m*m) a)) m = m^((ex a)^((ω:O)^(n:O))) := fun n => by
      induction n with
      | zero => simpa using act_ex a
      | succ n ih =>
        intro m h
        rw [Function.iterate_succ_apply',capF_pow _ (pow_big (ex_big a) (opow_pos _ omega0_pos).ne') ih m h,← opow_mul,Nat.cast_succ,opow_add_one]
    unfold act ex
    simp only [it _ m h]
    rw [← (isNormal_opow h).map_iSup bddAbove_of_small,← (isNormal_opow (ex_big a)).map_iSup bddAbove_of_small,sup_dy one_lt_omega0]

theorem fin_mul {n : ℕ} (h : 0 < n) (b0 : b' ≠ 0) : (n:O)*(ω:O)^b' = (ω:O)^b' := by
  have e : b' = 1+(b'-1) := (Ordinal.add_sub_cancel_of_le (Order.one_le_iff_ne_zero.mpr b0)).symm
  rw [e,opow_add,opow_one,← mul_assoc,natCast_mul_omega0 h]
theorem pow_om {n : ℕ} (h : 0 < n) (b0 : b' ≠ 0) : ((ω:O)^b'*(n:O))^(ω:O) = ((ω:O)^b')^(ω:O) := by
  refine le_antisymm ?_ (opow_le_opow_left _ (le_mul_left _ (by exact_mod_cast h)))
  calc ((ω:O)^b'*(n:O))^(ω:O) ≤ ((ω:O)^(b'+1))^(ω:O) := opow_le_opow_left _ (by rw [opow_add_one]; exact mul_le_mul_right (natCast_lt_omega0 n).le _)
    _ = (ω:O)^((b'+1)*ω) := (opow_mul _ _ _).symm
    _ ≤ (ω:O)^((b'*((2:ℕ):O))*ω) := by
      refine opow_le_opow_right omega0_pos (mul_le_mul_left ?_ _)
      rw [show ((2:ℕ):O) = 1+1 by norm_num,mul_add,mul_one]
      exact add_le_add_right (Order.one_le_iff_ne_zero.mpr b0) _
    _ = ((ω:O)^b')^(ω:O) := by rw [mul_assoc,natCast_mul_omega0 (by norm_num),opow_mul]
theorem pow_ww (x : O) : x^((ω:O)^(ω:O)) = (x^(ω:O))^((ω:O)^(ω:O)) := by
  have : (ω:O)*(ω:O)^(ω:O) = (ω:O)^(ω:O) := by rw [← opow_one_add,one_add_omega0]
  rw [← opow_mul,this]
theorem two_om {k : ℕ} (h : 1 ≤ k) : ((2^k : ℕ):O)^(ω:O) = ω := natCast_opow_omega0 (Nat.one_lt_two_pow (by omega))

open OutsideFour (BlkE In oneRow one_in)
open OutsideFour.Obj
/-- A block of `OrdE` with its rank. -/
def Bk (V : Pat) (x : O) : Prop := BlkE V ∧ 0 < V.length ∧ Block V x
theorem bk_one : Bk oneRow (ω:O) := ⟨one_in,by decide,OutsideFour.one_block⟩
theorem Bk.mul (u : Bk U x) (v : Bk V y) : Bk (product U V) (x*y) := by
  refine ⟨?_,?_,u.2.2.mul v.2.2⟩
  · have q := In.app u.1 (.mul v.1 v.2.1) u.2.1
    rwa [show U ++ relabel 0 (slot U-4) V = product U V by rw [← layer_mul,layer,slot_eq]; congr 2; omega] at q
  · have := u.2.1; rw [← layer_mul,layer,List.length_append]; omega
theorem Bk.pow (u : Bk U x) (v : Bk V y) : Bk (layer 1 U V) (x^y) := by
  refine ⟨?_,?_,u.2.2.opow v.2.2 u.2.1⟩
  · have q := In.app u.1 (.pow v.1 v.2.1) u.2.1
    rwa [show U ++ relabel 1 (slot U-4) V = layer 1 U V by rw [layer,slot_eq]; congr 2; omega] at q
  · have := u.2.1; rw [layer,List.length_append]; omega

/-- The code of an exponent: `2^k`, or `ω^b·2^k` with a block of rank `ω^b`. -/
abbrev TC := Option Pat × ℕ
def oo : Pat := layer 1 oneRow oneRow
def TC.mul (q r : TC) : TC := match r.1 with
  | none => (q.1,q.2+r.2)
  | some V => (some (match q.1 with | none => V | some U => product U V),r.2)
def TC.cap (q : TC) : TC := (some (match q.1 with | none => oneRow | some U => layer 1 U oneRow),0)
def TC.lap (q : TC) : TC := (some (match q.1 with | none => layer 1 oneRow oo | some U => layer 1 U oo),0)
def code : Tl → TC
  | .row => (none,1)
  | .cat a b => (code a).mul (code b)
  | .cap a => (code a).cap
  | .lap a => (code a).lap
def dbl (V : Pat) : Pat := product V V
/-- The block of the factor. -/
def fac (q : TC) : Pat := dbl^[q.2] (match q.1 with | none => oneRow | some U => layer 1 oneRow U)

/-- `q` is a code of `e`. -/
def TC.Ok : TC → O → Prop
  | (none,k), e => 1 ≤ k ∧ e = ((2^k : ℕ):O)
  | (some V,k), e => ∃ b : O, b ≠ 0 ∧ Bk V ((ω:O)^b) ∧ e = (ω:O)^b*((2^k : ℕ):O)
theorem two_add (n k : ℕ) : ((2^n : ℕ):O)*((2^k : ℕ):O) = ((2^(n+k) : ℕ):O) := by rw [pow_add]; exact (Ordinal.natCast_mul _ _).symm
theorem two_pos (k : ℕ) : 0 < 2^k := Nat.two_pow_pos k

theorem TC.Ok.mul : ∀ {q r : TC}, q.Ok x → r.Ok y → (q.mul r).Ok (x*y)
  | (none,n), (none,n'), ⟨h,e⟩, ⟨_,e'⟩ => ⟨show 1 ≤ n+n' by omega,by rw [e,e',two_add]⟩
  | (some U,n), (none,n'), ⟨b,b0,u,e⟩, ⟨_,e'⟩ => ⟨b,b0,u,by rw [e,e',mul_assoc,two_add]⟩
  | (none,n), (some V,n'), ⟨_,e⟩, ⟨b,b0,v,e'⟩ => ⟨b,b0,v,by rw [e,e',← mul_assoc,fin_mul (two_pos _) b0]⟩
  | (some U,n), (some V,n'), ⟨b,b0,u,e⟩, ⟨b',b0',v,e'⟩ => by
    refine ⟨b+b',fun e => b0' (Ordinal.add_eq_zero_iff.mp e).2,?_,?_⟩
    · have := u.mul v; rwa [← opow_add] at this
    · rw [e,e',← mul_assoc,mul_assoc ((ω:O)^b),fin_mul (two_pos _) b0',opow_add]
theorem TC.Ok.cap : ∀ {q : TC}, q.Ok x → q.cap.Ok (x^(ω:O))
  | (none,n), ⟨h,e⟩ => ⟨1,one_ne_zero,by have := bk_one; rwa [← opow_one (ω:O)] at this,by rw [e,two_om h]; simp⟩
  | (some U,n), ⟨b,b0,u,e⟩ => ⟨b*ω,mul_ne_zero b0 omega0_pos.ne',by have := u.pow bk_one; rwa [← opow_mul] at this,by rw [e,pow_om (two_pos _) b0,← opow_mul]; simp⟩
theorem TC.Ok.lap : ∀ {q : TC}, q.Ok x → q.lap.Ok (x^((ω:O)^(ω:O)))
  | (none,n), ⟨h,e⟩ => ⟨(ω:O)^(ω:O),ww_ne,bk_one.pow (bk_one.pow bk_one),by rw [e,pow_ww,two_om h]; simp⟩
  | (some U,n), ⟨b,b0,u,e⟩ => ⟨b*(ω:O)^(ω:O),mul_ne_zero b0 ww_ne,by have := u.pow (bk_one.pow bk_one); rwa [← opow_mul] at this,
      by rw [e,pow_ww,pow_om (two_pos _) b0,← pow_ww,← opow_mul]; simp⟩
theorem code_ok : ∀ y : Tl, (code y).Ok (ex y)
  | .row => ⟨le_rfl,by simp [ex]⟩
  | .cat a b => (code_ok a).mul (code_ok b)
  | .cap a => (code_ok a).cap
  | .lap a => (code_ok a).lap

theorem dbl_bk : ∀ (k : ℕ) {V : Pat} {x : O}, Bk V x → Bk (dbl^[k] V) (x^((2^k : ℕ):O))
  | 0, _, _, h => by simpa using h
  | k+1, _, _, h => by
    rw [Function.iterate_succ_apply',show 2^(k+1) = 2^k+2^k by ring,Nat.cast_add,opow_add]
    exact (dbl_bk k h).mul (dbl_bk k h)
/-- **The factor of a tail is the rank of a block of `OrdE`.** -/
theorem fac_bk {q : TC} {e : O} (h : q.Ok e) : Bk (fac q) ((ω:O)^e) := by
  obtain ⟨o,n⟩ := q
  cases o with
  | none => obtain ⟨_,rfl⟩ := h; exact dbl_bk n bk_one
  | some U =>
    obtain ⟨b,_,u,rfl⟩ := h
    rw [opow_mul]; exact dbl_bk n (bk_one.pow u)
theorem square_fac (y : Tl) : Bk (fac (code y)) (act (fun m => m*m) y ω) := by rw [act_ex y _ one_lt_omega0]; exact fac_bk (code_ok y)

end Tail
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.square_fac
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.dead_tail
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.idle_tail
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.square_tail
