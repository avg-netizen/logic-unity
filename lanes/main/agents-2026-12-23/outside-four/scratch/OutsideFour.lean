import LogicUnity.CrossRepo.RoadCrossRootSevenRows
/-!
# CROSS-ROOT: words of steps after any block, and their closing rows

A *step* `T` appends to a block `U` the rows `T (slot U)`. Basic steps: `x ↦ x^x` (one row), `x ↦ x·y` and `x ↦ x^y` with a block of rank `y`.
A *word* is built from steps by `cat` (one after the other) and `cap` (the closing row after a word: the supremum of its iterates).
`In L`: the blocks and words over the blocks of `L`; a word may stand after any nonempty block; and backwards over a call by rule 5.

* **`Law.cap`**: the closing row after a word with rank function `F` has the rank function `x ↦ sup_n F^n(x)`.
* **`Law.lap`**: one more closing row, over the closing row itself: the supremum over the number of closings.
* `twiceT_spec`, `lapT_spec`: two tapes with 7 rows outside `OrdA`, with the ranks `ε_ω` and `ε_(ω^ω)`.
* **`In.low`**: every such `U` is a block with a rank below the height, if those of `L` are.
* `OrdE`: `OrdA` with these blocks. `known_in`: six known tapes outside `OrdA` are inside, among them `eightT` and `farQ`. `ordE_ranks`: the ranks are those of `OrdA`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open scoped Ordinal
private abbrev O := Ordinal.{0}
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Joint
namespace OutsideFour
variable {U V W : Pat} {T T' : ℕ → Pat} {F F' : O → O} {x y z c m k m' k' : O} {L : Pat → Prop}

/-! ## Below an epsilon number -/

theorem eps_mul_lt (h : x < ε_ c) (l : y < ε_ c) : x*y < ε_ c := by
  have p := isPrincipal_mul_omega0_opow_opow (ε_ c)
  rw [omega0_opow_epsilon,omega0_opow_epsilon] at p
  exact p h l

theorem eps_opow_lt (h : x < ε_ c) (l : y < ε_ c) : x^y < ε_ c := by
  calc x^y ≤ ((ω:O)^x)^y := opow_le_opow_left _ (right_le_opow _ one_lt_omega0)
    _ = ω^(x*y) := (opow_mul _ _ _).symm
    _ < ω^(ε_ c) := (opow_lt_opow_iff_right one_lt_omega0).mpr (eps_mul_lt h l)
    _ = ε_ c := omega0_opow_epsilon c

theorem eps_mono : StrictMono (fun a : O => ε_ a) := epsilon_jump.normal.strictMono

theorem lt_eps (x : O) : x < ε_ (x+1) :=
  (epsilon_jump.normal.strictMono.le_apply (x:=x)).trans_lt (eps_mono (lt_add_one x))

/-! ## Steps -/

/-- `T` appends rows, and after a nonempty block of rank x it gives a block of rank `F x`;
from below `ε_c`, `c ≥ m`, one gets below `ε_(c+k)`. -/
structure Law (T : ℕ → Pat) (F : O → O) (m k : O) : Prop where
  shift : ∀ j, 4 < j → ∀ c, 4 < c → c ≤ j → ∀ d, liftAt c d (T j) = T (j+d)
  pos : ∀ j, 4 < j → 0 < (T j).length
  act : ∀ ⦃U x⦄, Block U x → 0 < U.length → Block (U ++ T (slot U)) (F x)
  infl : ∀ x, 1 < x → x ≤ F x
  bound : ∀ x c, m ≤ c → x < ε_ c → F x < ε_ (c+k)

theorem sh_up {c d i : ℕ} (h : c ≤ i) : sh c d i = i+d := by unfold sh; split_ifs <;> omega
theorem sh_low {c d i : ℕ} (h : i < c) : sh c d i = i := by unfold sh; split_ifs <;> omega

theorem lift_stub {c j : ℕ} (hc : 4 < c) (cj : c ≤ j) (d : ℕ) :
    liftAt c d [BOGainMultiplication.stub j] = [BOGainMultiplication.stub (j+d)] := by
  simp [liftAt,mapRow,BOGainMultiplication.stub,sh_low (show 3 < c by omega),sh_low hc,sh_up cj,sh_up (show c ≤ j+1 by omega)]
  omega

theorem lift_node {c p q : ℕ} (hc : 4 < c) (cp : c ≤ p) (pq : p ≤ q) (d : ℕ) :
    liftAt c d [nodeRow p q] = [nodeRow (p+d) (q+d)] := by
  have a := sh_up (d:=d) (show c ≤ p from cp)
  have b := sh_up (d:=d) (show c ≤ q by omega)
  have e := sh_up (d:=d) (show c ≤ q+1 by omega)
  have z := sh_low (d:=d) (show 0 < c by omega)
  have o := sh_low (d:=d) (show 1 < c by omega)
  have w := sh_low (d:=d) (show 2 < c by omega)
  unfold nodeRow
  rw [if_neg (show p ≠ 0 by omega),if_neg (show p+d ≠ 0 by omega)]
  simp only [liftAt,List.map_cons,List.map_nil,mapRow,a,b,e,z,o,w]
  rw [show q+1+d = q+d+1 by omega]

theorem Law.stub : Law (fun j => [BOGainMultiplication.stub j]) (fun x => x^x) 0 0 where
  shift j h c hc cj d := by
    exact lift_stub hc cj d
  pos _ _ := by simp
  act U x h l := h.diagonal_rank l
  infl x h := (bigger h).le
  bound x c _ h := by rw [add_zero]; exact eps_opow_lt h h

theorem shift_relabel {p : ℕ} (hp : p ≤ 1) (V : Pat) (j : ℕ) (h : 4 < j) (c : ℕ) (hc : 4 < c) (cj : c ≤ j) (d : ℕ) :
    liftAt c d (relabel p (j-4) V) = relabel p (j+d-4) V := by
  unfold relabel liftAt
  rw [List.map_map]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply,mapRow,List.map_map]
  congr 1
  refine List.map_congr_left fun x _ => ?_
  simp only [Function.comp_apply,jump,sh]
  split_ifs <;> omega

theorem Law.mul (h : Block V y) (l : 0 < V.length) : Law (fun j => relabel 0 (j-4) V) (fun x => x*y) (y+1) 0 where
  shift := shift_relabel (by omega) V
  pos _ _ := by simpa [relabel] using l
  act U x u _ := by
    have e : U ++ relabel 0 (slot U-4) V = product U V := by rw [← layer_mul,layer,slot_eq]; congr 2; omega
    rw [e]; exact u.mul h
  infl x _ := le_mul_left x h.positive
  bound x c mc h := by
    rw [add_zero]
    exact eps_mul_lt h ((lt_eps y).trans_le (eps_mono.monotone mc))

theorem Law.pow (h : Block V y) (l : 0 < V.length) : Law (fun j => relabel 1 (j-4) V) (fun x => x^y) (y+1) 0 where
  shift := shift_relabel le_rfl V
  pos _ _ := by simpa [relabel] using l
  act U x u n := by
    have e : U ++ relabel 1 (slot U-4) V = layer 1 U V := by rw [layer,slot_eq]; congr 2; omega
    rw [e]; exact u.opow h n
  infl x hx := left_le_opow x h.positive
  bound x c mc h := by
    rw [add_zero]
    exact eps_opow_lt h ((lt_eps y).trans_le (eps_mono.monotone mc))

/-- One step after the other. -/
def cat (T T' : ℕ → Pat) (j : ℕ) : Pat := T j ++ T' (j + (T j).length)

theorem Law.cat (h : Law T F m k) (h' : Law T' F' m' k') : Law (cat T T') (F' ∘ F) (max m m') (k+k') where
  shift j g c hc cj d := by
    have e := h.shift j g c hc cj d
    have len : (T (j+d)).length = (T j).length := by rw [← e,Above.lift_len]
    unfold OutsideFour.cat
    rw [len,lift_append,e,h'.shift _ (by omega) c hc (by omega) d]
    congr 2
    omega
  pos j g := by unfold OutsideFour.cat; rw [List.length_append]; have := h.pos j g; omega
  act U x u l := by
    have a := h'.act (h.act u l) (by rw [List.length_append]; omega)
    unfold OutsideFour.cat
    rwa [slot_add,List.append_assoc] at a
  infl x hx := (h.infl x hx).trans (h'.infl _ (hx.trans_le (h.infl x hx)))
  bound x c mc hx := by
    rw [← add_assoc]
    exact h'.bound _ _ ((le_max_right _ _).trans (mc.trans (le_self_add))) (h.bound x c ((le_max_left _ _).trans mc) hx)

/-- The closing row after a word. -/
def cap (T : ℕ → Pat) (j : ℕ) : Pat := T j ++ [nodeRow j (j + (T j).length)]

/-- The supremum of the iterates. -/
noncomputable def lim (F : O → O) (x : O) : O := ⨆ n : ℕ, F^[n] x

theorem cap_at (U : Pat) : U ++ cap T (slot U) = closeAt U (T (slot U)) := by
  unfold cap closeAt
  rw [slot_add,List.append_assoc]

theorem Law.repeat_step (s : Law T F m k) (l : 0 < U.length) (n : ℕ) :
    Product.sequence U (T (slot U)) (n+1) = Product.sequence U (T (slot U)) n ++ T (slot (Product.sequence U (T (slot U)) n)) := by
  have e := slot_gt l
  rw [sequence_step,sequence_slot,s.shift _ e _ e le_rfl]

theorem Law.iter_large (s : Law T F m k) (h : 1 < x) : ∀ n, 1 < F^[n] x
  | 0 => h
  | n+1 => by rw [Function.iterate_succ_apply']; exact (s.iter_large h n).trans_le (s.infl _ (s.iter_large h n))

theorem Law.iter_mono (s : Law T F m k) (h : 1 < x) : Monotone fun n => F^[n] x :=
  monotone_nat_of_le_succ fun n => by rw [Function.iterate_succ_apply']; exact s.infl _ (s.iter_large h n)

theorem Law.iter_bound (s : Law T F m k) (mc : m ≤ c) (h : x < ε_ c) : ∀ n : ℕ, F^[n] x < ε_ (c+k*(n:O))
  | 0 => by simpa using h
  | n+1 => by
    rw [Function.iterate_succ_apply',Nat.cast_succ,mul_add_one,← add_assoc]
    exact s.bound _ _ (mc.trans (le_self_add)) (s.iter_bound mc h n)

theorem Law.iterates (s : Law T F m k) (h : Block U x) (l : 0 < U.length) : ∀ n, Block (Product.sequence U (T (slot U)) n) (F^[n] x)
  | 0 => by rw [sequence_zero]; exact h
  | n+1 => by
    rw [s.repeat_step l n,Function.iterate_succ_apply']
    exact s.act (s.iterates h l n) (by simp only [Product.sequence,List.length_append]; omega)

/-- **The closing row after a word: the supremum of the iterates.** The word may stand after any nonempty block. -/
theorem Law.close (s : Law T F m k) (h : Block U x) (l : 0 < U.length) : Block (closeAt U (T (slot U))) (lim F x) := by
  have a := Block.close (s.act h l) (s.pos _ (slot_gt l)) (g:=fun n => F^[2^(n+1)] x) fun n => s.iterates h l _
  have e : (⨆ n : ℕ, F^[2^(n+1)] x) = lim F x := sup_sub (g:=fun n => F^[n] x) (s.iter_mono (h.large l)) (fun n => 2^(n+1))
    fun n => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
  rwa [e] at a

theorem Law.cap (s : Law T F m k) : Law (cap T) (lim F) m (k*ω+1) where
  shift j g c hc cj d := by
    have e := s.shift j g c hc cj d
    have len : (T (j+d)).length = (T j).length := by rw [← e,Above.lift_len]
    unfold OutsideFour.cap
    rw [len,lift_append,e]
    refine congrArg _ ?_
    rw [show j+d+(T j).length = j+(T j).length+d by omega]
    exact lift_node hc cj (by omega) d
  pos j _ := by unfold OutsideFour.cap; simp
  act U x u l := by rw [cap_at]; exact s.close u l
  infl x _ := Ordinal.le_iSup (fun n : ℕ => F^[n] x) 0
  bound x c mc h := by
    refine (Ordinal.iSup_le fun n => ((s.iter_bound mc h n).le.trans (eps_mono.monotone ?_))).trans_lt (eps_mono (b:=c+(k*ω+1)) (a:=c+k*ω) ?_)
    · exact add_le_add_right (mul_le_mul_right (natCast_lt_omega0 n).le k) c
    · rw [← add_assoc]; exact lt_add_one _

/-! ## Closing over the number of closings -/

theorem lift_node_low {c p q : ℕ} (hc : 4 < c) (hp : 0 < p) (cp : p < c) (pq : c ≤ q) (d : ℕ) :
    liftAt c d [nodeRow p q] = [nodeRow p (q+d)] := by
  have a := sh_low (d:=d) cp
  have b := sh_up (d:=d) (show c ≤ q from pq)
  have e := sh_up (d:=d) (show c ≤ q+1 by omega)
  have z := sh_low (d:=d) (show 0 < c by omega)
  have o := sh_low (d:=d) (show 1 < c by omega)
  have w := sh_low (d:=d) (show 2 < c by omega)
  unfold nodeRow
  rw [if_neg (show p ≠ 0 by omega),if_neg (show p ≠ 0 by omega)]
  simp only [liftAt,List.map_cons,List.map_nil,mapRow,a,b,e,z,o,w]
  rw [show q+1+d = q+d+1 by omega]

/-- A word, its closing row, and a closing row that repeats this closing row. -/
def lap (T : ℕ → Pat) (j : ℕ) : Pat := T j ++ [nodeRow j (j + (T j).length)] ++ [nodeRow (j + (T j).length) (j + (T j).length + 1)]

/-- The supremum over the number of closings. -/
noncomputable def Lim (F : O → O) (x : O) : O := ⨆ n : ℕ, (lim^[n] F) x

theorem cap_len (T : ℕ → Pat) (j n : ℕ) : ((cap^[n] T) j).length = (T j).length + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    unfold cap at ih ⊢
    rw [List.length_append,ih]; rfl

theorem lap_seq (l : 0 < U.length) (p : 0 < (T (slot U)).length) (n : ℕ) :
    Product.sequence (U ++ T (slot U)) [nodeRow (slot U) (slot U + (T (slot U)).length)] n = U ++ (cap^[n] T) (slot U) := by
  have g := slot_gt l
  induction n with
  | zero => rw [sequence_zero]; rfl
  | succ n ih =>
    rw [sequence_step,ih,Function.iterate_succ_apply',slot_add]
    have q := cap_len T (slot U) n
    generalize cap^[n] T = R at q ⊢
    unfold cap
    rw [List.append_assoc,q,lift_node_low (by omega) (by omega) (by omega) le_rfl,List.length_singleton]
    congr 4
    omega

noncomputable def kk (k : O) : ℕ → O
  | 0 => k
  | n+1 => kk k n * ω + 1

theorem Law.caps (s : Law T F m k) : ∀ n, Law (OutsideFour.cap^[n] T) (lim^[n] F) m (kk k n)
  | 0 => s
  | n+1 => by rw [Function.iterate_succ_apply',Function.iterate_succ_apply']; exact (s.caps n).cap

theorem kk_lt (k : O) : ∀ n, kk k n < ε_ (k+1)
  | 0 => lt_eps k
  | n+1 => by
    have p := isPrincipal_add_omega0_opow (ε_ (k+1))
    rw [omega0_opow_epsilon] at p
    exact p (eps_mul_lt (kk_lt k n) (omega0_lt_epsilon _)) (one_lt_omega0.trans (omega0_lt_epsilon _))

theorem le_lim (F : O → O) (x : O) : F x ≤ lim F x := Ordinal.le_iSup (fun n : ℕ => F^[n] x) 1

theorem lims_mono (F : O → O) (x : O) : Monotone fun n => (lim^[n] F) x :=
  monotone_nat_of_le_succ fun n => by rw [Function.iterate_succ_apply']; exact le_lim _ _

theorem Law.lap (s : Law T F m k) : Law (lap T) (Lim F) m (ε_ (k+1) + 1) where
  shift j g c hc cj d := by
    have e := s.shift j g c hc cj d
    have len : (T (j+d)).length = (T j).length := by rw [← e,Above.lift_len]
    unfold OutsideFour.lap
    rw [len,lift_append,lift_append,e,lift_node hc cj (by omega) d,lift_node hc (by omega) (by omega) d,
      show j+d+(T j).length = j+(T j).length+d by omega,show j+(T j).length+1+d = j+(T j).length+d+1 by omega]
  pos j _ := by unfold OutsideFour.lap; simp
  act U x u l := by
    have p := s.pos _ (slot_gt l)
    have a := Block.close (U:=U ++ T (slot U)) (V:=[nodeRow (slot U) (slot U + (T (slot U)).length)])
      (g:=fun n => (lim^[2^(n+1)] F) x) (a:=lim F x)
      (by rw [List.append_assoc]; exact s.cap.act u l) (by simp)
      (fun n => by rw [lap_seq l p]; exact (s.caps _).act u l)
    have e : (⨆ n : ℕ, (lim^[2^(n+1)] F) x) = Lim F x := sup_sub (lims_mono F x) (fun n => 2^(n+1))
      fun n => (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ n))
    rw [e] at a
    have r : closeAt (U ++ T (slot U)) [nodeRow (slot U) (slot U + (T (slot U)).length)] = U ++ OutsideFour.lap T (slot U) := by
      unfold closeAt OutsideFour.lap
      simp only [slot_add,List.append_assoc,List.length_append,List.length_singleton,← Nat.add_assoc]
    rwa [r] at a
  infl x h := (s.infl x h).trans (Ordinal.le_iSup (fun n : ℕ => (lim^[n] F) x) 0)
  bound x c mc h := by
    refine (Ordinal.iSup_le fun n => (((s.caps n).bound x c mc h).le.trans (eps_mono.monotone ?_))).trans_lt (eps_mono (b:=c+(ε_ (k+1)+1)) (a:=c+ε_ (k+1)) ?_)
    · exact add_le_add_right (kk_lt k n).le c
    · rw [← add_assoc]; exact lt_add_one _

/-! ## Values -/

theorem Law.lim_step (s : Law T F m k) (h : 1 < x) : lim F (F x) = lim F x := by
  refine le_antisymm (Ordinal.iSup_le fun n => ?_) (Ordinal.iSup_le fun n => ?_)
  · rw [← Function.iterate_succ_apply]
    exact Ordinal.le_iSup (fun n : ℕ => F^[n] x) (n+1)
  · refine (s.iter_mono h (Nat.le_succ n)).trans ?_
    change F^[n+1] x ≤ _
    rw [Function.iterate_succ_apply]
    exact Ordinal.le_iSup (fun n : ℕ => F^[n] (F x)) n

/-- If a word leads from every `ε_a` to `ε_(a+b)`, its closing row leads to `ε_(a+b·ω)`. -/
theorem lim_eps {b : O} (h : ∀ a, F (ε_ a) = ε_ (a+b)) (a : O) : lim F (ε_ a) = ε_ (a+b*ω) := by
  have e : ∀ n : ℕ, F^[n] (ε_ a) = ε_ (a+b*(n:O)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply',ih,h,Nat.cast_succ,mul_add_one,add_assoc]
  unfold lim
  rw [iSup_congr e,← epsilon_jump.normal.map_iSup bddAbove_of_small,← Ordinal.add_iSup,← Ordinal.mul_iSup,iSup_natCast]

/-- The self-power, as a function on ranks. -/
noncomputable def sp (x : O) : O := x^x

theorem lim_self (h : ω ≤ x) : lim sp x = endHeight x := diagonal_end h

/-- **n+1 closings of the self-power**: from `ε_a` to `ε_(a+ω^n)`. -/
theorem self_caps (n : ℕ) (a : O) : (lim^[n+1] sp) (ε_ a) = ε_ (a+(ω:O)^(n:O)) := by
  induction n generalizing a with
  | zero =>
    change lim sp (ε_ a) = _
    rw [lim_self (omega0_lt_epsilon a).le,end_epsilon]; simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',lim_eps ih,Nat.cast_succ,← opow_add_one]

theorem law_self : Law (fun j => [BOGainMultiplication.stub j]) sp 0 0 := Law.stub

theorem end_omega : endHeight (ω:O) = ε_ 0 := by
  rw [end_spec le_rfl]
  exact le_antisymm (nfp_le_fp (isNormal_opow one_lt_omega0).monotone (Order.succ_le_iff.mpr (omega0_lt_epsilon 0)) (omega0_opow_epsilon 0).le)
    (epsilon_zero_le_of_omega0_opow_le (nfp_fp (isNormal_opow one_lt_omega0) _).le)

/-- After a block of rank ω: n+2 closings give `ε_(ω^(n+1))`. -/
theorem self_caps_omega (n : ℕ) : (lim^[n+2] sp) ω = ε_ ((ω:O)^((n+1:ℕ):O)) := by
  induction n with
  | zero =>
    have s := law_self.caps 1
    change lim (lim sp) ω = _
    rw [← Law.lim_step (F:=lim sp) s one_lt_omega0,lim_self le_rfl,end_omega]
    exact (lim_eps (self_caps 0) 0).trans (by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply',← (law_self.caps (n+2)).lim_step one_lt_omega0,ih,lim_eps (self_caps (n+1))]
    congr 1
    rw [← opow_add_one,← Nat.cast_succ]
    exact add_of_omega0_opow_le ((opow_lt_opow_iff_right one_lt_omega0).mpr (by exact_mod_cast Nat.lt_succ_self _)) le_rfl

/-- **The second closing after a block of rank ω: `ε_(ω^ω)`.** -/
theorem self_lap_omega : Lim sp ω = ε_ ((ω:O)^(ω:O)) := by
  have e : Lim sp ω = ⨆ n : ℕ, ε_ ((ω:O)^((n+1:ℕ):O)) := by
    unfold Lim
    rw [← sup_sub (lims_mono sp ω) (fun n => n+2) (fun n => by omega)]
    exact iSup_congr self_caps_omega
  have i : (⨆ n : ℕ, ((n+1:ℕ):O)) = ω := by
    rw [sup_sub (g:=fun n : ℕ => (n:O)) (fun a b h => Nat.cast_le.mpr h) (fun n => n+1) (fun n => by omega),iSup_natCast]
  rw [e,← epsilon_jump.normal.map_iSup bddAbove_of_small,← (isNormal_opow one_lt_omega0).map_iSup bddAbove_of_small,i]

/-! ## The class -/

inductive Obj | bl (U : Pat) | wo (T : ℕ → Pat)
open Obj

/-- Rule 5 leads from the tape over `U` to the tape over `W`; with the side conditions of `block_back`. -/
structure Back (U W : Pat) : Prop where
  linked : Linked U
  valid : Valid (stem++U)
  stable : Stable (stem++U)
  isM : Raw.case (stem++U) = .M
  step : M (stem++U) = some (stem++W)

/-- **Blocks and words over the blocks of `L`.** -/
inductive In (L : Pat → Prop) : Obj → Prop
  | leaf {U : Pat} (h : L U) : In L (bl U)
  | app {U : Pat} {T : ℕ → Pat} (u : In L (bl U)) (t : In L (wo T)) (l : 0 < U.length) : In L (bl (U ++ T (slot U)))
  | back {U W : Pat} (s : Back U W) (w : In L (bl W)) : In L (bl U)
  | self : In L (wo fun j => [BOGainMultiplication.stub j])
  | mul {V : Pat} (v : In L (bl V)) (l : 0 < V.length) : In L (wo fun j => relabel 0 (j-4) V)
  | pow {V : Pat} (v : In L (bl V)) (l : 0 < V.length) : In L (wo fun j => relabel 1 (j-4) V)
  | cat {T T' : ℕ → Pat} (t : In L (wo T)) (t' : In L (wo T')) : In L (wo (cat T T'))
  | cap {T : ℕ → Pat} (t : In L (wo T)) : In L (wo (cap T))
  | lap {T : ℕ → Pat} (t : In L (wo T)) : In L (wo (lap T))

def Good : Obj → Prop
  | bl U => ∃ x, Block U x ∧ x < height εF
  | wo T => ∃ F m k, Law T F m k ∧ m < height εF ∧ k < height εF

theorem omega_low : (ω:O) < height εF :=
  (omega0_lt_epsilon 0).trans (Wide.height_index (zero_lt_one.trans one_low))

theorem Law.low (s : Law T F m k) (hm : m < height εF) (hk : k < height εF) (h : x < height εF) : F x < height εF := by
  refine (s.bound x (max m (x+1)) (le_max_left _ _) ((lt_eps x).trans_le (eps_mono.monotone (le_max_right _ _)))).trans ?_
  exact Wide.height_index (height_add (max_lt hm (height_add h one_low)) hk)

/-- **Every block of the class is a block with a rank below the height, and every word has a rank function.** -/
theorem In.good (ok : ∀ U, L U → ∃ x, Block U x ∧ x < height εF) {o : Obj} (h : In L o) : Good o := by
  have z : (0:O) < height εF := zero_lt_one.trans one_low
  induction h with
  | leaf h => exact ok _ h
  | app _ _ l u t =>
    obtain ⟨x,b,lx⟩ := u
    obtain ⟨F,m,k,s,hm,hk⟩ := t
    exact ⟨F x,s.act b l,s.low hm hk lx⟩
  | back s _ w =>
    obtain ⟨x,b,lx⟩ := w
    exact ⟨x,Count.block_back s.linked s.valid s.stable s.isM s.step b,lx⟩
  | self => exact ⟨_,_,_,Law.stub,z,z⟩
  | mul _ l v =>
    obtain ⟨y,b,ly⟩ := v
    exact ⟨_,_,_,Law.mul b l,height_add ly one_low,z⟩
  | pow _ l v =>
    obtain ⟨y,b,ly⟩ := v
    exact ⟨_,_,_,Law.pow b l,height_add ly one_low,z⟩
  | cat _ _ t t' =>
    obtain ⟨F,m,k,s,hm,hk⟩ := t
    obtain ⟨F',m',k',s',hm',hk'⟩ := t'
    exact ⟨_,_,_,s.cat s',max_lt hm hm',height_add hk hk'⟩
  | cap _ t =>
    obtain ⟨F,m,k,s,hm,hk⟩ := t
    exact ⟨_,_,_,s.cap,hm,height_add (height_mul hk omega_low) one_low⟩
  | lap _ t =>
    obtain ⟨F,m,k,s,hm,hk⟩ := t
    exact ⟨_,_,_,s.lap,hm,height_add (Wide.height_index (height_add hk one_low)) one_low⟩

theorem In.low (ok : ∀ U, L U → ∃ x, Block U x ∧ x < height εF) (h : In L (bl U)) : ∃ x, Block U x ∧ x < height εF := h.good ok

/-- The operations of the old class are among them. -/
theorem of_blkG (h : BlkG L U) (e : 0 < U.length) : In L (bl U) := by
  induction h with
  | leaf h => exact .leaf h
  | @mul U V _ _ u v =>
    rcases Nat.eq_zero_or_pos U.length with a|a
    · obtain rfl := List.length_eq_zero_iff.mp a
      rcases Nat.eq_zero_or_pos V.length with b|b
      · obtain rfl := List.length_eq_zero_iff.mp b
        simp [product,liftAt] at e
      · rw [product_nil]; exact v b
    · rcases Nat.eq_zero_or_pos V.length with b|b
      · obtain rfl := List.length_eq_zero_iff.mp b
        have q : product U [] = U := by simp [product,liftAt]
        rw [q]; exact u a
      · have q := In.app (u a) (.mul (v b) b) a
        rwa [show U ++ relabel 0 (slot U-4) V = product U V by rw [← layer_mul,layer,slot_eq]; congr 2; omega] at q
  | @pow U V _ _ l u v =>
    have a := List.length_pos_iff.mpr l
    rcases Nat.eq_zero_or_pos V.length with b|b
    · obtain rfl := List.length_eq_zero_iff.mp b
      have q : layer 1 U [] = U := by simp [layer,relabel]
      rw [q]; exact u a
    · have q := In.app (u a) (.pow (v b) b) a
      rwa [show U ++ relabel 1 (slot U-4) V = layer 1 U V by rw [layer,slot_eq]; congr 2; omega] at q
  | @self U _ l u =>
    have a := List.length_pos_iff.mpr l
    exact In.app (T:=fun j => [BOGainMultiplication.stub j]) (u a) .self a

/-! ## Two tapes with seven rows -/

def oneRow : Pat := [([0,1,2,3,4,5],3)]
theorem one_block : Block oneRow (ω:O) := by
  have h := Count.rank_run (U:=oneRow) (t:=.pw .z .z) (by decide +kernel)
  have e : (Wide.Tm.pw .z .z).val = 1 := by simp only [Wide.Tm.val,opow_zero,add_zero]
  rwa [e,opow_one] at h

/-- `S (0,1,2,3,4,5)/3 (3,4,5,6)/1 (0,1,2,5,6,7)/3 (0,1,2,5,7,8)/3`. -/
def twiceT : Pat := stem ++ oneRow ++ [([3,4,5,6],1),([0,1,2,5,6,7],3),([0,1,2,5,7,8],3)]
/-- The same with the last row `(0,1,2,6,7,8)/3`. -/
def lapT : Pat := stem ++ oneRow ++ [([3,4,5,6],1),([0,1,2,5,6,7],3),([0,1,2,6,7,8],3)]

theorem twice_block : Block (twiceT.drop 3) (ε_ (ω:O)) := by
  have h := (law_self.caps 2).act one_block (by decide)
  rw [self_caps_omega 0,show ε_ ((ω:O)^((0+1:ℕ):O)) = ε_ (ω:O) by simp] at h
  exact h
theorem lap_block : Block (lapT.drop 3) (ε_ ((ω:O)^(ω:O))) := by
  have h := law_self.lap.act one_block (by decide)
  rwa [self_lap_omega] at h

/-- **Seven rows, rank `ε_ω`, outside `OrdA`.** -/
theorem twiceT_spec : twiceT.length = 7 ∧ Valid twiceT ∧ Stable twiceT ∧ HasRankRaw twiceT (ε_ (ω:O)) ∧ ¬ Wide.OrdA twiceT :=
  ⟨rfl,twice_block.root.valid,twice_block.root.stable,twice_block.rank,Count.inA_none (k:=8) (by decide +kernel)⟩
/-- **Seven rows, rank `ε_(ω^ω)`, outside `OrdA`.** -/
theorem lapT_spec : lapT.length = 7 ∧ Valid lapT ∧ Stable lapT ∧ HasRankRaw lapT (ε_ ((ω:O)^(ω:O))) ∧ ¬ Wide.OrdA lapT :=
  ⟨rfl,lap_block.root.valid,lap_block.root.stable,lap_block.rank,Count.inA_none (k:=8) (by decide +kernel)⟩

/-! ## The class of tapes -/
open RawFrozenSuffixCopy RawIsolatedProduct

/-- The blocks: words after blocks of `OrdA`, again and again. -/
abbrev BlkE (U : Pat) : Prop := In Wide.BlkA (bl U)
theorem BlkE.low (h : BlkE U) : ∃ x, Block U x ∧ x < height εF := In.low (fun _ h => Wide.BlkA.block h) h

/-- **`OrdA` with these blocks.** -/
abbrev OrdE (P : Pat) : Prop := JointInput (fun P => WideK P ∨ ∃ U, P = stem++U ∧ BlkE U) P

theorem toE {P : Pat} (h : Wide.OrdA P) : OrdE P := h.mono fun _ h => h.imp id fun ⟨U,e,b⟩ => ⟨U,e,.leaf b⟩
theorem BlkE.ordE (h : BlkE U) : OrdE (stem++U) := .extra h.low.choose_spec.1.root.valid (.inr ⟨U,rfl,h⟩)

/-- **Every tape of the class has a rank below the height.** -/
theorem OrdE.low {P : Pat} (h : OrdE P) : Joint.Low P := by
  induction h with
  | mixed r => exact OrdK.low (.mixed r)
  | path r => exact OrdK.low (.path r)
  | pure v q => exact OrdK.low (.pure v q)
  | block p => exact OrdK.low (.block p)
  | extra v k =>
    rcases k with k|⟨U,rfl,h⟩
    · exact OrdK.low (.extra v k)
    · obtain ⟨x,b,l⟩ := BlkE.low h
      exact ⟨x,b.rank,l⟩
  | add hu hv s d iu iv =>
    obtain ⟨x,rx,lx⟩ := iu
    obtain ⟨y,ry,ly⟩ := iv
    exact ⟨_,add_isolated hu.valid s hv.valid d rx ry,height_add lx ly⟩
  | times u s d l iu =>
    obtain ⟨x,rx,lx⟩ := iu
    exact ⟨_,omega_pointer_rank l u.valid s d rx,height_times lx⟩
  | back q v w iq =>
    obtain ⟨x,rx,lx⟩ := iq
    refine ⟨_,unary_rank w rx,?_⟩
    split
    · exact height_add lx one_low
    · exact lx

theorem one_in : BlkE oneRow := .leaf (.leaf (.inr (Count.wide_run (by decide +kernel))))
theorem core_in : BlkE Count.coreU := .leaf (.leaf (.inr Count.coreU_wide))
theorem cube_in : BlkE Count.cubeU :=
  .back (W:=[([0,1,2,3,4,5],3),([0,1,2,3,5,6],3),([0,1,2,3,6,7],3)])
    ⟨fun r m => (formOK_iff).mp (List.all_eq_true.mp (by decide : Count.cubeU.all formOK = true) r m),
      valid_iff_syntax.mpr (by decide),stable_of_local (by decide),by decide,by decide⟩
    (.leaf (.leaf (.inr (Count.wide_run (by decide +kernel)))))
/-- The ε-jump is the closing row after the self-power. -/
theorem jump_in (h : BlkE U) (l : 0 < U.length) : BlkE (Product.advance U) := by
  have := In.app h (.cap .self) l
  rwa [cap_at] at this

/-- **The known tapes outside `OrdA` with five or more entries in some row before the last are inside:**
7 rows (three), 8 rows, 11 rows, 13 rows. -/
theorem known_in : OrdE Count.sevenT ∧ OrdE twiceT ∧ OrdE lapT ∧ OrdE Count.eightT ∧ OrdE (Count.farQ.take 11) ∧ OrdE Count.farQ := by
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (BlkE.ordE (.app cube_in .self (by decide)) :)
  · exact (BlkE.ordE (.app one_in (.cap (.cap .self)) (by decide)) :)
  · exact (BlkE.ordE (.app one_in (.lap .self) (by decide)) :)
  · exact (BlkE.ordE (jump_in cube_in (by decide)) :)
  · exact (BlkE.ordE (jump_in core_in (by decide)) :)
  · exact (BlkE.ordE (jump_in (jump_in core_in (by decide)) (by decide)) :)

/-- **The class is larger than `OrdA`, with the same ranks.** -/
theorem ordE_ranks {x : O} : (∃ P, OrdE P ∧ HasRankRaw P x) ↔ x < height εF := by
  constructor
  · rintro ⟨P,h,r⟩
    obtain ⟨y,s,l⟩ := OrdE.low h
    exact hasRankRaw_unique s r ▸ l
  · intro l
    obtain ⟨P,h,r⟩ := Wide.ordA_ranks.mpr l
    exact ⟨P,toE h,r⟩

end OutsideFour
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OutsideFour.In.low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OutsideFour.known_in
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OutsideFour.twiceT_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OutsideFour.lapT_spec
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.OutsideFour.ordE_ranks
