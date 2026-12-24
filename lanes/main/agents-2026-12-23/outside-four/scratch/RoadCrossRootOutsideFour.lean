import LogicUnity.CrossRepo.RoadCrossRootSevenRows
/-!
# CROSS-ROOT: words of steps after any block, and their closing rows

A *step* `T` appends to a block `U` the rows `T (slot U)`. Basic steps: `x ↦ x^x` (one row), `x ↦ x·y` and `x ↦ x^y` with a block of rank `y`.
A *word* is built from steps by `cat` (one after the other) and `cap` (the closing row after a word: the supremum of its iterates).
`In L`: the blocks and words over the blocks of `L`; a word may stand after any nonempty block; and backwards over a call by rule 5.

* **`Law.cap`**: the closing row after a word with rank function `F` has the rank function `x ↦ sup_n F^n(x)`.
* **`In.low`**: every such `U` is a block with a rank below the height, if those of `L` are.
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

theorem In.low (ok : ∀ U, L U → ∃ x, Block U x ∧ x < height εF) (h : In L (bl U)) : ∃ x, Block U x ∧ x < height εF := h.good ok

/-- The operations of the old class are among them. -/
theorem of_blkG (h : BlkG L U) (n : ¬ L []) (e : 0 < U.length) : In L (bl U) := by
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

end OutsideFour
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
