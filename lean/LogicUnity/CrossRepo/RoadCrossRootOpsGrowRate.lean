import LogicUnity.CrossRepo.RoadCrossRootOpsGrowValue

/-!
# CROSS-ROOT: how fast the number of names with `k` rows grows

* Below `ε₀`: **`le_e0`**: `numU ε₀ (n+2) ≤ 2·5^n`; **`ge_e0`**: `2^k ≤ (numU ε₀ k)^12` for `k ≥ 6`.
* Below `ε_(ω^ω)`: **`le_ew`**: `numU (ε_(ω^ω)) (n+2) ≤ 2·6^n`; `ge_ew`: the same lower bound.
* At all ranks: **`numC_low`**: `k^k ≤ (numC k)^2604` for `k ≥ 217·868²`; **`numC_high`**: `numC k ≤ k^(2k)`. So the logarithm of `numC k` has the order `k·log k`.
* `tapC k`: the number of all tapes of the chain cones with `k` rows. **`numC_early`**: `numC k` is the number of those that are proper prefixes of tapes of the chain cones. `numC_le_tapC`, **`tapC_high`**: `numC k ≤ tapC k ≤ k^(2k)`. `tapC_five`: `numC 5 < tapC 5`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open Tm Bags
variable {c x y θ : O} {n k i j d m K w : ℕ} {t s r e : Tm} {f g : NONote}

/-! ## A recursive inequality -/

/-- Sums of a product of two sequences. -/
theorem conv_le {h u v : ℕ → ℚ} (u0 : ∀ i, 0 ≤ u i) (v0 : ∀ i, 0 ≤ v i) (n : ℕ) (H : ∀ i, 1 ≤ i → i ≤ n → h i ≤ ∑ d ∈ Finset.Icc 1 i, u d*v (i-d)) :
    ∑ i ∈ Finset.Icc 1 n, h i ≤ (∑ d ∈ Finset.Icc 1 n, u d)*∑ j ∈ Finset.range n, v j := by
  calc ∑ i ∈ Finset.Icc 1 n, h i ≤ ∑ i ∈ Finset.Icc 1 n, ∑ d ∈ Finset.Icc 1 i, u d*v (i-d) := Finset.sum_le_sum fun i m => H i (Finset.mem_Icc.mp m).1 (Finset.mem_Icc.mp m).2
    _ = ∑ d ∈ Finset.Icc 1 n, ∑ i ∈ Finset.Icc d n, u d*v (i-d) := by
      refine Finset.sum_comm' fun i d => ?_
      simp only [Finset.mem_Icc]; omega
    _ ≤ ∑ d ∈ Finset.Icc 1 n, u d*∑ j ∈ Finset.range n, v j := by
      refine Finset.sum_le_sum fun d m => ?_
      have m := Finset.mem_Icc.mp m
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (u0 d)
      rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range]
      refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega : n+1-d ≤ n)) fun j _ _ => v0 _).trans' (le_of_eq ?_)
      exact Finset.sum_congr rfl fun j _ => by rw [Nat.add_sub_cancel_left]
    _ = _ := by rw [Finset.sum_mul]

/-- **From the recursion to an exponential bound**: `x = 1/B`, and the cells satisfy `Σ W(w)·x^w ≤ 1/4`. -/
theorem rate {a l b W : ℕ → ℕ} {B : ℕ} (B5 : 5 ≤ B) (a0 : a 0 = 1) (b0 : b 0 = 1)
    (ha : ∀ n, 1 ≤ n → a n ≤ ∑ d ∈ Finset.Icc 1 n, l d*a (n-d)) (hl : ∀ n, 1 ≤ n → l n ≤ ∑ w ∈ Finset.Icc 1 n, W w*a (n-w))
    (hb : ∀ n, 1 ≤ n → b n ≤ ∑ d ∈ Finset.Icc 1 n, a (d-1)*b (n-d)) (hW : ∀ n, ∑ w ∈ Finset.Icc 1 n, (W w:ℚ)*(1/B)^w ≤ 1/4) (n : ℕ) : b n ≤ 2*B^n := by
  set x : ℚ := 1/B with hx
  have Bp : (0:ℚ) < B := by exact_mod_cast (by omega : 0 < B)
  have x0 : 0 < x := by positivity
  have x5 : x ≤ 1/5 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast B5)
  have split : ∀ (u v : ℕ → ℕ) (n d : ℕ), d ≤ n → ((u d*v (n-d) : ℕ):ℚ)*x^n = (u d*x^d)*(v (n-d)*x^(n-d)) := fun u v n d h => by
    push_cast; rw [show x^n = x^d*x^(n-d) by rw [← pow_add]; congr 1; omega]; ring
  have cast : ∀ (h u v : ℕ → ℕ), (∀ n, 1 ≤ n → h n ≤ ∑ d ∈ Finset.Icc 1 n, u d*v (n-d)) → ∀ n, 1 ≤ n → (h n:ℚ)*x^n ≤ ∑ d ∈ Finset.Icc 1 n, (u d*x^d)*(v (n-d)*x^(n-d)) := by
    intro h u v H n p
    calc (h n:ℚ)*x^n ≤ ((∑ d ∈ Finset.Icc 1 n, u d*v (n-d) : ℕ):ℚ)*x^n := mul_le_mul_of_nonneg_right (by exact_mod_cast H n p) (by positivity)
      _ = _ := by
        rw [Nat.cast_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl fun d m => split u v n d (Finset.mem_Icc.mp m).2
  have nn : ∀ (u : ℕ → ℕ) i, 0 ≤ (u i:ℚ)*x^i := fun u i => by positivity
  have top : ∀ (u : ℕ → ℕ) n, u 0 = 1 → ∑ i ∈ Finset.range (n+1), (u i:ℚ)*x^i = 1+∑ i ∈ Finset.Icc 1 n, (u i:ℚ)*x^i := fun u n h => by
    rw [Finset.sum_range_succ',h,← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel,add_comm]
    simp only [Nat.cast_one,pow_zero,mul_one]
    congr 1; exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm 1 i]
  have pos : ∀ (u : ℕ → ℕ) n, 0 ≤ ∑ i ∈ Finset.range n, (u i:ℚ)*x^i := fun u n => Finset.sum_nonneg fun i _ => nn u i
  have A : ∀ n, ∑ i ∈ Finset.range (n+1), (a i:ℚ)*x^i ≤ 2 := by
    intro n
    induction n with
    | zero => rw [top a 0 a0]; norm_num
    | succ n ih =>
      have z := conv_le (h:=fun i => (l i:ℚ)*x^i) (u:=fun i => (W i:ℚ)*x^i) (v:=fun i => (a i:ℚ)*x^i) (nn W) (nn a) (n+1) fun i p _ => cast l W a hl i p
      have y := conv_le (h:=fun i => (a i:ℚ)*x^i) (u:=fun i => (l i:ℚ)*x^i) (v:=fun i => (a i:ℚ)*x^i) (nn l) (nn a) (n+1) fun i p _ => cast a l a ha i p
      have w := hW (n+1)
      have p := pos a (n+1)
      rw [top a (n+1) a0]
      have z1 : ∑ i ∈ Finset.Icc 1 (n+1), (l i:ℚ)*x^i ≤ 1/2 := z.trans (by nlinarith)
      nlinarith
  have F : ∀ n, ∑ i ∈ Finset.range (n+1), (b i:ℚ)*x^i ≤ 2 := by
    intro n
    induction n with
    | zero => rw [top b 0 b0]; norm_num
    | succ n ih =>
      have y := conv_le (h:=fun i => (b i:ℚ)*x^i) (u:=fun i => (a (i-1):ℚ)*x^i) (v:=fun i => (b i:ℚ)*x^i) (nn fun i => a (i-1)) (nn b) (n+1) fun i p _ => cast b (fun i => a (i-1)) b hb i p
      have q : ∑ d ∈ Finset.Icc 1 (n+1), (a (d-1):ℚ)*x^d = x*∑ i ∈ Finset.range (n+1), (a i:ℚ)*x^i := by
        rw [← Finset.Ico_add_one_right_eq_Icc,Finset.sum_Ico_eq_sum_range,Nat.add_sub_cancel,Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [Nat.add_sub_cancel_left]; ring
      rw [q] at y
      have p := pos b (n+1); have p' := pos a (n+1); have r := A n
      rw [top b (n+1) b0]
      have z1 : x*∑ i ∈ Finset.range (n+1), (a i:ℚ)*x^i ≤ 2/5 := by nlinarith
      nlinarith
  have one : (b n:ℚ)*x^n ≤ 2 := (Finset.single_le_sum (f:=fun i => (b i:ℚ)*x^i) (fun i _ => nn b i) (Finset.self_mem_range_succ n)).trans (F n)
  rw [hx,one_div,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity)] at one
  exact_mod_cast one

/-! ## Upper bounds -/

theorem lN_le (hθ : θ ≤ powerLimit) {W : ℕ → ℕ} (fin : ∀ w, {c : Cell | pos c < θ ∧ cW c = w}.Finite) (hW : ∀ w, {c : Cell | pos c < θ ∧ cW c = w}.ncard ≤ W w) (n : ℕ) :
    lN θ n ≤ ∑ w ∈ Finset.Icc 1 n, W w*aN θ (n-w) := by
  have cov : {e | e ∈ BelowT θ ∧ LT e = n} ⊆ ⋃ w ∈ Finset.Icc 1 n, ⋃ c ∈ (fin w).toFinset, {e | Nf e ∧ InCell c e ∧ LT e = n} := by
    rintro e ⟨⟨h,l⟩,q⟩
    obtain ⟨c,i⟩ := cell_ex h
    have := LT_ge h i; have := cW_pos c
    simp only [Set.mem_iUnion]
    exact ⟨cW c,Finset.mem_Icc.mpr ⟨by omega,by omega⟩,c,(Set.Finite.mem_toFinset _).mpr ⟨i.1.trans_lt l,rfl⟩,h,i,q⟩
  have fc : ∀ c : Cell, pos c < θ → {e | Nf e ∧ InCell c e ∧ LT e = n}.Finite := fun c l =>
    (lN_fin (cell_low c (l.trans_le hθ)).le n).subset fun e h => ⟨⟨h.1,h.2.1.2⟩,h.2.2⟩
  refine (Set.ncard_le_ncard cov (Set.Finite.biUnion (Finset.finite_toSet _) fun w _ => Set.Finite.biUnion (Finset.finite_toSet _) fun c m => fc c ((Set.Finite.mem_toFinset _).mp m).1)).trans ?_
  refine (ncard_cover _ _).trans (Finset.sum_le_sum fun w hw => (ncard_cover _ _).trans ?_)
  have one : ∀ c ∈ (fin w).toFinset, {e | Nf e ∧ InCell c e ∧ LT e = n}.ncard ≤ aN θ (n-w) := by
    intro c m
    obtain ⟨l,rfl⟩ := (Set.Finite.mem_toFinset _).mp m
    rw [cell_count,aN]
    have up : (ω:O)^θ ≤ powerLimit := (opow_le_opow_right omega0_pos hθ).trans_eq (eps_fix _)
    refine Set.ncard_le_ncard (fun s h => ⟨⟨h.1.1,h.1.2.trans ((opow_lt_opow_iff_right one_lt_omega0).mpr l)⟩,?_⟩) ((aT_fin _).subset fun s h => ⟨⟨h.1.1,h.1.2.trans_le up⟩,h.2⟩)
    have := h.2; omega
  refine (Finset.sum_le_card_nsmul _ _ _ one).trans ?_
  rw [_root_.smul_eq_mul,← Set.ncard_eq_toFinset_card _ (fin w)]
  exact Nat.mul_le_mul_right _ (hW w)

theorem numU_le (hθ : θ ≤ powerLimit) (hf : (ω:O)^θ = θ) {W : ℕ → ℕ} {B : ℕ} (B5 : 5 ≤ B) (fin : ∀ w, {c : Cell | pos c < θ ∧ cW c = w}.Finite)
    (hW : ∀ w, {c : Cell | pos c < θ ∧ cW c = w}.ncard ≤ W w) (sum : ∀ n, ∑ w ∈ Finset.Icc 1 n, (W w:ℚ)*(1/B)^w ≤ 1/4) (n : ℕ) : numU θ (n+2) ≤ 2*B^n := by
  refine rate (a:=aN θ) (l:=lN θ) (b:=fun n => numU θ (n+2)) B5 ?_ ?_ ?_ (fun n _ => lN_le hθ fin hW n) ?_ sum n
  · rw [aN_bag,bagN_zero (LT_fine hθ)]
  · rw [numU_bag hθ hf,bagN_zero (aT_fine hθ)]
  · intro n p
    simp only [aN_bag]; exact bag_le (LT_fine hθ) p
  · intro n p
    rw [numU_bag hθ hf]
    refine (bag_le (aT_fine hθ) p).trans (Finset.sum_le_sum fun d hd => le_of_eq ?_)
    have := Finset.mem_Icc.mp hd
    rw [numU_bag hθ hf,← kind_a hf,Nat.sub_add_cancel this.1]

/-- **Below `ε₀`: at most `2·5^n` names with `n+2` rows.** -/
theorem le_e0 (n : ℕ) : numU ε₀ (n+2) ≤ 2*5^n := by
  have sub : ∀ w, {c : Cell | pos c < ε₀ ∧ cW c = w} ⊆ {((none,w-1) : Cell)} := by
    rintro w ⟨g,i⟩ ⟨l,e⟩
    cases g with
    | none => rw [cW_eq] at e; have : (bot none).length = 1 := rfl; exact Set.mem_singleton_iff.mpr (by congr 1; omega)
    | some f => exact absurd ((base_step.normal.strictMono.monotone zero_le).trans (pos_some f i).1) (not_le.mpr l)
  refine numU_le (W:=fun _ => 1) (base_step.normal.strictMono.monotone zero_le) (eps_fix 0) le_rfl (fun w => (Set.finite_singleton _).subset (sub w))
    (fun w => (Set.ncard_le_ncard (sub w) (Set.finite_singleton _)).trans_eq (Set.ncard_singleton _)) (fun n => ?_) n
  have : ∀ n, ∑ w ∈ Finset.Icc 1 n, ((1:ℕ):ℚ)*(1/(5:ℕ))^w = 1/4-(1/4)*(1/5)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih => rw [Finset.sum_Icc_succ_top (by omega),ih]; push_cast; ring
  rw [this]; have : (0:ℚ) < (1/5)^n := by positivity
  linarith

/-- Indices below `ω^ω` of weight `j`. -/
def IxW (j : ℕ) : Set NONote := {f | f.repr < (ω:O)^(ω:O) ∧ wI f.1 = j}
/-- The index `ω^i`. -/
def ixO (i : ℕ) : NONote := ⟨.oadd (ONote.ofNat i) 1 0,by haveI := ONote.nf_ofNat i; exact ONote.NF.oadd_zero _ _⟩
theorem ixO_repr (i : ℕ) : (ixO i).repr = ω^(i:O) := by
  change (ONote.oadd (ONote.ofNat i) 1 0).repr = _
  simp [ONote.repr]
theorem ixW_cover (j : ℕ) (p : 1 ≤ j) : ∃ G : ℕ → NONote → NONote, IxW j ⊆ ⋃ i ∈ Finset.range (j-1), G i '' IxW (j-1-1-i) := by
  refine ⟨fun i f => ixO i+f,?_⟩
  rintro ⟨o,no⟩ ⟨l,e⟩
  cases o with
  | zero => simp [wI] at e; omega
  | oadd e' q a =>
    have ei := (opow_lt_opow_iff_right one_lt_omega0).mp ((ONote.omega0_le_oadd e' q a).trans_lt l)
    obtain ⟨i,hi⟩ := natOf_total no.fst ei
    have ke := natOf_repr hi
    dsimp only at e
    rw [wI,hi] at e
    change (q:ℕ)*(i+2)+wI a = j at e
    have qp := q.pos
    have la : a.repr < (ω:O)^(ω:O) := lt_of_le_of_lt (show a.repr ≤ ω^e'.repr*(q:ℕ)+a.repr from le_add_self) l
    simp only [Set.mem_iUnion,Finset.mem_range,Set.mem_image]
    have q1 := Nat.mul_le_mul_right (i+2) qp
    refine ⟨i,by omega,?_⟩
    have fin : ∀ f' : NONote, (ω:O)^(i:O)+f'.repr = (ONote.oadd e' q a).repr → ixO i+f' = ⟨_,no⟩ := by
      intro f' h
      exact repr_inj' (by rw [NONote.repr_add,ixO_repr]; exact h)
    rcases Nat.lt_or_ge 1 (q:ℕ) with c|c
    · obtain ⟨q',hq⟩ : ∃ q' : ℕ+, (q:ℕ) = q'+1 := ⟨⟨q-1,by omega⟩,by simp; omega⟩
      have nf : (ONote.oadd e' q' a).NF := ONote.NF.oadd no.fst _ no.snd'
      refine ⟨⟨_,nf⟩,⟨?_,?_⟩,fin _ ?_⟩
      · refine lt_of_le_of_lt ?_ l
        show (ONote.oadd _ _ _).repr ≤ (ONote.oadd _ _ _).repr
        rw [ONote.repr,ONote.repr]
        exact add_le_add_left (mul_le_mul_right (by exact_mod_cast (by omega : (q':ℕ) ≤ q)) _) _
      · dsimp only; rw [wI,hi]; show (q':ℕ)*(i+2)+wI a = _
        rw [hq,Nat.add_mul] at e; omega
      · show ω^(i:O)+(ONote.oadd _ _ _).repr = _
        rw [ONote.repr,ONote.repr,ke,← add_assoc]
        congr 1
        rw [hq,Nat.add_comm (q':ℕ) 1,Nat.cast_add,Nat.cast_one,mul_add,mul_one]
    · have q1' : (q:ℕ) = 1 := by omega
      refine ⟨⟨a,no.snd⟩,⟨la,?_⟩,fin _ ?_⟩
      · dsimp only; rw [q1'] at e; omega
      · show ω^(i:O)+a.repr = _
        rw [ONote.repr,ke,q1']; simp
theorem ixW_fin (j : ℕ) : (IxW j).Finite ∧ (IxW j).ncard ≤ 2^j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl|p
    · have : IxW 0 ⊆ {⟨0,.zero⟩} := by
        rintro ⟨o,no⟩ ⟨_,e⟩
        cases o with
        | zero => rfl
        | oadd e' q a =>
          dsimp only at e; rw [wI] at e
          have := Nat.mul_pos q.pos (show 0 < (natOf e').getD 0+2 by omega); omega
      exact ⟨(Set.finite_singleton _).subset this,(Set.ncard_le_ncard this (Set.finite_singleton _)).trans (by simp)⟩
    · obtain ⟨G,cov⟩ := ixW_cover j p
      have fin : ∀ i ∈ Finset.range (j-1), (G i '' IxW (j-1-1-i)).Finite := fun i m => (ih _ (by have := Finset.mem_range.mp m; omega)).1.image _
      have F := Set.Finite.biUnion (Finset.finite_toSet (Finset.range (j-1))) fin
      refine ⟨F.subset cov,(Set.ncard_le_ncard cov F).trans ((ncard_cover _ _).trans ?_)⟩
      calc ∑ i ∈ Finset.range (j-1), (G i '' IxW (j-1-1-i)).ncard ≤ ∑ i ∈ Finset.range (j-1), 2^(j-1-1-i) := Finset.sum_le_sum fun i m => by
            have := ih (j-1-1-i) (by have := Finset.mem_range.mp m; omega)
            exact (Set.ncard_image_le this.1).trans this.2
        _ = ∑ i ∈ Finset.range (j-1), 2^i := Finset.sum_range_reflect (fun i => 2^i) (j-1)
        _ ≤ 2^(j-1) := (Nat.geomSum_lt (le_refl 2) fun i m => Finset.mem_range.mp m).le
        _ ≤ 2^j := Nat.pow_le_pow_right (by omega) (by omega)

theorem cells_ew (w : ℕ) : {c : Cell | pos c < powerLimit ∧ cW c = w}.Finite ∧ {c : Cell | pos c < powerLimit ∧ cW c = w}.ncard ≤ 2^(w-1) := by
  have cov : {c : Cell | pos c < powerLimit ∧ cW c = w} ⊆ {((none,w-1) : Cell)} ∪ ⋃ n ∈ Finset.range (w-2), (fun f => ((some f,n) : Cell)) '' IxW (w-2-1-n) := by
    rintro ⟨g,i⟩ ⟨l,e⟩
    cases g with
    | none => rw [cW_eq] at e; have : (bot none).length = 1 := rfl; exact .inl (Set.mem_singleton_iff.mpr (by congr 1; omega))
    | some f =>
      rw [cW_some] at e
      right; simp only [Set.mem_iUnion]
      exact ⟨i,Finset.mem_range.mpr (by omega),f,⟨base_step.normal.strictMono.lt_iff_lt.mp ((pos_some f i).1.trans_lt l),by omega⟩,rfl⟩
  have F := (Set.finite_singleton ((none,w-1) : Cell)).union (Set.Finite.biUnion (Finset.finite_toSet (Finset.range (w-2))) fun n _ => (ixW_fin (w-2-1-n)).1.image fun f => ((some f,n) : Cell))
  refine ⟨F.subset cov,?_⟩
  rcases Nat.lt_or_ge w 3 with c|c
  · refine (Set.ncard_le_ncard cov F).trans ((Set.ncard_union_le _ _).trans ?_)
    rw [show w-2 = 0 by omega]; simp [Nat.one_le_two_pow]
  · refine (Set.ncard_le_ncard cov F).trans ((Set.ncard_union_le _ _).trans ?_)
    rw [Set.ncard_singleton]
    have : (⋃ n ∈ Finset.range (w-2), (fun f => ((some f,n) : Cell)) '' IxW (w-2-1-n)).ncard ≤ 2^(w-2) := by
      refine (ncard_cover _ _).trans ?_
      calc _ ≤ ∑ n ∈ Finset.range (w-2), 2^(w-2-1-n) := Finset.sum_le_sum fun n _ => (Set.ncard_image_le (ixW_fin _).1).trans (ixW_fin _).2
        _ = ∑ i ∈ Finset.range (w-2), 2^i := Finset.sum_range_reflect (fun i => 2^i) (w-2)
        _ ≤ 2^(w-2) := (Nat.geomSum_lt (le_refl 2) fun i m => Finset.mem_range.mp m).le
    have p : 1 ≤ 2^(w-2) := Nat.one_le_two_pow
    rw [show w-1 = w-2+1 by omega,pow_succ]; omega

/-- **Below `ε_(ω^ω)`: at most `2·6^n` names with `n+2` rows.** -/
theorem le_ew (n : ℕ) : numU powerLimit (n+2) ≤ 2*6^n := by
  refine numU_le (W:=fun w => 2^(w-1)) le_rfl (eps_fix _) (by omega) (fun w => (cells_ew w).1) (fun w => (cells_ew w).2) (fun n => ?_) n
  have : ∀ n, ∑ w ∈ Finset.Icc 1 n, ((2^(w-1):ℕ):ℚ)*(1/(6:ℕ))^w = 1/4-(1/4)*(1/3)^n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_Icc_succ_top (by omega),ih,Nat.add_sub_cancel]; push_cast
      have : (2:ℚ)^n*(1/6)^(n+1) = (1/6)*(1/3)^n := by rw [pow_succ,← mul_assoc,← mul_pow]; norm_num; ring
      rw [this,pow_succ]; ring
  rw [this]; have : (0:ℚ) < (1/3)^n := by positivity
  linarith

/-! ## A lower bound below `ε₀` -/

theorem pos_tt (m : ℕ) : pos (none,m) = tt m := val_eT m
theorem tt_next (m : ℕ) : tt m+ω^tt m = tt (m+1) := by
  have := pos_next (none,m); rw [pos_tt] at this; rw [← this]; exact val_eT (m+1)
theorem aN_fin (l : x ≤ powerLimit) (n : ℕ) : {t | t ∈ BelowT (ω^x) ∧ aT t = n}.Finite :=
  (aT_fin n).subset fun _ h => ⟨⟨h.1.1,h.1.2.trans_le ((opow_le_opow_right omega0_pos l).trans_eq (eps_fix _))⟩,h.2⟩

/-- `(s,r) ↦ ω^(tt m+s)+r`. -/
theorem aN_mul (m i j : ℕ) : aN (tt m) i*aN (tt m) j ≤ aN (tt (m+1)) (m+1+i+j) := by
  have low : ∀ m, tt m ≤ powerLimit := fun m => (low0 (tt_lt m)).le
  rw [aN,aN,aN,← Set.ncard_prod]
  have E := eT_spec none m
  have ex : ∀ {s}, Nf s → val s < ω^tt m → val (Tm.add (eT none m) s) < tt (m+1) := fun {s} h l => by
    rw [(add_spec E.1 h).2,val_eT,← tt_next]; exact (add_lt_add_iff_left _).mpr l
  have nf : ∀ {s r}, Nf s → Nf r → val r < ω^tt m → Nf (Tm.cons (Tm.add (eT none m) s) r) := fun {s r} h k l => by
    refine nf_cons (add_spec E.1 h).1 k (l.trans_le (opow_le_opow_right omega0_pos ?_))
    rw [(add_spec E.1 h).2,val_eT]; exact le_self_add.trans le_self_add
  refine Set.ncard_le_ncard_of_injOn (fun p => Tm.cons (Tm.add (eT none m) p.1) p.2) ?_ ?_ (aN_fin (low (m+1)) _)
  · rintro ⟨s,r⟩ ⟨⟨⟨h,l⟩,a⟩,⟨⟨k,l'⟩,b⟩⟩
    dsimp only at *
    have N := nf h k l'
    refine ⟨⟨N,(expL_lt N).mpr fun e q => ?_⟩,?_⟩
    · rw [expL_cons] at q
      rcases List.mem_cons.mp q with rfl|q
      · exact ex h l
      · exact ((expL_lt k).mp l' e q).trans (tt_mono (Nat.lt_succ_self m))
    · rw [aT_cons N (add_spec E.1 h).1,LT_cell (c:=(none,m)) (add_spec E.1 h).1 h (add_spec E.1 h).2 (by rw [pos_tt]; exact l),cW_eq,a,b]
      show 1+m+i+j = _; omega
  · rintro ⟨s,r⟩ ⟨⟨⟨h,l⟩,a⟩,⟨⟨k,l'⟩,b⟩⟩ ⟨s',r'⟩ ⟨⟨⟨h',_⟩,_⟩,⟨⟨k',_⟩,_⟩⟩ q
    have := congrArg expL q
    dsimp only at *
    rw [expL_cons,expL_cons] at this
    obtain ⟨p,q⟩ := List.cons.inj this
    have := congrArg val p
    rw [(add_spec E.1 h).2,(add_spec E.1 h').2] at this
    rw [val_inj h h' (add_left_cancel this),expL_inj k k' q]

/-- `2` and `ω`. -/
theorem aN_two : 2 ≤ aN (tt 2) 2 := by
  have n1 : Nf (.pw .z .z) := ⟨trivial,trivial,by simp [val],by simp [val]⟩
  have v1 : val (.pw .z .z) = 1 := by simp [val]
  have a : Nf (.pw .z (.pw .z .z)) := ⟨trivial,n1,by rw [v1]; simp [val],by simp [val]⟩
  have b : Nf (.pw (.pw .z .z) .z) := ⟨n1,trivial,opow_pos _ omega0_pos,by rw [v1,opow_one]; exact one_lt_omega0.ne'⟩
  have t2 : tt 2 = ω := by simp [tt]
  have va : ∀ e ∈ expL (.pw .z (.pw .z .z)), val e < tt 2 := by rw [t2]; simp [expL,val]
  have vb : ∀ e ∈ expL (.pw (.pw .z .z) .z), val e < tt 2 := by rw [t2]; simp [expL,val]
  have ne : (.pw .z (.pw .z .z) : Tm) ≠ .pw (.pw .z .z) .z := by intro h; cases h
  refine (Set.ncard_pair ne).symm.le.trans (Set.ncard_le_ncard ?_ (aN_fin (low0 (tt_lt 2)).le 2))
  rintro t (rfl|rfl)
  · exact ⟨⟨a,(expL_lt a).mpr va⟩,by decide⟩
  · exact ⟨⟨b,(expL_lt b).mpr vb⟩,by decide⟩
theorem aN_tower : ∀ j, ∃ s, s+j+4 = 6*2^j ∧ 2^2^j ≤ aN (tt (2+j)) s
  | 0 => ⟨2,rfl,aN_two⟩
  | j+1 => by
    obtain ⟨s,e,h⟩ := aN_tower j
    refine ⟨2+j+1+s+s,by rw [pow_succ]; omega,le_trans ?_ (aN_mul (2+j) s s)⟩
    rw [show 2^2^(j+1) = 2^2^j*2^2^j by rw [← pow_add]; congr 1; ring]
    exact Nat.mul_le_mul h h

theorem numU_fin (θ : O) (k : ℕ) : {u : CNam | u.ord < θ ∧ CNam.rowsC u = k}.Finite := (CNam.names_eq_fin k).subset fun _ h => h.2
theorem numU_mono (h : ∀ x < θ, x+1 < θ) : Monotone (numU θ) := monotone_nat_of_le_succ fun k =>
  Set.ncard_le_ncard_of_injOn (fun u => u+1) (fun u q => ⟨by rw [CNam.ord_add,CNam.ord_one]; exact h _ q.1,by rw [CNam.rowsC_succ,q.2]⟩)
    (fun u _ v _ h => CNam.ord_inj (one_inj (by have := congrArg CNam.ord h; simpa [CNam.ord_add,CNam.ord_one] using this))) (numU_fin θ _)
theorem numU_le_of (h : θ ≤ x) (k : ℕ) : numU θ k ≤ numU x k := Set.ncard_le_ncard (fun _ q => ⟨q.1.trans_le h,q.2⟩) (numU_fin x k)
theorem numU_le_all (θ : O) (k : ℕ) : numU θ k ≤ CNam.numC k := Set.ncard_le_ncard (fun _ q => q.2) (CNam.names_eq_fin k)

theorem numU_termfin (k : ℕ) : {t | t ∈ BelowT powerLimit ∧ rowsT t = k}.Finite := by
  rcases Nat.lt_or_ge k 2 with c|c
  · refine Set.finite_empty.subset fun t h => ?_
    have := rowsT_sum h.1.1; have := h.2; omega
  · obtain ⟨n,rfl⟩ : ∃ n, k = n+2 := ⟨k-2,by omega⟩
    -- a term is determined by the multiset of its exponents
    refine Set.Finite.of_finite_image (f:=fun t => (expL t : Multiset Tm)) ((bag_finite (aT_fine le_rfl) n).subset ?_) ?_
    · rintro _ ⟨t,⟨⟨h,l⟩,e⟩,rfl⟩
      refine ⟨fun x m => ⟨expL_nf h x m,(expL_lt h).mp (l.trans_eq (eps_fix _).symm) x m⟩,?_⟩
      have := rowsT_sum h
      simp only [Multiset.map_coe,Multiset.sum_coe]; omega
    · rintro t ⟨⟨h,_⟩,_⟩ s ⟨⟨k,_⟩,_⟩ q
      exact expL_inj h k ((Multiset.coe_eq_coe.mp q).eq_of_pairwise (fun a b m n p q => val_inj (expL_nf h a m) (expL_nf k b n) (le_antisymm q p)) (expL_sorted h) (expL_sorted k))

theorem aN_numU (l : x < ε₀) (n : ℕ) : aN x n ≤ numU ε₀ (n+3) := by
  rw [numU_term (base_step.normal.strictMono.monotone zero_le),aN]
  have l2 : (ω:O)^(ω:O)^x < ε₀ := eps0_pow (eps0_pow l)
  refine Set.ncard_le_ncard_of_injOn Tm.pow ?_ ?_ ((numU_termfin (n+3)).subset fun t h => ⟨⟨h.1.1,h.1.2.trans_le (base_step.normal.strictMono.monotone zero_le)⟩,h.2⟩)
  · rintro t ⟨⟨h,q⟩,e⟩
    refine ⟨⟨(pow_spec h).1,?_⟩,?_⟩
    · rw [(pow_spec h).2]; exact ((opow_lt_opow_iff_right one_lt_omega0).mpr q).trans l2
    · rw [Tm.pow,rowsT_cons,← aT,e]; show 2+1+n = n+3; omega
  · rintro a ⟨⟨h,_⟩,_⟩ b ⟨⟨k,_⟩,_⟩ q
    have := congrArg val q
    rw [(pow_spec h).2,(pow_spec k).2] at this
    exact val_inj h k ((opow_right_inj one_lt_omega0).mp this)

/-- **Below `ε₀` the number grows at least like `2^(k/12)`.** -/
theorem ge_e0 (h : 6 ≤ k) : 2^k ≤ (numU ε₀ k)^12 := by
  obtain ⟨j,a,b⟩ : ∃ j, 6*2^j ≤ k ∧ k < 6*2^(j+1) := by
    refine ⟨Nat.log 2 (k/6),?_,?_⟩
    · have := Nat.pow_log_le_self 2 (x:=k/6) (by omega); omega
    · have := Nat.lt_pow_succ_log_self (b:=2) (by omega) (k/6); omega
  obtain ⟨s,e,q⟩ := aN_tower j
  have mono : Monotone (numU ε₀) := numU_mono fun x l => by
    have p := isPrincipal_add_omega0_opow ε₀
    rw [eps_fix 0] at p
    exact p l (one_lt_omega0.trans (omega0_lt_epsilon 0))
  have := (q.trans (aN_numU (tt_lt _) s)).trans (mono (by omega : s+3 ≤ k))
  calc 2^k ≤ 2^(2^j*12) := Nat.pow_le_pow_right (by omega) (by rw [pow_succ] at b; omega)
    _ = (2^2^j)^12 := pow_mul _ _ _
    _ ≤ _ := Nat.pow_le_pow_left this 12
theorem ge_ew (h : 6 ≤ k) : 2^k ≤ (numU powerLimit k)^12 := (ge_e0 h).trans (Nat.pow_le_pow_left (numU_le_of (base_step.normal.strictMono.monotone zero_le) k) 12)

/-! ## All ranks -/
open Shape (Kd Good Law)

/-- **`numC` is at least `k^(k/2604)`.** -/
theorem numC_low (h : 217*868^2 ≤ k) : k^k ≤ (CNam.numC k)^2604 := by
  obtain ⟨s,s1,s2⟩ : ∃ s, 217*s^2 ≤ k ∧ k < 217*(s+1)^2 := by
    refine ⟨Nat.sqrt (k/217),?_,?_⟩
    · have := Nat.sqrt_le' (k/217); omega
    · have := Nat.lt_succ_sqrt' (k/217); rw [Nat.succ_eq_add_one] at this; omega
  have qs : 868 ≤ s := by
    by_contra c
    have : (s+1)^2 ≤ 868^2 := Nat.pow_le_pow_left (by omega) 2
    omega
  have ks : k ≤ 868*s^2 := by nlinarith
  have k3 : k ≤ s^3 := ks.trans (by rw [show s^3 = s*s^2 by ring]; exact Nat.mul_le_mul_right _ qs)
  calc k^k ≤ (s^3)^k := Nat.pow_le_pow_left k3 k
    _ ≤ (s^3)^(868*s^2) := Nat.pow_le_pow_right (by positivity) ks
    _ = (s^(s^2))^2604 := by rw [← pow_mul,← pow_mul]; congr 1; ring
    _ ≤ _ := Nat.pow_le_pow_left ((CNam.numC_many s (by omega)).trans (CNam.numC_mono s1)) _
theorem rowBound_le : ∀ k, rowBound k ≤ k^(2*k)
  | 0 => le_rfl
  | k+1 => by
    have c : rowCount (k+1) ≤ (k+1)^2 := by
      unfold rowCount
      split
      · exact Nat.one_le_pow _ _ (by omega)
      · have : (k+1-3)*(k+1-4)/2 ≤ (k+1-3)*(k+1-4) := Nat.div_le_self _ _
        obtain ⟨q,rfl⟩ : ∃ q, k = q+3 := ⟨k-3,by omega⟩
        simp only [show q+3+1-3 = q+1 by omega,show q+3+1-4 = q by omega] at *
        nlinarith
    calc rowBound (k+1) ≤ k^(2*k)*(k+1)^2 := Nat.mul_le_mul (rowBound_le k) c
      _ ≤ (k+1)^(2*k)*(k+1)^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) _)
      _ = _ := by rw [← pow_add]; congr 1
/-- **`numC k ≤ k^(2k)`.** -/
theorem numC_high (k : ℕ) : CNam.numC k ≤ k^(2*k) := (CNam.names_card k).trans (rowBound_le k)

/-! ## All tapes -/

/-- The tapes of the chain cones with `k` rows. -/
def ConeT (k : ℕ) : Set Pat := {P | P.length = k ∧ ∃ i, Reaches (family epsStep i) P}
/-- Their number. -/
noncomputable def tapC (k : ℕ) : ℕ := (ConeT k).ncard

theorem coneT_shape {P : Pat} (h : P ∈ ConeT k) : ∃ g, P = Shape.tape g k ∧ Shape.Good g (k+1) := by
  obtain ⟨l,i,w⟩ := h
  obtain ⟨g,n,e,G⟩ := Shape.cone_lawful w
  have : n = k := by rw [← l,e,Shape.tape_length]
  subst this; exact ⟨g,e,G⟩
theorem coneT_cover (k : ℕ) : ∃ F : List Kd → Pat, ConeT k ⊆ F '' {l | l ∈ shapeL k} := by
  classical
  refine ⟨fun l => if h : ∃ P, P ∈ ConeT k ∧ ∃ g, P = Shape.tape g k ∧ Shape.Good g (k+1) ∧ shapeOf g k = l then h.choose else [],fun P hP => ?_⟩
  obtain ⟨g,e,G⟩ := coneT_shape hP
  refine ⟨shapeOf g k,shapeOf_mem G,?_⟩
  have h : ∃ P, P ∈ ConeT k ∧ ∃ g', P = Shape.tape g' k ∧ Shape.Good g' (k+1) ∧ shapeOf g' k = shapeOf g k := ⟨P,hP,g,e,G,rfl⟩
  dsimp only
  rw [dif_pos h]
  obtain ⟨_,g',e',_,s⟩ := h.choose_spec
  rw [e',e]; exact tape_det G (shapeOf_inj s)
theorem coneT_fin (k : ℕ) : (ConeT k).Finite := by
  obtain ⟨F,h⟩ := coneT_cover k
  exact ((List.finite_toSet (shapeL k)).image F).subset h
/-- **`tapC k ≤ k^(2k)`.** -/
theorem tapC_high (k : ℕ) : tapC k ≤ k^(2*k) := by
  classical
  obtain ⟨F,h⟩ := coneT_cover k
  refine le_trans ?_ (rowBound_le k)
  rw [← shapeL_len k]
  refine (Set.ncard_le_ncard h ((List.finite_toSet _).image F)).trans ((Set.ncard_image_le (List.finite_toSet _)).trans ?_)
  rw [show {l | l ∈ shapeL k} = ((shapeL k).toFinset : Set (List Kd)) by ext l; simp,Set.ncard_coe_finset]
  exact List.toFinset_card_le _

/-- **`numC k` counts the tapes with `k` rows that are proper prefixes of tapes of the chain cones.** -/
theorem numC_early (k : ℕ) : CNam.numC k = {A : Pat | A.length = k ∧ Early A}.ncard := by
  refine Set.ncard_congr (fun u _ => CNam.leastT u) (fun u h => ⟨h,CNam.leastT_early u⟩) (fun u v _ _ h => ?_) fun A h => ?_
  · exact CNam.ord_inj (hasRankRaw_unique (CNam.leastT_rank u) (h ▸ CNam.leastT_rank v))
  · obtain ⟨u,a,b⟩ := name_of_early h.2
    exact ⟨u,b.trans h.1,a⟩
theorem numC_le_tapC (k : ℕ) : CNam.numC k ≤ tapC k := by
  rw [numC_early]
  exact Set.ncard_le_ncard (fun A h => ⟨h.1,h.2.cone⟩) (coneT_fin k)
/-- The first tie: two tapes of rank `ω^ω` with 5 rows. -/
theorem tapC_five : CNam.numC 5 < tapC 5 := by
  rw [numC_early]
  refine Set.ncard_lt_ncard ⟨fun A h => ⟨h.1,h.2.cone⟩,fun q => ?_⟩ (coneT_fin 5)
  have len : wwT.length = 5 := by decide
  have m := (q (show wwT ∈ ConeT 5 from ⟨len,0,wwT_reach 0⟩)).2
  exact CNam.omW_two.2.1 (CNam.leastT_unique m (by rw [CNam.ord_omW]; exact wwT_rank))
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.le_e0
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.le_ew
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ge_e0
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.numC_low
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapC_high
