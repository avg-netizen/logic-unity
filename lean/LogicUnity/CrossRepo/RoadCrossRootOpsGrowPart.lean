import LogicUnity.CrossRepo.RoadCrossRootOpsGrowRate

/-!
# CROSS-ROOT: the recursion at all ranks, and partition numbers

* `indN d`: the number of indecomposable names (ordinals `ω^x`) with `d+2` rows. **`numC_rec`**: `n·numC (n+2) = Σ_{i=1..n} (Σ_{d ∣ i} d·indN d)·numC (n+2-i)`, with no bound on the rank.
* `bagN_congr`: the number of multisets depends only on the numbers of letters of each weight.
* **`names_part`**: the names below `ω^ω` with `n+2` rows are as many as the partitions of `n`. `terms_part`: so are the terms `t < ω^ω` whose block of rank `ω^t` has `n` rows.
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
variable {n d : ℕ} {t : Tm}

/-! ## All ranks -/
namespace CNam
variable {u v p : CNam}

/-- The indecomposable names with `d+2` rows. -/
noncomputable def indN (d : ℕ) : ℕ := kindN {p : CNam | Indec p} (fun p => rowsC p-2) d

theorem ind_fine : Bags.Fine {p : CNam | Indec p} (fun p => rowsC p-2) := by
  refine ⟨fun p h => ?_,fun d => (names_eq_fin (d+2)).subset fun p h => ?_⟩
  · have a := rowsC_succ 0
    by_contra! c
    have z : rowsC p = rowsC (0:CNam) := by have := rowsC_two p; rw [rowsC_zero]; omega
    -- only `0` has two rows
    have two : (shapeC p) = shapeC (0:CNam) := by
      have m1 := shapeC_mem (u:=p) (k:=2) (by rw [z,rowsC_zero])
      have m2 := shapeC_mem (u:=(0:CNam)) (k:=2) rowsC_zero
      have q : ∀ l ∈ shapeL 2, l = [Shape.Kd.B,Shape.Kd.B] := by decide
      rw [q _ m1,q _ m2]
    have : p = 0 := shapeC_inj z two
    subst this; exact absurd h.pos (lt_irrefl _)
  · have := h.2; have := rowsC_two p; show rowsC p = d+2; omega
theorem numC_bag (n : ℕ) : numC (n+2) = bagN {p : CNam | Indec p} (fun p => rowsC p-2) n := by
  classical
  have sum : ∀ u : CNam, rowsC u = 2+(u.parts.map fun p => rowsC p-2).sum := rowsC_parts
  refine Set.ncard_congr (fun u _ => (u.parts : Multiset CNam)) ?_ ?_ ?_
  · intro u h
    refine ⟨fun p m => (parts_is u).2 p m,?_⟩
    have := sum u; have h : rowsC u = n+2 := h
    simp only [Multiset.map_coe,Multiset.sum_coe]; omega
  · intro u v _ _ q
    have := (Multiset.coe_eq_coe.mp q).eq_of_pairwise (fun a b _ _ p q => le_antisymm q p) (parts_is u).1 (parts_is v).1
    rw [← parts_sum u,this,parts_sum v]
  · rintro m ⟨a,b⟩
    haveI : Std.Total (fun a b : CNam => b ≤ a) := ⟨fun a b => le_total _ _⟩
    haveI : IsTrans CNam (fun a b : CNam => b ≤ a) := ⟨fun a b c x y => y.trans x⟩
    have P := List.perm_insertionSort (fun a b : CNam => b ≤ a) m.toList
    have q : ((List.insertionSort (fun a b : CNam => b ≤ a) m.toList : List CNam) : Multiset CNam) = m := by
      rw [Multiset.coe_eq_coe.mpr P,Multiset.coe_toList]
    have I : IsParts (List.insertionSort (fun a b : CNam => b ≤ a) m.toList) := ⟨List.pairwise_insertionSort _ _,fun p h => a p (by rw [← q]; exact h)⟩
    refine ⟨(List.insertionSort (fun a b : CNam => b ≤ a) m.toList).sum,?_,by rw [parts_of_sum I,q]⟩
    show rowsC _ = n+2
    rw [rowsC_sum I]
    have : ((List.insertionSort (fun a b : CNam => b ≤ a) m.toList).map fun p => rowsC p-2).sum = n := by
      rw [← b]; conv_rhs => rw [← q]
      simp only [Multiset.map_coe,Multiset.sum_coe]
    omega
/-- **The recursion at all ranks.** -/
theorem numC_rec (n : ℕ) : n*numC (n+2) = ∑ i ∈ Finset.Icc 1 n, (∑ d ∈ i.divisors, d*indN d)*numC (n+2-i) := by
  rw [numC_bag,bag_rec ind_fine]
  refine Finset.sum_congr rfl fun i m => ?_
  have m := Finset.mem_Icc.mp m
  rw [show n+2-i = n-i+2 by omega,numC_bag]; rfl
end CNam

/-! ## Equal numbers of letters -/

theorem bagN_congr {α β : Type*} {E : Set α} {w : α → ℕ} {E' : Set β} {w' : β → ℕ} (H : Bags.Fine E w) (H' : Bags.Fine E' w') (h : ∀ d, 1 ≤ d → kindN E w d = kindN E' w' d) (n : ℕ) :
    bagN E w n = bagN E' w' n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl|p
    · rw [bagN_zero H,bagN_zero H']
    refine Nat.eq_of_mul_eq_mul_left p ?_
    rw [bag_rec H,bag_rec H']
    refine Finset.sum_congr rfl fun i m => ?_
    have m := Finset.mem_Icc.mp m
    rw [ih (n-i) (by omega)]
    congr 1
    exact Finset.sum_congr rfl fun d q => by rw [h d (Nat.pos_of_mem_divisors q)]

theorem part_fine : Bags.Fine {d : ℕ | 1 ≤ d} id := ⟨fun _ h => h,fun d => (Set.finite_singleton d).subset fun _ h => h.2⟩
theorem part_kind (h : 1 ≤ d) : kindN {d : ℕ | 1 ≤ d} id d = 1 := by
  rw [kindN,show {e : ℕ | e ∈ {d : ℕ | 1 ≤ d} ∧ id e = d} = {d} by ext e; simp; omega,Set.ncard_singleton]
/-- One letter of each weight: partitions. -/
theorem part_bag (n : ℕ) : bagN {d : ℕ | 1 ≤ d} id n = Fintype.card (Nat.Partition n) := by
  rw [← Nat.card_eq_fintype_card,← Set.ncard_univ,bagN]
  refine Set.ncard_congr (fun s h => ⟨s,fun m => h.1 _ m,by simpa using h.2⟩) (fun _ _ => Set.mem_univ _) (fun a b _ _ h => congrArg Nat.Partition.parts h) ?_
  rintro ⟨s,a,b⟩ _
  exact ⟨s,⟨fun _ m => a m,by simpa using b⟩,rfl⟩

/-! ## Below `ω^ω` -/

theorem LT_z : LT .z = 1 := by decide
theorem aN_one (n : ℕ) : aN 1 n = 1 := by
  have E : BelowT 1 = {.z} := by
    ext t; constructor
    · rintro ⟨h,l⟩; rw [Order.lt_one_iff] at l; exact val_eq_zero l
    · rintro rfl; exact ⟨trivial,zero_lt_one⟩
  rw [aN_bag,bagN,E]
  have : Bag {Tm.z} LT n = {Multiset.replicate n .z} := by
    ext s; constructor
    · rintro ⟨a,b⟩
      have e : s = Multiset.replicate s.card .z := Multiset.eq_replicate_card.mpr a
      rw [e,Multiset.map_replicate,Multiset.sum_replicate,LT_z] at b
      rw [e]; congr 1; simpa using b
    · rintro rfl
      exact ⟨fun e m => Multiset.eq_of_mem_replicate m,by rw [Multiset.map_replicate,Multiset.sum_replicate,LT_z]; simp⟩
  rw [this,Set.ncard_singleton]
theorem lim_om : (ω:O) ≤ powerLimit := (low0 (omega0_lt_epsilon 0)).le
theorem kind_om (d : ℕ) (h : 1 ≤ d) : kindN (BelowT ω) (fun e => 1+aT e) d = 1 := by
  refine Eq.trans ?_ (aN_one (d-1))
  rw [kindN,aN,opow_one]
  congr 1; ext t; refine and_congr_right fun _ => ?_
  show 1+aT t = d ↔ aT t = d-1
  omega
/-- **The names below `ω^ω` with `n+2` rows are as many as the partitions of `n`.** -/
theorem names_part (n : ℕ) : numU (ω^(ω:O)) (n+2) = Fintype.card (Nat.Partition n) := by
  have l : (ω:O)^(ω:O) ≤ powerLimit := (low0 (eps0_pow (omega0_lt_epsilon 0))).le
  rw [← part_bag,← bagN_congr (aT_fine lim_om) part_fine (fun d h => (kind_om d h).trans (part_kind h).symm),← terms_bag,numU_term l]
  congr 1; ext t
  exact and_congr_right fun h => by rw [← rowsT_sum h.1]; omega
theorem kind_om' (d : ℕ) (h : 1 ≤ d) : kindN (BelowT ω) LT d = 1 := by
  have z : ∀ j, lN 0 j = 0 := fun j => by
    have : {e | e ∈ BelowT 0 ∧ LT e = j} = ∅ := Set.eq_empty_of_forall_notMem fun e h => absurd h.1.2 not_lt_zero
    rw [lN,kindN,this,Set.ncard_empty]
  have s0 := lN_step (none,0) (low0 (pos_none 0)) d
  have s1 := lN_step (none,1) (low0 (pos_none 1)) d
  rw [pos_tt,tt_next] at s0 s1
  have t0 : tt 0 = 0 := rfl
  have t1 : tt 1 = 1 := by simp [tt]
  have t2 : tt 2 = ω := by simp [tt]
  have w0 : cW (none,0) = 1 := rfl
  have w1 : cW (none,1) = 2 := rfl
  have a0 : ∀ n, aN 0 n = if n = 0 then 1 else 0 := fun n => by
    rw [aN,opow_zero]
    split
    · rename_i h; subst h
      have : {t | t ∈ BelowT 1 ∧ aT t = 0} = {.z} := by
        ext t; constructor
        · rintro ⟨⟨h,l⟩,_⟩; rw [Order.lt_one_iff] at l; exact val_eq_zero l
        · rintro rfl; exact ⟨⟨trivial,zero_lt_one⟩,rfl⟩
      rw [this,Set.ncard_singleton]
    · rename_i h
      have : {t | t ∈ BelowT 1 ∧ aT t = n} = ∅ := Set.eq_empty_of_forall_notMem fun t q => by
        obtain ⟨⟨_,l⟩,e⟩ := q
        rw [Order.lt_one_iff] at l; rw [val_eq_zero l] at e; exact h e.symm
      rw [this,Set.ncard_empty]
  rw [show 0+1 = 1 from rfl,t0,z,a0,w0] at s0
  rw [show 1+1 = 2 from rfl,t2,s0,t1,aN_one,w1] at s1
  show lN ω d = 1
  rw [s1]; split_ifs <;> omega
/-- The terms `t < ω^ω` with a block of rank `ω^t` of `n` rows. -/
theorem terms_part (n : ℕ) : aN ω n = Fintype.card (Nat.Partition n) := by
  rw [aN_bag,← part_bag]; exact bagN_congr (LT_fine lim_om) part_fine (fun d h => (kind_om' d h).trans (part_kind h).symm) n
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.names_part
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.terms_part
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.numC_rec
