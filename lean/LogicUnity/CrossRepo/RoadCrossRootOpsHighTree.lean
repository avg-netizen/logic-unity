import LogicUnity.CrossRepo.RoadCrossRootOpsHighStep
import LogicUnity.CrossRepo.RoadCrossRootOpsLiftMain
/-!
# CROSS-ROOT: the rows of a tape of a chain cone as a tree

The references alone give no tree in preorder from `C` on. A row `N u` for a row `u` that is a `K` is hung on the last row of the block of `u` that is still open.
* `PL g p n`: `p` is this parent function. **`Lw.par`**: it exists. `trK p`, `PL.dp`: the tree is in preorder.
* `lb g p`: the labels: `R` 0; `N u` on a head `u`: 1 if it is hung on another row, 2 on `u`; other rows `N`: 3; `S t z`: level of `t` + 3; `K`, `F`: `⊤`.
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
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open Kd
open Nest (Up Par Gr)
variable {g h : ℕ → Kd} {n m a b c d q r s t y z x l i j u v : ℕ} {p p' : ℕ → ℕ}

theorem pt_two (G : Good g (n+1)) (a : 3 ≤ i) (b : i ≤ n) : 2 ≤ pt g i := by
  have L := G i (by omega) (by omega)
  cases e : g i with
  | B => have := (law_B e).mp L; omega
  | R => rw [pt_R e]
  | V => rw [pt_V e]; omega
  | N z => rw [pt_N e]; have := (law_N e).mp L; omega
  | K z => rw [pt_K e]; have := (law_K e).mp L; omega
  | F z => rw [pt_F e]; have := (law_F e).mp L; omega
  | S t z => rw [pt_S e]; have := (law_S e).mp L; omega
/-- The parents in the tree. -/
structure PL (g : ℕ → Kd) (p : ℕ → ℕ) (n : ℕ) : Prop where
  plain : ∀ i, 3 ≤ i → i ≤ n → (∀ u y, g i = N u → g u ≠ K y) → p i = pt g i
  hung : ∀ i u y, 3 ≤ i → i ≤ n → g i = N u → g u = K y → p i = u ∨ Hh g u (p i)
  lt : ∀ i, 3 ≤ i → i ≤ n → p i < i
  ge : ∀ i, 3 ≤ i → i ≤ n → pt g i ≤ p i
  nest : ∀ i, 3 ≤ i → i ≤ n → ∀ r, p i < r → r < i → p i ≤ p r
  top : ∀ i u y, 3 ≤ i → i ≤ n → g i = N u → g u = K y → ∀ q, 1 ≤ q → q < i → Hh g u q → (∀ r, q < r → r < i → q ≤ p r) → q ≤ p i
/-- **The tree exists.** -/
theorem Lw.par (T : Lw g n) : ∃ p, PL g p n := by
  induction n with
  | zero => exact ⟨id,fun i a b => by omega,fun i _ _ a b => by omega,fun i a b => by omega,fun i a b => by omega,fun i a b => by omega,fun i _ _ a b => by omega⟩
  | succ n ih =>
    obtain ⟨p,P⟩ := ih (T.pre (by omega))
    have G := T.good
    rcases Nat.lt_or_ge (n+1) 3 with small|big
    · exact ⟨id,fun i a b => by omega,fun i _ _ a b => by omega,fun i a b => by omega,fun i a b => by omega,fun i a b => by omega,fun i _ _ a b => by omega⟩
    have p2 := pt_two G big le_rfl
    have pl := pt_lt (G (n+1) (by omega) (by omega)) (by omega)
    -- it suffices to give the parent of the last row
    have mk : ∀ X, X < n+1 → pt g (n+1) ≤ X → (∀ r, X < r → r < n+1 → X ≤ p r) → ((∀ u y, g (n+1) = N u → g u ≠ K y) → X = pt g (n+1)) →
        (∀ u y, g (n+1) = N u → g u = K y → (X = u ∨ Hh g u X) ∧ ∀ q, 1 ≤ q → q < n+1 → Hh g u q → (∀ r, q < r → r < n+1 → q ≤ p r) → q ≤ X) → ∃ p, PL g p (n+1) := fun X x1 x2 x3 x4 x5 => by
      refine ⟨fun i => if i = n+1 then X else p i,?_,?_,?_,?_,?_,?_⟩
      · intro i a b H; beta_reduce
        split
        · rename_i c; subst c; exact x4 H
        · exact P.plain i a (by omega) H
      · intro i u y a b e f; beta_reduce
        split
        · rename_i c; subst c; exact (x5 u y e f).1
        · exact P.hung i u y a (by omega) e f
      · intro i a b; beta_reduce
        split
        · omega
        · exact P.lt i a (by omega)
      · intro i a b; beta_reduce
        split
        · rename_i c; subst c; exact x2
        · exact P.ge i a (by omega)
      · intro i a b r u v; beta_reduce at u ⊢
        rw [if_neg (show r ≠ n+1 by omega)]
        by_cases c : i = n+1
        · subst c; rw [if_pos rfl] at u ⊢; exact x3 r u v
        · rw [if_neg c] at u ⊢; exact P.nest i a (by omega) r u v
      · intro i u y a b e f q q1 qi H H'; beta_reduce
        have H' : ∀ r, q < r → r < i → q ≤ p r := fun r u v => by have := H' r u v; beta_reduce at this; rwa [if_neg (by omega)] at this
        split
        · rename_i c; subst c; exact (x5 u y e f).2 q q1 qi H H'
        · exact P.top i u y a (by omega) e f q q1 qi H H'
    by_cases c : ∃ u y, g (n+1) = N u ∧ g u = K y
    · obtain ⟨u,y,e,f⟩ := c
      rw [pt_N e] at p2 pl mk
      have u3 := ((law_N e).mp (G (n+1) (by omega) (by omega))).1
      classical
      let A : ℕ → Prop := fun q => q < n+1 ∧ u ≤ q ∧ (q = u ∨ Hh g u q) ∧ ∀ r, q < r → r < n+1 → q ≤ p r
      have Au : A u := ⟨pl,le_rfl,.inl rfl,fun r a b => by
        rcases T.jl (n+1) u (by omega) le_rfl (by rw [e]; rfl) r a b with w|⟨_,_,_,_,w⟩
        · exact w.trans (P.ge r (by omega) (by omega))
        · cases w with
          | F w => rw [f] at w; cases w
          | S w _ => rw [f] at w; cases w⟩
      have S := Nat.findGreatest_spec (P:=A) (n:=n+1) pl.le Au
      refine mk (Nat.findGreatest A (n+1)) S.1 S.2.1 S.2.2.2 (fun H => absurd f (H u y e)) fun u' y' e' _ => ?_
      rw [e] at e'; cases e'
      exact ⟨S.2.2.1,fun q q1 qn H H' => Nat.le_findGreatest qn.le ⟨qn,(H.lt (n:=n+1) G q1 (by omega)).le,.inr H,H'⟩⟩
    · push Not at c
      refine mk (pt g (n+1)) pl le_rfl ?_ (fun _ => rfl) fun u y e f => absurd f (c u y e)
      intro r a b
      cases e : g (n+1) with
      | B => have := (law_B e).mp (G (n+1) (by omega) (by omega)); omega
      | V => rw [pt_V e] at a; omega
      | R => rw [pt_R e] at a ⊢; exact (pt_two G (by omega) (by omega)).trans (P.ge r (by omega) (by omega))
      | K z => rw [pt_K e] at a ⊢; exact (((law_K e).mp (G (n+1) (by omega) (by omega))).2.2.2.1 r a b).trans (P.ge r (by have := pt_K e; omega) (by omega))
      | F z => rw [pt_F e] at a ⊢; exact (((law_F e).mp (G (n+1) (by omega) (by omega))).2.2.2 r a b).trans (P.ge r (by have := pt_F e; omega) (by omega))
      | _ =>
        obtain ⟨z,th⟩ : ∃ z, thru (g (n+1)) = some z := by rw [e]; exact ⟨_,rfl⟩
        rw [pt_link (thru_link th)] at a p2 ⊢
        revert a b
        induction r using Nat.strong_induction_on with
        | _ r ih =>
          intro b a
          rcases T.jl (n+1) z (by omega) le_rfl th r a b with w|⟨u,y,f1,f2,f3⟩
          · exact w.trans (P.ge r (by omega) (by omega))
          · exact P.top r u y (by omega) (by omega) f1 f2 z (by omega) a f3 fun r' a' b' => ih r' b' (by omega) a'

/-- The tree, written as rows `F`. -/
def trK (p : ℕ → ℕ) (i : ℕ) : Kd := F (p i)
theorem pt_trK : pt (trK p) i = p i := rfl
theorem PL.dp (P : PL g p n) (G : Good g (n+1)) : Dp (trK p) n := fun i a b => by
  have two := (pt_two G a b).trans (P.ge i a b)
  refine ⟨two,P.lt i a b,fun r u v => ?_⟩
  rw [pt_trK] at u ⊢
  refine dep_ov (st:=p i) (m:=i) (fun j x y => ⟨?_,by rw [pt_trK]; exact P.lt j (by omega) (by omega)⟩) r u v
  rw [pt_trK]
  rcases y.eq_or_lt with rfl|y
  · exact le_rfl
  · exact P.nest i a b j x y

/-- The labels. -/
def lb (g : ℕ → Kd) (p : ℕ → ℕ) (i : ℕ) : ℕ∞ :=
  match g i with
  | B => 0 | R => 0 | N u => (match g u with | K _ => if p i = u then 2 else 1 | _ => 3) | S t _ => ((lvl g t+3 : ℕ) : ℕ∞) | K _ => ⊤ | F _ => ⊤ | V => ⊤
theorem lb_B (e : g i = B) : lb g p i = 0 := by unfold lb; rw [e]
theorem lb_R (e : g i = R) : lb g p i = 0 := by unfold lb; rw [e]
theorem lb_K (e : g i = K b) : lb g p i = ⊤ := by unfold lb; rw [e]
theorem lb_F (e : g i = F b) : lb g p i = ⊤ := by unfold lb; rw [e]
theorem lb_S (e : g i = S t b) : lb g p i = ((lvl g t+3 : ℕ) : ℕ∞) := by unfold lb; rw [e]
theorem lb_N (e : g i = N u) : 1 ≤ lb g p i ∧ lb g p i ≤ 3 := by
  unfold lb; rw [e]; dsimp only
  split
  · split <;> decide
  · decide
/-- A row that is hung on another row than its reference has label 1. -/
theorem lb_cases (P : PL g p n) (a : 3 ≤ i) (b : i ≤ n) : p i = pt g i ∨ lb g p i = 1 ∧ ∃ u y, g i = N u ∧ g u = K y ∧ Hh g u (p i) := by
  by_cases c : ∃ u y, g i = N u ∧ g u = K y
  · obtain ⟨u,y,e,f⟩ := c
    rw [pt_N e]
    by_cases w : p i = u
    · exact .inl w
    · refine .inr ⟨?_,u,y,e,f,(P.hung i u y a b e f).resolve_left w⟩
      unfold lb; rw [e]; dsimp only; rw [f]; dsimp only; rw [if_neg w]
  · push Not at c
    exact .inl (P.plain i a b c)
/-- **The labels and the kinds.** -/
theorem lb_kle (v : g i ≠ V) (H : lb g p i ≤ lb h p' r) : kle (kno g i) (kno h r) := by
  unfold kle
  cases e : g i with
  | V => exact absurd e v
  | B => unfold kno; rw [e]; cases h r <;> simp
  | R => unfold kno; rw [e]; cases h r <;> simp
  | N u =>
    have a := (lb_N (p:=p) e).1.trans H
    unfold kno; rw [e]
    cases f : h r <;> simp
    · rw [lb_B f] at a; exact absurd a (by decide)
    · rw [lb_R f] at a; exact absurd a (by decide)
  | K b =>
    rw [lb_K e,top_le_iff] at H
    unfold kno; rw [e]
    cases f : h r <;> simp
    · rw [lb_B f] at H; exact absurd H (by decide)
    · rw [lb_R f] at H; exact absurd H (by decide)
    · have := (lb_N (p:=p') f).2; rw [H] at this; exact absurd this (by decide)
    · rw [lb_S f] at H; exact ENat.coe_ne_top _ H
  | F b =>
    rw [lb_F e,top_le_iff] at H
    unfold kno; rw [e]
    cases f : h r <;> simp
    · rw [lb_B f] at H; exact absurd H (by decide)
    · rw [lb_R f] at H; exact absurd H (by decide)
    · have := (lb_N (p:=p') f).2; rw [H] at this; exact absurd this (by decide)
    · rw [lb_S f] at H; exact ENat.coe_ne_top _ H
  | S t z =>
    rw [lb_S e] at H
    unfold kno; rw [e]
    cases f : h r <;> simp
    · rw [lb_B f] at H; have := ENat.coe_le_coe.mp (H.trans (le_of_eq (Nat.cast_zero (R:=ℕ∞)).symm)); omega
    · rw [lb_R f] at H; have := ENat.coe_le_coe.mp (H.trans (le_of_eq (Nat.cast_zero (R:=ℕ∞)).symm)); omega
    · have := ENat.coe_le_coe.mp (H.trans (lb_N (p:=p') f).2 : ((lvl g t+3 : ℕ) : ℕ∞) ≤ ((3 : ℕ) : ℕ∞)); omega
    · rw [lb_S f] at H; have := ENat.coe_le_coe.mp H; omega
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.Lw.par
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.lb_kle
