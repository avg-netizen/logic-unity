import LogicUnity.CrossRepo.RoadCrossRootOpsNestStep
/-!
# CROSS-ROOT: what stands above a row `S t z` is not larger than what stands above the row to which its label refers

* `HL W g n`: if row `m` is `S t z` and row `t` is `K y`, then the rows of the subtree of `m` without its root are not larger, in the lexicographic order, than those of `y`. The level of `m` is one more than that of `y`. The only exception is a row `m` with a row `V` directly after it.
* **`HL.cop`**: a copy of rows keeps the law.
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
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest
variable {e l e' l' : ℕ → ℕ} {n m p q p' q' i j a a' b b' : ℕ}

/-- The comparison of the subtrees of `p` and `q` at offset `i`. -/
def Rl (e l : ℕ → ℕ) (p q i : ℕ) : Prop := e (q+i)+e p < e (p+i)+e q ∨ e (q+i)+e p = e (p+i)+e q ∧ l (q+i) ≤ l (p+i)
/-- The rows from `p'` on are those from `p` on, moved by a constant depth. -/
def Sh (e l e' l' : ℕ → ℕ) (p p' i : ℕ) : Prop := ∀ j ≤ i, e' (p'+j)+e p = e (p+j)+e' p' ∧ l' (p'+j) = l (p+j)
theorem Sh.mat (A : Sh e l e' l' p p' i) (B : Sh e l e' l' q q' i) (M : Mat e' l' p' q' i) : Mat e l p q i := fun j a b => by
  have := A j b.le; have := B j b.le; have := M j a b; omega
theorem Sh.gt (B : Sh e l e' l' q q' i) (M : e' q' < e' (q'+i)) : e q < e (q+i) := by have := B i le_rfl; omega
theorem Sh.rl (A : Sh e l e' l' p p' i) (B : Sh e l e' l' q q' i) (M : Rl e l p q i) : Rl e' l' p' q' i := by
  have := A i le_rfl; have := B i le_rfl; unfold Rl at M ⊢; omega
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open Kd
open Nest (Cd Mat SL Rl Sh)
variable {g h : ℕ → Kd} {k k' : Kd} {n m a b c d q r s t y z st en x l j p i W L : ℕ}

/-- **The law for the rows `S`.** -/
def HL (W : ℕ) (g : ℕ → Kd) (n : ℕ) : Prop := ∀ m t z y i, 1 ≤ m → 1 ≤ i → m+i ≤ n → g m = S t z → g t = K y → g (m+1) ≠ V →
  Mat (dep g) (num W g) y m i → dep g m < dep g (m+i) → Rl (dep g) (num W g) y m i
theorem HL.pre (H : HL W g n) (a : m ≤ n) : HL W g m := fun p t z y i a1 a2 a3 => H p t z y i a1 a2 (by omega)
theorem HL.congr (H : HL W g n) (G : Good g (n+1)) (E : ∀ i ≤ n, h i = g i) : HL W h n := fun m t z y i a1 a2 a3 em et nv M gt => by
  rw [E m (by omega)] at em
  have r := ref_S G a1 (by omega) em
  rw [E t (by omega)] at et
  have r' := ref_K G (by omega) (by omega) et
  rw [E _ (by omega)] at nv
  have sh : ∀ p, 1 ≤ p → p+i ≤ n → Sh (dep g) (num W g) (dep h) (num W h) p p i := fun p p1 pn j ji =>
    ⟨by rw [dep_old E _ (by omega),dep_old E _ (by omega)],num_old G E (by omega) (by omega)⟩
  exact (sh y (by omega) (by omega)).rl (sh m a1 a3) (H m t z y i a1 a2 a3 em et nv ((sh y (by omega) (by omega)).mat (sh m a1 a3) M) ((sh m a1 a3).gt gt))

theorem HL.cop (C : CoreL W g n) (X : Cop g h st en n d) (T : HL W g n) (Mn : ∀ i, st ≤ i → i < en → num W h (i+d) = num W g i)
    (hb : ∀ m t z, st ≤ m → m < en → h (m+d) = S t z → ∃ t0 z0, g m = S t0 z0 ∧ (t = t0 ∧ t0 < st ∨ st ≤ t0 ∧ t = t0+d) ∧ (t0 = st → h (n+1) = g st))
    (hv : ∀ m t z y i, 1 ≤ m → m ≤ n → g m = S t z → g t = K y → 1 ≤ i → m+i = n+1 → Mat (dep g) (num W g) y m i → dep g m < dep h (n+1) →
      ∀ j, i ≤ j → m+j ≤ n+(en-st) → Mat (dep h) (num W h) y m j → dep h m < dep h (m+j) → Rl (dep h) (num W h) y m j) : HL W h (n+(en-st)) := by
  have sh := X.sh; have le := X.le; have three := X.three; have lt := X.lt
  have G := C.good
  have D := X.dep_sh C
  have od : ∀ i ≤ n, dep h i = dep g i := dep_old X.old
  have on : ∀ i, 1 ≤ i → i ≤ n → num W h i = num W g i := fun i a b => num_old G X.old a b
  have so : ∀ p i, 1 ≤ p → p+i ≤ n → Sh (dep g) (num W g) (dep h) (num W h) p p i := fun p i p1 pn j ji =>
    ⟨by rw [od _ (by omega),od _ (by omega)],on _ (by omega) (by omega)⟩
  have sn : ∀ p i, st ≤ p → p+i < en → Sh (dep g) (num W g) (dep h) (num W h) p (p+d) i := fun p i p1 pn j ji => by
    have a := D (p+j) (by omega) (by omega); have b := D p p1 (by omega)
    rw [show p+d+j = p+j+d by omega]
    exact ⟨by omega,Mn _ (by omega) (by omega)⟩
  intro m t z y i m1 i1 mn em et _ M gt
  rcases Nat.lt_or_ge n m with c1|c1
  swap
  · rw [X.old m c1] at em
    have r := ref_S G m1 c1 em
    rw [X.old t (by omega)] at et
    have r' := ref_K G (by omega) (by omega) et
    rcases Nat.lt_or_ge n (m+i) with c2|c2
    · obtain ⟨i0,h0⟩ : ∃ i0, m+i0 = n+1 := ⟨n+1-m,by omega⟩
      refine hv m t z y i0 m1 c1 em et (by omega) h0 (fun j a b => ?_) ?_ i (by omega) mn M gt
      · have := M j a (by omega)
        rwa [od y (by omega),od m c1,od (m+j) (by omega),od (y+j) (by omega),on (m+j) (by omega) (by omega),on (y+j) (by omega) (by omega)] at this
      · rcases (show i0 ≤ i by omega).eq_or_lt with rfl|c
        · rwa [h0,od m c1] at gt
        · have := (M i0 (by omega) c).2.2; rwa [h0,od m c1] at this
    · have A := so y i (by omega) (by omega); have B := so m i m1 c2
      exact A.rl B (T m t z y i m1 i1 c2 em et (C.noV _ (by omega) (by omega)) (A.mat B M) (B.gt gt))
  obtain ⟨m0,rfl⟩ : ∃ m0, m = m0+d := ⟨m-d,by omega⟩
  have ma : st ≤ m0 := by omega
  have mb : m0+i < en := by omega
  obtain ⟨t0,z0,e0,ht,hs⟩ := hb m0 t z ma (by omega) em
  have r := ref_S G (by omega) (by omega) e0
  have B := sn m0 i ma mb
  have nv := C.noV (m0+1) (by omega) (by omega)
  have old : g t0 = K y → t0 ≤ st → Rl (dep h) (num W h) y (m0+d) i := fun et l => by
    have r' := ref_K G (by omega) (by omega) et
    have A := so y i (by omega) (by omega)
    exact A.rl B (T m0 t0 z0 y i (by omega) i1 (by omega) e0 et nv (A.mat B M) (B.gt gt))
  rcases ht with ⟨rfl,l⟩|⟨l,rfl⟩
  · rw [X.old t (by omega)] at et; exact old et l.le
  · rcases l.eq_or_lt with rfl|l
    · rw [sh,hs rfl] at et; exact old et le_rfl
    · rw [X.new t0 l (by omega)] at et
      obtain ⟨y0,ey,rfl⟩ : ∃ y0, g t0 = K y0 ∧ y = up st d y0 := by
        cases f : g t0 <;> rw [f] at et <;> cases et; exact ⟨_,rfl,rfl⟩
      have r' := ref_K G (by omega) (by omega) ey
      have o := X.ov t0 l (by omega)
      rw [pt_K ey] at o
      rw [up_ge o] at M ⊢
      have A := sn y0 i o (by omega)
      exact A.rl B (T m0 t0 z0 y0 i (by omega) i1 (by omega) e0 ey nv (A.mat B M) (B.gt gt))
/-- The labels in a copy whose first row keeps kind and label. -/
theorem Cop.labels (C : CoreL W g n) (X : Cop g h st en n d) (sim : Sim (g st) (h (n+1))) (a : st ≤ m) (b : m < en) (e : h (m+d) = S t z) :
    ∃ t0 z0, g m = S t0 z0 ∧ (t = t0 ∧ t0 < st ∨ st ≤ t0 ∧ t = t0+d) ∧ (t0 = st → (∃ x, g st = K x) → h (n+1) = g st) := by
  have G := C.good; have le := X.le; have three := X.three
  have key : (∃ x, g st = K x) → h (n+1) = g st := fun ⟨x,e⟩ => (sim.to_K e).trans e.symm
  rcases a.eq_or_lt with rfl|a
  · rw [X.sh] at e
    obtain ⟨x,e'⟩ := sim.inv_S e
    have := ref_S G (by omega) (by omega) e'
    exact ⟨t,x,e',.inl ⟨rfl,by omega⟩,fun _ => key⟩
  · rw [X.new m a b] at e
    obtain ⟨y,x,e1,rfl,_⟩ := up_S e
    refine ⟨y,x,e1,?_,fun _ => key⟩
    rcases Nat.lt_or_ge y st with w|w
    · exact .inl ⟨up_lt w,w⟩
    · exact .inr ⟨w,up_ge w⟩
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.HL.cop
