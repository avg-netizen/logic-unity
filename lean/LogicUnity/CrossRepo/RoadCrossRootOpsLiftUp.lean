import LogicUnity.CrossRepo.RoadCrossRootOpsLiftStep
import LogicUnity.CrossRepo.RoadCrossRootOpsNestEmb
/-!
# CROSS-ROOT: what stands above a row is not larger than what stands above an earlier row of smaller number

* `Le e l n p q`: the rows of the subtree of `q` without its root are not larger, in the lexicographic order, than those of `p`.
* `Cu e l p q`: `p < q`, the number of `p` is at least 1 and at most that of `q`, no row between them is less deep than `p`, and no row on the way to `q` has a smaller number than `p`.
* **`LiftL.su`**: on a tape without a row `V`, `Cu` implies `Le`. For equal numbers this is `SL.std`; the new cases use the law for the rows `S` and, for the rows `K` and `F`, that their number is the largest.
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
variable {e l e' l' : ℕ → ℕ} {n m p q r w i j M : ℕ}

/-- The subtree of `q` without its root is not larger than that of `p`. -/
def Le (e l : ℕ → ℕ) (n p q : ℕ) : Prop := ∀ i, 1 ≤ i → q+i ≤ n → Mat e l p q i → e q < e (q+i) → Rl e l p q i
theorem Le.trans (A : Le e l n p r) (B : Le e l n r q) (rq : r ≤ q) : Le e l n p q := fun i i1 qi N gt => by
  have key : ∀ j, j ≤ i → Mat e l p r j ∧ Mat e l r q j := by
    intro j
    induction j with
    | zero => exact fun _ => ⟨fun j a b => by omega,fun j a b => by omega⟩
    | succ j ih =>
      intro ji
      obtain ⟨X,Y⟩ := ih (by omega)
      rcases Nat.eq_zero_or_pos j with rfl|j1
      · exact ⟨fun j a b => by omega,fun j a b => by omega⟩
      have n0 := N j j1 (by omega)
      have b := B j j1 (by omega) Y n0.2.2
      unfold Rl at b
      have a := A j j1 (by omega) X (by omega)
      unfold Rl at a
      refine ⟨fun k a' b' => ?_,fun k a' b' => ?_⟩ <;> rcases (show k ≤ j by omega).eq_or_lt with rfl|c
      · omega
      · exact X k a' c
      · omega
      · exact Y k a' c
  obtain ⟨X,Y⟩ := key i le_rfl
  have b := B i i1 qi Y gt
  unfold Rl at b
  have a := A i i1 (by omega) X (by omega)
  unfold Rl at a ⊢; omega
/-- The rows `p < q` have to be compared, also if the number of `q` is larger. -/
structure Cu (e l : ℕ → ℕ) (p q : ℕ) : Prop where
  one : 1 ≤ l p
  num : l p ≤ l q
  low : ∀ r, p < r → r < q → e p ≤ e r
  le : e p ≤ e q
  path : ∀ r, p < r → r < q → (∀ r', r < r' → r' ≤ q → e r < e r') → l p ≤ l r
theorem SL.le (H : SL e l n) (p3 : 3 ≤ p) (pq : p < q) (C : Cd e l p q) : Le e l n p q := fun i i1 qi N gt => H.std p q i p3 pq i1 qi C N gt

/-- The first row above the first child of `w` stands higher than the second child of `q` can. -/
theorem SL.chain (H : SL e l n) (G : Gr e n) (top : ∀ i, 3 ≤ i → i ≤ n → l i ≤ M) (w2 : 2 ≤ w) (P : Par e w q) (lq : l q = M)
    (e1 : e (w+1) = e w+1) (l1 : l (w+1) = M) (i2 : 2 ≤ i) (qi : q+i ≤ n) (N : Mat e l w q i) (dp : ∀ j, 2 ≤ j → j < i → e q+1 < e (q+j)) (eq1 : e (q+1) = e q+1) :
    e w+1 < e (w+i) := by
  have wq := P.1; have dq := P.2.1
  rcases (show w+1 ≤ q by omega).eq_or_lt with rfl|c
  · rcases i2.eq_or_lt with rfl|c
    · rw [show w+2 = w+1+1 by omega]; omega
    · have := dp (i-1) (by omega) (by omega); rw [show w+1+(i-1) = w+i by omega] at this; omega
  have L := H.le (p:=w+1) (q:=q) (by omega) c ⟨by omega,fun r u v => by have := P.2.2 r (by omega) (by omega); omega,by omega,fun r u v h => by
    have := h q v le_rfl; have := P.2.2 r (by omega) (by omega); omega⟩
  have key : ∀ j, j < i → ∀ k ≤ j, e (w+1+k) = e (w+1)+k ∧ l (w+1+k) = M := by
    intro j
    induction j with
    | zero => intro _ k hk; obtain rfl : k = 0 := by omega
              exact ⟨rfl,l1⟩
    | succ j ih =>
      intro ji k hk
      have I := ih (by omega)
      rcases hk.eq_or_lt with rfl|hk
      swap
      · exact I k (by omega)
      have shift : ∀ k, 1 ≤ k → k ≤ j+1 → e (q+k) = e q+k ∧ l (q+k) = M := fun k a b => by
        have a1 := N k a (by omega); have a2 := I (k-1) (by omega)
        rw [show w+1+(k-1) = w+k by omega] at a2; omega
      have R := L (j+1) (by omega) (by omega) (fun k a b => by
        have a1 := shift k a (by omega); have a2 := I k (by omega); omega) (by have := shift (j+1) (by omega) le_rfl; omega)
      have a1 := shift (j+1) (by omega) le_rfl
      have a2 := G.one (w+1+j) (by omega) (by omega)
      have a3 := I j le_rfl
      have a4 := top (w+1+(j+1)) (by omega) (by omega)
      unfold Rl at R
      rw [show w+1+j+1 = w+1+(j+1) by omega] at a2; omega
  have := (key (i-1) (by omega) (i-1) le_rfl).1
  rw [show w+1+(i-1) = w+i by omega] at this; omega

/-- A child with the largest number. -/
theorem SL.child (H : SL e l n) (G : Gr e n) (top : ∀ i, 3 ≤ i → i ≤ n → l i ≤ M) (w2 : 2 ≤ w) (P : Par e w q) (lq : l q = M) : Le e l n w q := by
  intro i i1 qi N gt
  have wq := P.1; have dq := P.2.1
  have e1 : e (w+1) = e w+1 := by have := G.one w w2 (by omega); have := P.2.2 (w+1) (by omega) (by omega); omega
  have l1 : l (w+1) = M := by
    have a := top (w+1) (by omega) (by omega)
    rcases (show w+1 ≤ q by omega).eq_or_lt with c|c
    · rwa [c]
    · have := H.sib (w+1) q (by omega) c (by omega) (fun r u v => by have := P.2.2 r (by omega) (by omega); omega) (by omega); omega
  have eq1 : e (q+1) = e q+1 := by
    have := G.one q (by omega) (by omega)
    rcases i1.eq_or_lt with rfl|c
    · omega
    · have := (N 1 le_rfl c).2.2; omega
  unfold Rl
  rcases i1.eq_or_lt with rfl|i2
  · right; exact ⟨by omega,by rw [l1]; exact top _ (by omega) qi⟩
  by_cases dp : ∀ j, 2 ≤ j → j < i → e q+1 < e (q+j)
  swap
  · -- a second child of `q` before offset `i`
    exfalso
    classical
    push Not at dp
    obtain ⟨a,b,c⟩ := Nat.find_spec dp
    have mn := fun j => Nat.find_min dp (m:=j)
    set j0 := Nat.find dp
    have := H.chain G top w2 P lq e1 l1 a (by omega) (fun j u v => N j u (by omega)) (fun j u v => by
      by_contra c0; exact mn j v ⟨u,by omega,by omega⟩) eq1
    have := N j0 (by omega) b; omega
  rcases Nat.lt_or_ge (e q+1) (e (q+i)) with c|c
  · have S := H.std (w+1) (q+1) (i-1) (by omega) (by omega) (by omega) (by omega) ⟨by have := (N 1 le_rfl i2).2.1; omega,fun r u v => by
        rcases (show r ≤ q by omega).eq_or_lt with rfl|c
        · omega
        · have := P.2.2 r (by omega) (by omega); omega,by omega,fun r u v h => by
        rcases (show r ≤ q by omega).eq_or_lt with rfl|c
        · rw [lq]; exact top _ (by omega) (by omega)
        · have := h q c (by omega); have := P.2.2 r (by omega) (by omega); omega⟩ (fun j a b => by
          have := N (j+1) (by omega) (by omega)
          have := dp (j+1) (by omega) (by omega)
          rw [show q+1+j = q+(j+1) by omega,show w+1+j = w+(j+1) by omega]; omega) (by rw [show q+1+(i-1) = q+i by omega]; omega)
    rw [show q+1+(i-1) = q+i by omega,show w+1+(i-1) = w+i by omega] at S; omega
  · have := H.chain G top w2 P lq e1 l1 i2 qi N dp eq1; omega
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open Kd
open Nest (Cd Mat SL Rl Cu Par Gr)
variable {g h : ℕ → Kd} {k k' : Kd} {n m a b c d p q r s t y z x l i W : ℕ}

theorem CoreL.num_le (C : CoreL W g n) (a : 1 ≤ i) (b : i ≤ n) : num W g i ≤ W+2 := by
  cases e : g i with
  | S s x => have := C.top a b e; omega
  | V => exact absurd e (C.noV _ a b)
  | _ => unfold num; rw [e] <;> dsimp only <;> omega

/-- **What stands above a row is not larger than what stands above an earlier row of at most its number.** -/
theorem LiftL.su (T : LiftL W g n) (C : CoreL W g n) (p3 : 3 ≤ p) : ∀ q, p < q → q ≤ n → Cu (dep g) (num W g) p q → Nest.Le (dep g) (num W g) n p q := by
  have G := C.good
  have H := T.nest.std
  have Gd := C.dp.gr
  intro q
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro pq qn Cp
  rcases Cp.num.eq_or_lt with nq|nq
  · exact H.le p3 pq ⟨nq,Cp.low,Cp.le,fun r u v h => nq ▸ Cp.path r u v h⟩
  have one := Cp.one
  -- below a row `w` on the way to `q`
  have down : ∀ w, p < w → w < q → (∀ r, w < r → r ≤ q → dep g w < dep g r) → Cu (dep g) (num W g) p w := fun w a b h =>
    ⟨one,Cp.path w a b h,fun r u v => Cp.low r u (by omega),Cp.low w a b,fun r u v h' => Cp.path r u (by omega) fun r' u' v' => by
      rcases Nat.lt_or_ge w r' with c|c
      · have := h' w v le_rfl; have := h r' c v'; omega
      · exact h' r' u' c⟩
  have large : num W g q = W+2 → Nest.Le (dep g) (num W g) n p q := fun lq => by
    obtain ⟨w,w2,P,_⟩ := Gd.par (by omega) qn
    have wq := P.1
    have S := H.child Gd (fun i a b => C.num_le (by omega) b) w2 P lq
    rcases Nat.lt_trichotomy w p with c|rfl|c
    · exfalso
      have a := P.2.2 p c pq.le; have b := P.2.1; have d := Cp.le
      have := H.sib p q p3 pq qn Cp.low (by omega); omega
    · exact S
    · exact (ih w wq c (by omega) (down w c wq P.2.2)).trans S wq.le
  cases e : g q with
  | B => have : num W g q = 0 := by unfold num; rw [e]
         omega
  | R => rw [num_R e] at nq; omega
  | N a => rw [num_N e] at nq; omega
  | V => exact absurd e (C.noV _ (by omega) qn)
  | K a => exact large (num_K e)
  | F a => exact large (num_F e)
  | S t z =>
    obtain ⟨t3,tz,zq,⟨y,ty,nf⟩,o,_⟩ := (law_S e).mp (G q (by omega) (by omega))
    have ry := ref_K G (by omega) (by omega) ty
    have S : Nest.Le (dep g) (num W g) n y q := fun i i1 qi N gt => T.hl q t z y i (by omega) i1 qi e ty (C.noV _ (by omega) (by omega)) N gt
    have hn := C.head_num t3 (by omega) ty nf
    have nS := num_S (W:=W) e
    have Dt := dep_ov (g:=g) (st:=t) (m:=q) fun i a b => ⟨by
      rcases b.eq_or_lt with rfl|b
      · rw [pt_S e]; omega
      · exact o i a (by omega),pt_lt (G i (by omega) (by omega)) (by omega)⟩
    have Dy := C.deep (m:=t) (by omega) (by omega) (z:=y) (by rw [ty]; rfl)
    have dt : dep g t = dep g y+1 := by rw [dep_succ (by rw [pt_K ty]; omega),pt_K ty]
    have D : ∀ r, y < r → r ≤ q → dep g y < dep g r := fun r a b => by
      rcases Nat.lt_or_ge t r with c|c
      · have := Dt r c b; omega
      · exact Dy r a c
    have pt' : p < t := by
      rcases Nat.lt_trichotomy p t with c|rfl|c
      · exact c
      · have := C.num_le (i:=q) (by omega) qn; rw [num_K ty] at nq; omega
      · have := T.nest.wl q t z (by omega) qn e p c pq fun r a b => by
          rcases b.eq_or_lt with rfl|b
          · exact Cp.le
          · exact Cp.low r a b
        omega
    have py : p ≤ y := by
      by_contra c
      have := num_K (W:=W) (C.kids (by omega) (by omega) ty (by omega) pt' (by have := Cp.low t pt' (by omega); omega))
      have := C.num_le (i:=q) (by omega) qn; omega
    rcases py.eq_or_lt with rfl|py
    · exact S
    · exact (ih y (by omega) py (by omega) (down y py (by omega) D)).trans S (by omega)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.LiftL.su
