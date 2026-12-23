import LogicUnity.CrossRepo.RoadCrossRootOpsEdgeStep
/-!
# CROSS-ROOT: standard sequences

A tape is read as a sequence of pairs: the depth `e n` of row `n` in the tree of references and a number `l n` for its kind. Later rows with larger depth, up to the first row of depth at most `e n`, form the subtree of row `n`.
* `Cd e l p q`: the rows `p < q` have the same number, no row between them is less deep than `p`, and the rows on the path to `q` have no smaller number.
* `SL e l n`: for the first `n` rows: siblings do not increase in their numbers (`sib`), and if `Cd e l p q`, then the subtree of `q` is not larger than the subtree of `p` in the lexicographic order (`std`).
* **`SL.copy`**: if a block of rows is copied to the end, moved down by a constant depth, and its first row is smaller than a row that could stand there, then `SL` is kept.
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
variable {e l e' l' : ℕ → ℕ} {n m p q i j r c d st en : ℕ}

/-- The subtree of `q` has to be compared with that of `p`. -/
structure Cd (e l : ℕ → ℕ) (p q : ℕ) : Prop where
  num : l p = l q
  low : ∀ r, p < r → r < q → e p ≤ e r
  le : e p ≤ e q
  path : ∀ r, p < r → r < q → (∀ r', r < r' → r' ≤ q → e r < e r') → l q ≤ l r
/-- The two subtrees agree before offset `i`. -/
def Mat (e l : ℕ → ℕ) (p q i : ℕ) : Prop := ∀ j, 1 ≤ j → j < i → e (q+j)+e p = e (p+j)+e q ∧ l (q+j) = l (p+j) ∧ e q < e (q+j)
/-- The laws on the first `n` rows. -/
structure SL (e l : ℕ → ℕ) (n : ℕ) : Prop where
  sib : ∀ p q, 3 ≤ p → p < q → q ≤ n → (∀ r, p < r → r < q → e p ≤ e r) → e p = e q → l q ≤ l p
  std : ∀ p q i, 3 ≤ p → p < q → 1 ≤ i → q+i ≤ n → Cd e l p q → Mat e l p q i → e q < e (q+i) →
    e (q+i)+e p < e (p+i)+e q ∨ e (q+i)+e p = e (p+i)+e q ∧ l (q+i) ≤ l (p+i)

theorem SL.pre (H : SL e l n) (a : m ≤ n) : SL e l m :=
  ⟨fun p q x y z => H.sib p q x y (by omega),fun p q i x y z w => H.std p q i x y z (by omega)⟩
theorem SL.congr (H : SL e l n) (E : ∀ i, 3 ≤ i → i ≤ n → e' i = e i ∧ l' i = l i) : SL e' l' n := by
  refine ⟨fun p q x y z u v => ?_,fun p q i x y z w C M k => ?_⟩
  · rw [(E p x (by omega)).2,(E q (by omega) z).2]
    refine H.sib p q x y z (fun r a b => ?_) (by rw [← (E p x (by omega)).1,← (E q (by omega) z).1]; exact v)
    have := u r a b; rwa [(E p x (by omega)).1,(E r (by omega) (by omega)).1] at this
  · have ep := E p x (by omega); have eq := E q (by omega) (by omega)
    rw [ep.1,eq.1,(E (q+i) (by omega) w).1,(E (p+i) (by omega) (by omega)).1,(E (q+i) (by omega) w).2,(E (p+i) (by omega) (by omega)).2]
    refine H.std p q i x y z w ⟨by rw [← ep.2,← eq.2]; exact C.num,fun r a b => ?_,by rw [← ep.1,← eq.1]; exact C.le,fun r a b f => ?_⟩ (fun j a b => ?_)
      (by rw [← eq.1,← (E (q+i) (by omega) w).1]; exact k)
    · have := C.low r a b; rwa [ep.1,(E r (by omega) (by omega)).1] at this
    · have := C.path r a b fun r' a' b' => by rw [(E r (by omega) (by omega)).1,(E r' (by omega) (by omega)).1]; exact f r' a' b'
      rwa [eq.2,(E r (by omega) (by omega)).2] at this
    · have := M j a b
      rwa [ep.1,eq.1,(E (q+j) (by omega) (by omega)).1,(E (p+j) (by omega) (by omega)).1,(E (q+j) (by omega) (by omega)).2,(E (p+j) (by omega) (by omega)).2] at this

/-- **The copy of a block.** Row `n+1` is replaced by the rows `st, …, en-1`, moved down by `c`. -/
theorem SL.copy (H : SL e l n) (s3 : 3 ≤ st) (se : st < en) (en1 : en ≤ n+1) (sh : st+d = n+1)
    (old : ∀ i, 3 ≤ i → i ≤ n → e' i = e i ∧ l' i = l i) (new : ∀ i, st ≤ i → i < en → e' (i+d) = e i+c ∧ l' (i+d) = l i)
    (hv : ∀ p q i, 3 ≤ p → p < q → q ≤ n → q+i = n+1 → Cd e l p q → Mat e l p q i → e q < e st+c →
      e st+c+e p < e (p+i)+e q ∨ e st+c+e p = e (p+i)+e q ∧ l st < l (p+i))
    (h1 : ∀ r, st < r → r ≤ n → e st ≤ e r) (h3 : ∀ r, st < r → r < en → e st < e r)
    (h2 : ∀ p, st < p → p ≤ n → (∀ r, p < r → r ≤ n → e p ≤ e r) → e p = e st+c → l st ≤ l p)
    (hc : ∀ p q, st < p → p ≤ n → (∀ r, p < r → r ≤ n → e p ≤ e r) → e p ≤ e st+c → st ≤ q → q < en → l p = l q → l q ≤ l st →
      (∀ r, p < r → r ≤ n → (∀ r', r < r' → r' ≤ n → e r < e r') → e r < e st+c → l q ≤ l r) →
      ∀ j, p+j ≤ n+(en-st) → e' (p+j) = e' (st+j) ∧ l' (p+j) = l' (st+j)) : SL e' l' (n+(en-st)) := by
  have blk : ∀ m, n < m → m ≤ n+(en-st) → ∃ i, st ≤ i ∧ i < en ∧ m = i+d := fun m a b => ⟨m-d,by omega,by omega,by omega⟩
  have n1 := new st le_rfl se
  rw [sh] at n1
  constructor
  · intro p q p3 pq qn low epq
    rcases Nat.lt_or_ge n q with c1|c1
    swap
    · rw [(old p (by omega) (by omega)).2,(old q (by omega) c1).2]
      refine H.sib p q p3 pq (by omega) (fun r a b => ?_) (by rw [← (old p (by omega) (by omega)).1,← (old q (by omega) c1).1]; exact epq)
      have := low r a b; rwa [(old p (by omega) (by omega)).1,(old r (by omega) (by omega)).1] at this
    obtain ⟨q0,a1,a2,rfl⟩ := blk q c1 qn
    rcases Nat.lt_or_ge n p with c2|c2
    · obtain ⟨p0,b1,b2,rfl⟩ := blk p c2 (by omega)
      rw [(new p0 b1 b2).2,(new q0 a1 a2).2]
      rw [(new p0 b1 b2).1,(new q0 a1 a2).1] at epq
      refine H.sib p0 q0 (by omega) (by omega) (by omega) (fun r a b => ?_) (by omega)
      have := low (r+d) (by omega) (by omega)
      rw [(new p0 b1 b2).1,(new r (by omega) (by omega)).1] at this; omega
    · have ep := old p (by omega) c2
      rw [(new q0 a1 a2).1,ep.1] at epq
      rw [(new q0 a1 a2).2,ep.2]
      have low' : ∀ r, p < r → r ≤ n → e p ≤ e r := fun r a b => by
        have := low r a (by omega); rwa [ep.1,(old r (by omega) b).1] at this
      rcases a1.eq_or_lt with rfl|a1
      · rcases Nat.lt_trichotomy p st with v|rfl|v
        · have := low' st v (by omega)
          exact H.sib p st p3 v (by omega) (fun r a b => low' r a (by omega)) (by omega)
        · exact le_rfl
        · exact h2 p v c2 low' (by omega)
      · have := h3 q0 a1 a2
        have := low (n+1) (by omega) (by omega)
        rw [n1.1,ep.1] at this; omega
  · intro p q i p3 pq i1 qi C M gt
    rcases Nat.lt_or_ge n (q+i) with c0|c0
    swap
    · -- everything is old
      have K : SL e' l' n := H.congr fun i a b => old i a b
      exact K.std p q i p3 pq i1 c0 C M gt
    rcases Nat.lt_or_ge n q with c1|c1
    swap
    · -- the subtree of `q` reaches the new part
      have eq := old q (by omega) c1; have ep := old p (by omega) (by omega)
      obtain ⟨i0,hi⟩ : ∃ i0, q+i0 = n+1 := ⟨n+1-q,by omega⟩
      have i01 : 1 ≤ i0 := by omega
      have ei := old (p+i0) (by omega) (by omega)
      have C' : Cd e l p q := ⟨by rw [← ep.2,← eq.2]; exact C.num,fun r a b => by
          have := C.low r a b; rwa [ep.1,(old r (by omega) (by omega)).1] at this,by rw [← ep.1,← eq.1]; exact C.le,fun r a b f => by
          have := C.path r a b fun r' a' b' => by rw [(old r (by omega) (by omega)).1,(old r' (by omega) (by omega)).1]; exact f r' a' b'
          rwa [eq.2,(old r (by omega) (by omega)).2] at this⟩
      have M' : Mat e l p q i0 := fun j a b => by
        have := M j a (by omega)
        rwa [ep.1,eq.1,(old (q+j) (by omega) (by omega)).1,(old (p+j) (by omega) (by omega)).1,(old (q+j) (by omega) (by omega)).2,(old (p+j) (by omega) (by omega)).2] at this
      have S := hv p q i0 p3 pq c1 hi C' M'
      rcases Nat.lt_or_ge i0 i with c2|c2
      · exfalso
        have := M i0 i01 c2
        rw [hi,n1.1,n1.2,ep.1,eq.1,ei.1,ei.2] at this
        have := S (by omega)
        omega
      · obtain rfl : i = i0 := by omega
        rw [hi,n1.1,n1.2,ep.1,eq.1,ei.1,ei.2]
        rw [hi,n1.1,eq.1] at gt
        have := S (by omega)
        omega
    obtain ⟨q0,a1,a2,rfl⟩ := blk q c1 (by omega)
    have eq := new q0 a1 a2
    have eqj : ∀ j, q0+j < en → e' (q0+d+j) = e (q0+j)+c ∧ l' (q0+d+j) = l (q0+j) := fun j a => by
      rw [show q0+d+j = q0+j+d by omega]; exact new _ (by omega) a
    have qi' : q0+i < en := by omega
    rcases Nat.lt_or_ge n p with c2|c2
    · -- both rows are new
      obtain ⟨p0,b1,b2,rfl⟩ := blk p c2 (by omega)
      have ep := new p0 b1 b2
      have epj : ∀ j, p0+j < en → e' (p0+d+j) = e (p0+j)+c ∧ l' (p0+d+j) = l (p0+j) := fun j a => by
        rw [show p0+d+j = p0+j+d by omega]; exact new _ (by omega) a
      have S := H.std p0 q0 i (by omega) (by omega) i1 (by omega) ⟨by rw [← ep.2,← eq.2]; exact C.num,fun r a b => by
          have := C.low (r+d) (by omega) (by omega); rw [ep.1,(new r (by omega) (by omega)).1] at this; omega,by
          have := C.le; rw [ep.1,eq.1] at this; omega,fun r a b f => by
          have := C.path (r+d) (by omega) (by omega) fun r' a' b' => by
            obtain ⟨x,rfl⟩ : ∃ x, r' = x+d := ⟨r'-d,by omega⟩
            rw [(new r (by omega) (by omega)).1,(new x (by omega) (by omega)).1]
            have := f x (by omega) (by omega); omega
          rwa [eq.2,(new r (by omega) (by omega)).2] at this⟩ (fun j a b => by
          have := M j a b
          rw [ep.1,eq.1,(eqj j (by omega)).1,(epj j (by omega)).1,(eqj j (by omega)).2,(epj j (by omega)).2] at this; omega) (by
          rw [eq.1,(eqj i (by omega)).1] at gt; omega)
      rw [ep.1,eq.1,(eqj i (by omega)).1,(epj i (by omega)).1,(eqj i (by omega)).2,(epj i (by omega)).2]
      omega
    · -- `p` is old and `q` is new
      have ep := old p (by omega) c2
      have low' : ∀ r, p < r → r ≤ n → e p ≤ e r := fun r a b => by
        have := C.low r a (by omega); rwa [ep.1,(old r (by omega) b).1] at this
      have top : e p ≤ e st+c := by
        rcases a1.eq_or_lt with rfl|a1
        · have := C.le; rw [ep.1,eq.1] at this; exact this
        · have := C.low (n+1) (by omega) (by omega); rwa [n1.1,ep.1] at this
      have ql : l q0 ≤ l st := by
        rcases a1.eq_or_lt with rfl|a1
        · exact le_rfl
        · have := C.path (n+1) (by omega) (by omega) fun r' a' b' => by
            obtain ⟨x,rfl⟩ : ∃ x, r' = x+d := ⟨r'-d,by omega⟩
            rw [n1.1,(new x (by omega) (by omega)).1]
            have := h3 x (by omega) (by omega); omega
          rwa [eq.2,n1.2] at this
      -- it is enough to have `p ≤ st`
      have main : ∀ p, 3 ≤ p → p ≤ st → l p = l q0 → (∀ r, p < r → r ≤ n → e p ≤ e r) →
          (∀ r, p < r → r < st → (∀ r', r < r' → r' ≤ q0 → e r < e r') → l q0 ≤ l r) →
          (∀ j, 1 ≤ j → j < i → e (q0+j)+c+e p = e (p+j)+(e q0+c) ∧ l (q0+j) = l (p+j) ∧ e q0 < e (q0+j)) →
          e (q0+i)+c+e p < e (p+i)+(e q0+c) ∨ e (q0+i)+c+e p = e (p+i)+(e q0+c) ∧ l (q0+i) ≤ l (p+i) := by
        intro p p3 ps pl lw pt mt
        rcases (ps.trans a1).eq_or_lt with v|v
        · subst v; right; exact ⟨by omega,le_rfl⟩
        · have g : e q0 < e (q0+i) := by rw [eq.1,(eqj i (by omega)).1] at gt; omega
          have := H.std p q0 i p3 v i1 (by omega) ⟨pl,fun r a b => lw r a (by omega),lw q0 v (by omega),fun r a b f => by
              rcases Nat.lt_or_ge r st with w|w
              · exact pt r a w f
              · have := C.path (r+d) (by omega) (by omega) fun r' a' b' => by
                  obtain ⟨x,rfl⟩ : ∃ x, r' = x+d := ⟨r'-d,by omega⟩
                  rw [(new r (by omega) (by omega)).1,(new x (by omega) (by omega)).1]
                  have := f x (by omega) (by omega); omega
                rwa [eq.2,(new r (by omega) (by omega)).2] at this⟩ (fun j a b => by have := mt j a b; omega) g
          omega
      have lpq : l p = l q0 := by rw [← ep.2,← eq.2]; exact C.num
      rcases Nat.lt_or_ge st p with v|v
      · -- `p` behaves like `st`
        have K := hc p q0 v c2 low' top a1 a2 lpq ql fun r a b f g => by
          have := C.path r a (by omega) fun r' a' b' => by
            rw [(old r (by omega) b).1]
            rcases Nat.lt_or_ge n r' with w|w
            · obtain ⟨x,x1,x2,rfl⟩ := blk r' w (by omega)
              rw [(new x x1 x2).1]
              rcases x1.eq_or_lt with rfl|x1
              · exact g
              · have := h3 x x1 x2; omega
            · rw [(old r' (by omega) w).1]; exact f r' a' w
          rwa [eq.2,(old r (by omega) b).2] at this
        have K0 := K 0 (by omega)
        rw [Nat.add_zero,Nat.add_zero,ep.1,ep.2,(old st (by omega) (by omega)).1,(old st (by omega) (by omega)).2] at K0
        have R := main st s3 le_rfl (by omega) h1 (fun r a b => by omega) (fun j a b => by
          have := M j a b
          rw [(eqj j (by omega)).1,(eqj j (by omega)).2,eq.1,ep.1,(K j (by omega)).1,(K j (by omega)).2,(old (st+j) (by omega) (by omega)).1,(old (st+j) (by omega) (by omega)).2] at this
          omega)
        rw [(eqj i qi').1,(eqj i qi').2,eq.1,ep.1,(K i (by omega)).1,(K i (by omega)).2,(old (st+i) (by omega) (by omega)).1,(old (st+i) (by omega) (by omega)).2]
        omega
      · have R := main p p3 v lpq low' (fun r a b f => by
          have := C.path r a (by omega) fun r' a' b' => by
            rw [(old r (by omega) (by omega)).1]
            have rs : e r < e st := f st b a1
            rcases Nat.lt_or_ge n r' with w|w
            · obtain ⟨x,x1,x2,rfl⟩ := blk r' w (by omega)
              rw [(new x x1 x2).1]
              rcases x1.eq_or_lt with rfl|x1
              · omega
              · have := h3 x x1 x2; omega
            · rw [(old r' (by omega) w).1]
              rcases Nat.lt_or_ge st r' with w'|w'
              · have := h1 r' w' w; omega
              · exact f r' a' (by omega)
          rwa [eq.2,(old r (by omega) (by omega)).2] at this) (fun j a b => by
          have := M j a b
          rw [(eqj j (by omega)).1,(eqj j (by omega)).2,eq.1,ep.1,(old (p+j) (by omega) (by omega)).1,(old (p+j) (by omega) (by omega)).2] at this
          omega)
        rw [(eqj i qi').1,(eqj i qi').2,eq.1,ep.1,(old (p+i) (by omega) (by omega)).1,(old (p+i) (by omega) (by omega)).2]
        omega
/-- The condition on the new row, if there was a larger row at its place. -/
theorem SL.virt {x y : ℕ} (H : SL e l (n+1)) (less : x < e (n+1) ∨ x = e (n+1) ∧ y < l (n+1)) :
    ∀ p q i, 3 ≤ p → p < q → q ≤ n → q+i = n+1 → Cd e l p q → Mat e l p q i → e q < x →
      x+e p < e (p+i)+e q ∨ x+e p = e (p+i)+e q ∧ y < l (p+i) := fun p q i p3 pq qn hi C M g => by
  have := H.std p q i p3 pq (by omega) (by omega) C M (by rw [hi]; omega)
  rw [hi] at this; omega
/-- The last row may be replaced by one with a smaller number. -/
theorem SL.lower (H : SL e l (n+1)) (old : ∀ i, 3 ≤ i → i ≤ n → e' i = e i ∧ l' i = l i) (e1 : e' (n+1) = e (n+1)) (l1 : l' (n+1) ≤ l (n+1)) : SL e' l' (n+1) := by
  have ea : ∀ i, 3 ≤ i → i ≤ n+1 → e' i = e i := fun i a b => by
    rcases b.eq_or_lt with rfl|b
    · exact e1
    · exact (old i a (by omega)).1
  have K : SL e' l' n := (H.pre (Nat.le_succ n)).congr fun i a b => old i a b
  constructor
  · intro p q x y z u v
    rcases z.eq_or_lt with rfl|z
    · have := H.sib p _ x y le_rfl (fun r a b => by have := u r a b; rwa [ea _ (by omega) (by omega),ea _ (by omega) (by omega)] at this) (by rw [← ea _ (by omega) (by omega),← ea _ (by omega) le_rfl]; exact v)
      rw [(old p (by omega) (by omega)).2]; omega
    · exact K.sib p q x y (by omega) u v
  · intro p q i x y z w C M g
    rcases w.eq_or_lt with w|w
    · have qn : q ≤ n := by omega
      have C' : Cd e l p q := ⟨by rw [← (old p (by omega) (by omega)).2,← (old q (by omega) qn).2]; exact C.num,fun r a b => by
          have := C.low r a b; rwa [ea _ (by omega) (by omega),ea _ (by omega) (by omega)] at this,by rw [← ea p (by omega) (by omega),← ea q (by omega) (by omega)]; exact C.le,fun r a b f => by
          have := C.path r a b fun r' a' b' => by rw [ea _ (by omega) (by omega),ea _ (by omega) (by omega)]; exact f r' a' b'
          rwa [(old q (by omega) qn).2,(old r (by omega) (by omega)).2] at this⟩
      have := H.std p q i x y z (by omega) C' (fun j a b => by
        have := M j a b
        rwa [ea _ (by omega) (by omega),ea _ (by omega) (by omega),ea _ (by omega) (by omega),ea _ (by omega) (by omega),(old (q+j) (by omega) (by omega)).2,(old (p+j) (by omega) (by omega)).2] at this) (by
        rw [← ea q (by omega) (by omega),← ea (q+i) (by omega) (by omega)]; exact g)
      rw [ea _ (by omega) (by omega),ea _ (by omega) (by omega),ea _ (by omega) (by omega),ea _ (by omega) (by omega),(old (p+i) (by omega) (by omega)).2,w]
      rw [w] at this; omega
    · exact K.std p q i x y z (by omega) C M g
/-- One row more, when no earlier row has to be compared with the last two rows. -/
theorem SL.snoc (H : SL e l n) (n1 : 1 ≤ n) (up : e (n+1) = e n+1) (nc : ∀ p, 3 ≤ p → p < n → ¬ Cd e l p n)
    (nm : ∀ p q i, 3 ≤ p → p < q → 1 ≤ i → q+i = n → Cd e l p q → Mat e l p q (i+1) → False) : SL e l (n+1) := by
  constructor
  · intro p q x y z u v
    rcases z.eq_or_lt with rfl|z
    · exfalso
      rcases (Nat.lt_succ_iff.mp y).eq_or_lt with rfl|y
      · omega
      · have := u n y (by omega); omega
    · exact H.sib p q x y (by omega) u v
  · intro p q i x y z w C M g
    rcases w.eq_or_lt with w|w
    · exfalso
      rcases (show q ≤ n by omega).eq_or_lt with rfl|qn
      · exact nc p x y C
      · obtain ⟨j,rfl⟩ : ∃ j, i = j+1 := ⟨i-1,by omega⟩
        exact nm p q j x y (by omega) (by omega) C M
    · exact H.std p q i x y z (by omega) C M g
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Nest.SL.copy
