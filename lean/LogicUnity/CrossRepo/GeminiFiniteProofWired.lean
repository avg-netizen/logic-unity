import LogicUnity.CrossRepo.GeminiFiniteProofL1
import LogicUnity.CrossRepo.GeminiFiniteProofS2
import LogicUnity.CrossRepo.GeminiFiniteProofL2
import LogicUnity.CrossRepo.RoadFiniteProofUpChain

/-!
# FINITE PROOF: Unconditional Rank-Free Wiring of L1, S2/(8b), L2, and the Full Tree-to-Code Chain

Wires together Gemini Web's three rank-free Lean modules:
- `GeminiFiniteProofL1` (`NOTE.md` §5: comparator total preorder `CmpPreorder` and subterm bounds),
- `GeminiFiniteProofS2` (`CLOSE.md` §1 / `UPPER.md` §4: `(S2)` and print-then-compile `(8b)` under `HeredPairwise`),
- `GeminiFiniteProofL2` (`NOTE.md` §6: `L2` and `wo_of_tape_wqo_rankfree` parameterized on `CmpPreorder` and `RealizeRoundtrip`),

together with `RoadFiniteProofUpChain` (the pullback arrows from `Four.Emb`), yielding the
unconditional rank-free chain:
`WQO(Four.Emb)` ⇒ `WQO(Mixed.Cover)` ⇒ `WQO(Parse.covers)` ⇒ `¬ ∃ descending QiCode`.

None of these proofs use the `Mixed`/`Expr` ordinal rank tower (`K = Ordinal`, `Jumps`,
`Expr.val`, `cnfVal`, `Mixed.rank`, `HasRankRaw`, `cmpExpr_spec`, `cmpFuel_correct`,
`toExpr_spec`, `Parse.covers_mono`, `qiWellOrder`). As noted in `GeminiFiniteProofL1`,
`GeminiFiniteProofS2`, and `GeminiFiniteProofL2`, the only occurrences of `Ordinal` in the
imported proofs are isolated `< ε₀` Mathlib `NONote.repr` lemmas (`LinearOrder NONote` and
elementary Cantor-normal-form arithmetic).
-/

namespace LogicUnity.CrossRepo.GeminiFiniteProofWired

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.PointerCover.Stack
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed
open LogicUnity.CrossRepo.PointerCover.Stack.Mixed.Normal
open LogicUnity.CrossRepo.BOPath.Above.Product
open LogicUnity.CrossRepo.RoadFiniteProof.Reduce
open LogicUnity.CrossRepo.RoadFiniteProof.Up

/-- Instantiation of `GeminiFiniteProofL2.CmpPreorder` from `GeminiFiniteProofL1`. -/
theorem cmpPreorder : GeminiFiniteProofL2.CmpPreorder where
  skew := GeminiFiniteProofL1.cmpExpr_swap
  trans_le := fun _ _ _ huv hvw => GeminiFiniteProofL1.cmpExpr_trans_le huv hvw
  move_p_lt := GeminiFiniteProofL1.parts_p_lt
  move_q_le := GeminiFiniteProofL1.parts_q_le
  move_q_eq_nil := fun _ _ _ _ hq => GeminiFiniteProofL1.parts_q_eq_imp_c_nil hq
  move_c_le := fun n p q c => by
    change GeminiFiniteProofL1.cmpCnf c [(some (.move n p q c), 0)] ≠ .gt
    rw [← GeminiFiniteProofL1.cmpCnfExpr_eq_cmpCnf]
    exact GeminiFiniteProofL1.parts_c_le n p q c

private theorem ge_of_chainSorted : ∀ {x : Option Expr × NONote} {t : Cnf},
    GeminiFiniteProofL2.ChainSorted (x :: t) →
    ∀ y ∈ t, cmpOptExp y.1 y.2 x.1 x.2 ≠ .gt
  | _, [], _, _, hy => nomatch hy
  | (o₁, e₁), (o₂, e₂) :: t', hcs, y, hy => by
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact hcs.1
    · exact cmpPreorder.cmpOptExp_trans_le (ge_of_chainSorted hcs.2 y hy') hcs.1

/-- Chain-sortedness (`L2`) implies pairwise sortedness (`S2`) via `L1` transitivity. -/
theorem chainSorted_to_pairwiseSorted : ∀ {s : Cnf},
    GeminiFiniteProofL2.ChainSorted s → GeminiFiniteProofS2.PairwiseSorted s
  | [], _ => List.Pairwise.nil
  | x :: t, hcs =>
    List.Pairwise.cons
      (fun y hy => by
        have h := ge_of_chainSorted hcs y hy
        rw [cmpPreorder.cmpOptExp_skew x.1 x.2 y.1 y.2]
        cases hc : cmpOptExp y.1 y.2 x.1 x.2 <;> simp_all)
      (chainSorted_to_pairwiseSorted (GeminiFiniteProofL2.ChainSorted.tail hcs))

private theorem hsorted_to_heredPairwise_pair : ∀ (n : ℕ),
    (∀ e : Expr, Expr.wt e < n →
      GeminiFiniteProofL2.HereditarilySorted e → GeminiFiniteProofS2.HeredPairwise e) ∧
    (∀ s : Cnf, cnfWt s < n →
      GeminiFiniteProofL2.HereditarilySortedSum s → GeminiFiniteProofS2.HeredPairwiseSum s)
  | 0 => ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨ihE, ihS⟩ := hsorted_to_heredPairwise_pair n
    constructor
    · intro e hwt hs
      cases e with
      | seed => trivial
      | move j p q c =>
        rw [Expr.wt] at hwt
        obtain ⟨hp, hq, hcs, hsum⟩ := hs
        exact ⟨ihE p (by omega) hp, ihE q (by omega) hq,
          chainSorted_to_pairwiseSorted hcs, ihS c (by omega) hsum⟩
    · intro s hwt hs
      cases s with
      | nil => trivial
      | cons hd t =>
        rcases hd with ⟨o, f⟩
        cases o with
        | none =>
          rw [cnfWt] at hwt
          exact ihS t (by omega) hs
        | some a =>
          rw [cnfWt] at hwt
          exact ⟨ihE a (by omega) hs.1, ihS t (by omega) hs.2⟩

/-- Hereditary chain-sortedness (`L2`) implies hereditary pairwise-sortedness (`S2`). -/
theorem hsorted_to_heredPairwise {e : Expr}
    (hs : GeminiFiniteProofL2.HereditarilySorted e) :
    GeminiFiniteProofS2.HeredPairwise e :=
  (hsorted_to_heredPairwise_pair (Expr.wt e + 1)).1 e (Nat.lt_succ_self _) hs

/-- Unconditional rank-free `(8b)` (`RealizeRoundtrip`) from `S2` + `L1`. -/
theorem realizeRoundtrip : GeminiFiniteProofL2.RealizeRoundtrip :=
  GeminiFiniteProofL2.realizeRoundtrip_of_eq cmpPreorder fun _ hp hs =>
    GeminiFiniteProofS2.realize_toExpr hp (hsorted_to_heredPairwise hs)

/-- Unconditional rank-free canonicalization equivalence on legal `Mixed` sources. -/
theorem canonical_cmp_eq_uncond {p : Mixed} (hp : p.legal) :
    cmpExpr ((canonical p).toExpr 0) (p.toExpr 0) = .eq :=
  GeminiFiniteProofL2.canonical_cmp_eq cmpPreorder realizeRoundtrip hp

/-- **Unconditional rank-free `L1`**: transitivity of `before` on `QiCode`. -/
theorem before_trans_uncond (u v w : QiCode) (h1 : before u v) (h2 : before v w) :
    before u w :=
  GeminiFiniteProofL2.before_trans_rankfree cmpPreorder u v w h1 h2

/-- **Unconditional rank-free `L2`**: `Covers u.val v.val → ¬ before v u`. -/
theorem covers_clash_uncond (u v : QiCode) (h : Covers u.val v.val) : ¬ before v u :=
  GeminiFiniteProofL2.covers_clash_rankfree cmpPreorder realizeRoundtrip u v h

/-- **Unconditional rank-free `Compatible`** packaging `L1` and `L2`. -/
theorem compatible_uncond :
    Compatible (before : QiCode → QiCode → Prop) (fun u v => Covers u.val v.val) :=
  GeminiFiniteProofL2.compatible_rankfree cmpPreorder realizeRoundtrip

/-- **Unconditional rank-free forward reduction**: WQO of recognized tapes ⇒ no descending
sequence of canonical codes (`QiCode`). -/
theorem wo_of_tape_wqo_uncond (S : Set (ℕ → Pat))
    (w : ∀ f ∈ S, (∀ n, Recognized (f n)) → ∃ i j, i < j ∧ Covers (f i) (f j)) :
    ¬ ∃ a : ℕ → QiCode, (fun n => (a n).val) ∈ S ∧ ∀ n, before (a (n + 1)) (a n) :=
  GeminiFiniteProofL2.wo_of_tape_wqo_rankfree cmpPreorder realizeRoundtrip S w

/-- **Unconditional rank-free structural reduction**: WQO of legal sources under `Mixed.Cover`
⇒ no descending sequence of canonical codes (`QiCode`). -/
theorem wo_of_struct_wqo_uncond (S : Set (ℕ → Pat)) (G : Set (ℕ → Mixed))
    (closed : ∀ f ∈ S, (fun n => Parse.source (epsStep 5) (f n)) ∈ G)
    (w : ∀ g ∈ G, (∀ n, (g n).legal) → ∃ i j, i < j ∧ Mixed.Cover (g i) (g j)) :
    ¬ ∃ a : ℕ → QiCode, (fun n => (a n).val) ∈ S ∧ ∀ n, before (a (n + 1)) (a n) :=
  wo_of_tape_wqo_uncond S (tape_wqo_of_struct_wqo S G closed w)

/-- **Unconditional rank-free full chain (`KT(Σ)` ⇒ `WO(QiCode)`)**: WQO of closed terms
under `Four.Emb` ⇒ WQO of legal sources ⇒ WQO of recognized tapes ⇒ no descending sequence
of canonical codes (`QiCode`). -/
theorem wo_of_tree_wqo_uncond (S : Set (ℕ → Pat)) (H : Set (ℕ → Four))
    (closed : ∀ f ∈ S, (fun n => tree (f n)) ∈ H)
    (w : ∀ h ∈ H, ∃ i j, i < j ∧ Four.Emb (h i) (h j)) :
    ¬ ∃ a : ℕ → QiCode, (fun n => (a n).val) ∈ S ∧ ∀ n, before (a (n + 1)) (a n) :=
  wo_of_tape_wqo_uncond S (tape_wqo_of_tree_wqo S H closed w)

#print axioms cmpPreorder
#print axioms chainSorted_to_pairwiseSorted
#print axioms hsorted_to_heredPairwise
#print axioms realizeRoundtrip
#print axioms canonical_cmp_eq_uncond
#print axioms before_trans_uncond
#print axioms covers_clash_uncond
#print axioms compatible_uncond
#print axioms wo_of_tape_wqo_uncond
#print axioms wo_of_struct_wqo_uncond
#print axioms wo_of_tree_wqo_uncond

end LogicUnity.CrossRepo.GeminiFiniteProofWired
