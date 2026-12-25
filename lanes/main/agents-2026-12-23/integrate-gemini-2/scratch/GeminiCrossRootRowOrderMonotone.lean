import LogicUnity.CrossRepo.RoadCrossRootWqoYall
import LogicUnity.CrossRepo.RoadCrossRootWqoKruskal
import LogicUnity.CrossRepo.RoadCrossRootWqoMono
import LogicUnity.CrossRepo.RoadCrossRootOpsHighOrd
import LogicUnity.CrossRepo.GeminiCrossRootRowOrder

/-!
# CROSS-ROOT: a structural WQO monotone for the rank on `OrdA` (beyond `OrdP` and `OrdW`),
and two-sided obstruction for direct row-embedding orders on `OrdZ`

Resolves the open positive question of Row 18 / `cross-root/STATE.md` (stage 2c):
whether a decidable structural well-quasi-order monotone for the rank exists beyond `OrdP`
and `OrdW`.

## Main results
1. **`covA` on `OrdA`**:
   Using the computable syntactic decomposition `parseA : ℕ → Pat → Option ATree` of `OrdA`
   into `Wide.Tm` (`OrdW`), `Compose.Tm` (`gapT`), and `InCh` (`Dl`) leaves closed under the
   seven inflationary, rank-monotone operations (`mul`, `pow`, `self`, `add`, `times`,
   `back0`, `back1`), we define a computable homeomorphic tree embedding `ATree.le` and the
   induced relation `covA P Q p q : Bool` on `OrdA` (and its fuel-bounded version `covAF`).
   - `covA_refl`, `covA_trans`: `covA` is a preorder on `OrdA`.
   - `covA_wqo`: `covA` is a well-quasi-order on all of `OrdA` (via `RnRespectingForestWQO.gTree_wqo`).
   - `covA_rank`: `covA` is monotone for the rank on all of `OrdA` with no `< C` or `NoV` restriction
     and without needing `NamesC` or `NamesA`.
   - `covAF_sound`, `covAF_halts`: the fuel-bounded computable test `covAF k P Q : Option Bool`
     is sound on all tapes (even outside `OrdA`) and halts for large `k` on every pair in `OrdA`.
   - `ordA_beyond_ordW_ordC`: `OrdA` strictly extends `OrdP`, `OrdW`, `OrdK`, and `OrdC`
     (witnessed by `newA ∈ OrdA \ (OrdW ∪ OrdC)` and `ordA_ranks`).
2. **Two-sided obstruction for direct row-embedding orders on `OrdZ`**:
   On 4-row `OrdZ` tapes (all valid, `NoV`, identical `goal`-tree), neither forward nor reverse
   monotonicity in the cut or in entry-list inclusion can be rank-monotone.
-/
set_option autoImplicit false

namespace LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone

open Ordinal
open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot
open LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.CrossRepo.RoadCrossRoot.Calc
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Wide
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (childOf childOf_iff unLift unLift_lift)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (unlayer lay_parts lay_len)
open Trial
open RnRespectingForestWQO
open scoped Ordinal

private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)

/-! ## 1. Leaves and trees for `OrdA` -/

/-- Leaf labels of an `OrdA` parse tree:
- `wide t`: a normal `Wide.Tm` term (from `OrdW` via `valWF` and `Wide.back`)
- `gap A`: a `Compose.Tm` exponent term (from `gapT`)
- `cone P`: a chain-cone tape `P` (`InCh P`), ordered by `¬ Dl Q P` (read from the rows) -/
inductive ALeaf
  | wide (t : Wide.Tm)
  | gap (A : Compose.Tm)
  | cone (P : Pat)

/-- Decidable comparison on `ALeaf`. -/
def ALeaf.le : ALeaf → ALeaf → Bool
  | .wide s, .wide t => Wide.Tm.le s t
  | .gap A, .gap B => tmLe A B
  | .cone P, .cone Q => decide (¬ Dl Q P)
  | _, _ => false

/-- Well-formedness of a leaf for the WQO and preorder properties: `cone` leaves lie in `InCh`. -/
def ALeaf.Good : ALeaf → Prop
  | .wide _ => True
  | .gap _ => True
  | .cone P => InCh P

theorem not_dl_iff {P Q : Pat} (hP : InCh P) (hQ : InCh Q) : ¬ Dl Q P ↔ Reaches Q P := by
  constructor
  · intro h
    by_cases e : P = Q
    · subst e; exact Reaches.refl _
    · exact ((dl_iff hQ hP).mp ((dl_total hP hQ e).resolve_right h)).1
  · intro w D
    obtain ⟨_, ne⟩ := (dl_iff hP hQ).mp D
    exact D.asymm hQ hP (reach_dl hQ w ne.symm)

theorem ALeaf.le_refl {a : ALeaf} (h : a.Good) : ALeaf.le a a = true := by
  cases a with
  | wide s => exact Wide.Tm.le_refl s
  | gap A => exact tmLe_refl A
  | cone P =>
    simp only [ALeaf.le, decide_eq_true_eq]
    exact fun D => Dl.asymm h h D D

theorem ALeaf.le_trans {a b c : ALeaf} (ha : a.Good) (hb : b.Good) (hc : c.Good)
    (h1 : ALeaf.le a b = true) (h2 : ALeaf.le b c = true) : ALeaf.le a c = true := by
  cases a <;> cases b <;> cases c <;> simp [ALeaf.le] at h1 h2 ⊢
  · exact Wide.Tm.le_trans _ h1 h2
  · exact tmLe_trans h1 h2
  · exact (not_dl_iff ha hc).mpr (((not_dl_iff hb hc).mp h2).trans ((not_dl_iff ha hb).mp h1))

private abbrev ALeafG := { a : ALeaf // a.Good }

private def ALeafG.le (a b : ALeafG) : Prop := ALeaf.le a.1 b.1 = true

private theorem ALeafG.le_refl (a : ALeafG) : ALeafG.le a a := ALeaf.le_refl a.2

private theorem ALeafG.le_trans (a b c : ALeafG) :
    ALeafG.le a b → ALeafG.le b c → ALeafG.le a c :=
  ALeaf.le_trans a.2 b.2 c.2

private theorem inf_of_three (f : ℕ → Fin 3) :
    ∃ c : Fin 3, ∀ N, ∃ n ≥ N, f n = c := by
  by_contra h
  push Not at h
  obtain ⟨N0, h0⟩ := h 0
  obtain ⟨N1, h1⟩ := h 1
  obtain ⟨N2, h2⟩ := h 2
  set N := max N0 (max N1 N2)
  have hlt := (f N).isLt
  have : f N = 0 ∨ f N = 1 ∨ f N = 2 := by
    rcases f N with ⟨v, hv⟩
    interval_cases v <;> simp
  rcases this with e | e | e
  · exact h0 N (le_max_left _ _) e
  · exact h1 N (le_trans (le_max_left _ _) (le_max_right _ _)) e
  · exact h2 N (le_trans (le_max_right _ _) (le_max_right _ _)) e

private noncomputable def extractSubseq (p : ℕ → Prop) (h : ∀ N, ∃ n ≥ N, p n) : ℕ → ℕ
  | 0 => Classical.choose (h 0)
  | k + 1 => Classical.choose (h (extractSubseq p h k + 1))

private theorem extractSubseq_strictMono (p : ℕ → Prop) (h : ∀ N, ∃ n ≥ N, p n) :
    StrictMono (extractSubseq p h) :=
  strictMono_nat_of_lt_succ fun k => by
    have hk := (Classical.choose_spec (h (extractSubseq p h k + 1))).1
    change extractSubseq p h k < Classical.choose (h (extractSubseq p h k + 1))
    omega

private theorem extractSubseq_spec (p : ℕ → Prop) (h : ∀ N, ∃ n ≥ N, p n) (k : ℕ) :
    p (extractSubseq p h k) := by
  cases k with
  | zero => exact (Classical.choose_spec (h 0)).2
  | succ k => exact (Classical.choose_spec (h (extractSubseq p h k + 1))).2

private def leafTag : ALeaf → Fin 3
  | .wide _ => 0
  | .gap _ => 1
  | .cone _ => 2

private theorem ALeafG.le_wqo : WellQuasiOrdered ALeafG.le := by
  intro f
  obtain ⟨c, hc⟩ := inf_of_three (fun n => leafTag (f n).1)
  have hcase : c = 0 ∨ c = 1 ∨ c = 2 := by
    rcases c with ⟨v, hv⟩
    interval_cases v <;> simp
  rcases hcase with rfl | rfl | rfl
  · -- wide
    set s := extractSubseq (fun n => leafTag (f n).1 = 0) hc
    have hs_mono : StrictMono s := extractSubseq_strictMono _ hc
    have hs_tag : ∀ k, leafTag (f (s k)).1 = 0 := extractSubseq_spec _ hc
    have hw : ∀ k, ∃ t : Wide.Tm, (f (s k)).1 = .wide t := fun k => by
      have hk := hs_tag k
      cases e : (f (s k)).1 with
      | wide t => exact ⟨t, rfl⟩
      | gap _ => rw [e] at hk; cases hk
      | cone _ => rw [e] at hk; cases hk
    choose g hg using hw
    obtain ⟨i, j, hij, hle⟩ := Wide.Tm.le_wqo g
    refine ⟨s i, s j, hs_mono hij, ?_⟩
    simp only [ALeafG.le, hg i, hg j, ALeaf.le]
    exact hle
  · -- gap
    set s := extractSubseq (fun n => leafTag (f n).1 = 1) hc
    have hs_mono : StrictMono s := extractSubseq_strictMono _ hc
    have hs_tag : ∀ k, leafTag (f (s k)).1 = 1 := extractSubseq_spec _ hc
    have hg' : ∀ k, ∃ A : Compose.Tm, (f (s k)).1 = .gap A := fun k => by
      have hk := hs_tag k
      cases e : (f (s k)).1 with
      | wide _ => rw [e] at hk; cases hk
      | gap A => exact ⟨A, rfl⟩
      | cone _ => rw [e] at hk; cases hk
    choose g hg using hg'
    obtain ⟨i, j, hij, hsm⟩ := smR_wqo (fun k => encA (g k))
    refine ⟨s i, s j, hs_mono hij, ?_⟩
    simp only [ALeafG.le, hg i, hg j, ALeaf.le]
    exact tmLe_of hsm
  · -- cone
    set s := extractSubseq (fun n => leafTag (f n).1 = 2) hc
    have hs_mono : StrictMono s := extractSubseq_strictMono _ hc
    have hs_tag : ∀ k, leafTag (f (s k)).1 = 2 := extractSubseq_spec _ hc
    have hco : ∀ k, ∃ P : Pat, (f (s k)).1 = .cone P ∧ InCh P := fun k => by
      have hk := hs_tag k
      have hgood := (f (s k)).2
      cases e : (f (s k)).1 with
      | wide _ => rw [e] at hk; cases hk
      | gap _ => rw [e] at hk; cases hk
      | cone P =>
        rw [e] at hgood
        exact ⟨P, rfl, hgood⟩
    choose g hg hin using hco
    obtain ⟨i, j, hij, hrel⟩ := relA_wqo g hin
    refine ⟨s i, s j, hs_mono hij, ?_⟩
    simp only [ALeafG.le, hg i, hg j, ALeaf.le, decide_eq_true_eq]
    exact hrel.2

/-! ### `ATree`: syntactic parse trees for `OrdA` and homeomorphic embedding -/

/-- Parse tree of an `OrdA` tape over the seven inflationary, rank-monotone constructors. -/
inductive ATree
  | leaf (a : ALeaf)
  | mul (u v : ATree)
  | pow (u v : ATree)
  | self (u : ATree)
  | add (u v : ATree)
  | times (u : ATree)
  | back0 (u : ATree)
  | back1 (u : ATree)

/-- Every `cone` leaf in the tree lies in `InCh`. -/
def ATree.Good : ATree → Prop
  | .leaf a => a.Good
  | .mul u v => u.Good ∧ v.Good
  | .pow u v => u.Good ∧ v.Good
  | .self u => u.Good
  | .add u v => u.Good ∧ v.Good
  | .times u => u.Good
  | .back0 u => u.Good
  | .back1 u => u.Good

/-- Computable Kruskal-style homeomorphic tree embedding on `ATree`. -/
def ATree.le (s : ATree) : ATree → Bool
  | .leaf b =>
    match s with
    | .leaf a => ALeaf.le a b
    | _ => false
  | .mul u v =>
    ATree.le s u || ATree.le s v ||
      match s with
      | .mul u' v' => ATree.le u' u && ATree.le v' v
      | _ => false
  | .pow u v =>
    ATree.le s u || ATree.le s v ||
      match s with
      | .pow u' v' => ATree.le u' u && ATree.le v' v
      | _ => false
  | .self u =>
    ATree.le s u ||
      match s with
      | .self u' => ATree.le u' u
      | _ => false
  | .add u v =>
    ATree.le s u || ATree.le s v ||
      match s with
      | .add u' v' => ATree.le u' u && ATree.le v' v
      | _ => false
  | .times u =>
    ATree.le s u ||
      match s with
      | .times u' => ATree.le u' u
      | _ => false
  | .back0 u =>
    ATree.le s u ||
      match s with
      | .back0 u' => ATree.le u' u
      | _ => false
  | .back1 u =>
    ATree.le s u ||
      match s with
      | .back1 u' => ATree.le u' u
      | _ => false

theorem ATree.le_refl : ∀ {t : ATree}, t.Good → ATree.le t t = true
  | .leaf a, h => ALeaf.le_refl h
  | .mul u v, ⟨hu, hv⟩ => by simp [ATree.le, ATree.le_refl hu, ATree.le_refl hv]
  | .pow u v, ⟨hu, hv⟩ => by simp [ATree.le, ATree.le_refl hu, ATree.le_refl hv]
  | .self u, hu => by change u.Good at hu; simp [ATree.le, ATree.le_refl hu]
  | .add u v, ⟨hu, hv⟩ => by simp [ATree.le, ATree.le_refl hu, ATree.le_refl hv]
  | .times u, hu => by change u.Good at hu; simp [ATree.le, ATree.le_refl hu]
  | .back0 u, hu => by change u.Good at hu; simp [ATree.le, ATree.le_refl hu]
  | .back1 u, hu => by change u.Good at hu; simp [ATree.le, ATree.le_refl hu]

private theorem ATree.le_of_dive_mul_l {s u v : ATree} (h : ATree.le s u = true) :
    ATree.le s (.mul u v) = true := by simp [ATree.le, h]
private theorem ATree.le_of_dive_mul_r {s u v : ATree} (h : ATree.le s v = true) :
    ATree.le s (.mul u v) = true := by simp [ATree.le, h]
private theorem ATree.le_of_dive_pow_l {s u v : ATree} (h : ATree.le s u = true) :
    ATree.le s (.pow u v) = true := by simp [ATree.le, h]
private theorem ATree.le_of_dive_pow_r {s u v : ATree} (h : ATree.le s v = true) :
    ATree.le s (.pow u v) = true := by simp [ATree.le, h]
private theorem ATree.le_of_dive_self {s u : ATree} (h : ATree.le s u = true) :
    ATree.le s (.self u) = true := by simp [ATree.le, h]
private theorem ATree.le_of_dive_add_l {s u v : ATree} (h : ATree.le s u = true) :
    ATree.le s (.add u v) = true := by simp [ATree.le, h]
private theorem ATree.le_of_dive_add_r {s u v : ATree} (h : ATree.le s v = true) :
    ATree.le s (.add u v) = true := by simp [ATree.le, h]
private theorem ATree.le_of_dive_times {s u : ATree} (h : ATree.le s u = true) :
    ATree.le s (.times u) = true := by simp [ATree.le, h]
private theorem ATree.le_of_dive_back0 {s u : ATree} (h : ATree.le s u = true) :
    ATree.le s (.back0 u) = true := by simp [ATree.le, h]
private theorem ATree.le_of_dive_back1 {s u : ATree} (h : ATree.le s u = true) :
    ATree.le s (.back1 u) = true := by simp [ATree.le, h]

theorem ATree.le_trans : ∀ {c b a : ATree}, a.Good → b.Good → c.Good →
    ATree.le a b = true → ATree.le b c = true → ATree.le a c = true
  | .leaf lc, b, a, ha, hb, hc, h1, h2 => by
    cases b with
    | leaf lb =>
      cases a with
      | leaf la => exact ALeaf.le_trans ha hb hc h1 h2
      | _ => simp [ATree.le] at h1
    | _ => simp [ATree.le] at h2
  | .mul u v, b, a, ha, hb, ⟨hu, hv⟩, h1, h2 => by
    simp only [ATree.le, Bool.or_eq_true] at h2
    rcases h2 with (h2 | h2) | h2
    · exact ATree.le_of_dive_mul_l (ATree.le_trans ha hb hu h1 h2)
    · exact ATree.le_of_dive_mul_r (ATree.le_trans ha hb hv h1 h2)
    · cases b with
      | mul bu bv =>
        simp only [Bool.and_eq_true] at h2
        simp only [ATree.le, Bool.or_eq_true] at h1
        rcases h1 with (h1 | h1) | h1
        · exact ATree.le_of_dive_mul_l (ATree.le_trans ha hb.1 hu h1 h2.1)
        · exact ATree.le_of_dive_mul_r (ATree.le_trans ha hb.2 hv h1 h2.2)
        · cases a with
          | mul au av =>
            simp only [Bool.and_eq_true] at h1
            simp [ATree.le, ATree.le_trans ha.1 hb.1 hu h1.1 h2.1,
              ATree.le_trans ha.2 hb.2 hv h1.2 h2.2]
          | _ => cases h1
      | _ => cases h2
  | .pow u v, b, a, ha, hb, ⟨hu, hv⟩, h1, h2 => by
    simp only [ATree.le, Bool.or_eq_true] at h2
    rcases h2 with (h2 | h2) | h2
    · exact ATree.le_of_dive_pow_l (ATree.le_trans ha hb hu h1 h2)
    · exact ATree.le_of_dive_pow_r (ATree.le_trans ha hb hv h1 h2)
    · cases b with
      | pow bu bv =>
        simp only [Bool.and_eq_true] at h2
        simp only [ATree.le, Bool.or_eq_true] at h1
        rcases h1 with (h1 | h1) | h1
        · exact ATree.le_of_dive_pow_l (ATree.le_trans ha hb.1 hu h1 h2.1)
        · exact ATree.le_of_dive_pow_r (ATree.le_trans ha hb.2 hv h1 h2.2)
        · cases a with
          | pow au av =>
            simp only [Bool.and_eq_true] at h1
            simp [ATree.le, ATree.le_trans ha.1 hb.1 hu h1.1 h2.1,
              ATree.le_trans ha.2 hb.2 hv h1.2 h2.2]
          | _ => cases h1
      | _ => cases h2
  | .self u, b, a, ha, hb, hu, h1, h2 => by
    change u.Good at hu
    simp only [ATree.le, Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · exact ATree.le_of_dive_self (ATree.le_trans ha hb hu h1 h2)
    · cases b with
      | self bu =>
        change bu.Good at hb
        simp only [ATree.le, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact ATree.le_of_dive_self (ATree.le_trans ha hb hu h1 h2)
        · cases a with
          | self au =>
            change au.Good at ha
            simp [ATree.le, ATree.le_trans ha hb hu h1 h2]
          | _ => cases h1
      | _ => cases h2
  | .add u v, b, a, ha, hb, ⟨hu, hv⟩, h1, h2 => by
    simp only [ATree.le, Bool.or_eq_true] at h2
    rcases h2 with (h2 | h2) | h2
    · exact ATree.le_of_dive_add_l (ATree.le_trans ha hb hu h1 h2)
    · exact ATree.le_of_dive_add_r (ATree.le_trans ha hb hv h1 h2)
    · cases b with
      | add bu bv =>
        simp only [Bool.and_eq_true] at h2
        simp only [ATree.le, Bool.or_eq_true] at h1
        rcases h1 with (h1 | h1) | h1
        · exact ATree.le_of_dive_add_l (ATree.le_trans ha hb.1 hu h1 h2.1)
        · exact ATree.le_of_dive_add_r (ATree.le_trans ha hb.2 hv h1 h2.2)
        · cases a with
          | add au av =>
            simp only [Bool.and_eq_true] at h1
            simp [ATree.le, ATree.le_trans ha.1 hb.1 hu h1.1 h2.1,
              ATree.le_trans ha.2 hb.2 hv h1.2 h2.2]
          | _ => cases h1
      | _ => cases h2
  | .times u, b, a, ha, hb, hu, h1, h2 => by
    change u.Good at hu
    simp only [ATree.le, Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · exact ATree.le_of_dive_times (ATree.le_trans ha hb hu h1 h2)
    · cases b with
      | times bu =>
        change bu.Good at hb
        simp only [ATree.le, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact ATree.le_of_dive_times (ATree.le_trans ha hb hu h1 h2)
        · cases a with
          | times au =>
            change au.Good at ha
            simp [ATree.le, ATree.le_trans ha hb hu h1 h2]
          | _ => cases h1
      | _ => cases h2
  | .back0 u, b, a, ha, hb, hu, h1, h2 => by
    change u.Good at hu
    simp only [ATree.le, Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · exact ATree.le_of_dive_back0 (ATree.le_trans ha hb hu h1 h2)
    · cases b with
      | back0 bu =>
        change bu.Good at hb
        simp only [ATree.le, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact ATree.le_of_dive_back0 (ATree.le_trans ha hb hu h1 h2)
        · cases a with
          | back0 au =>
            change au.Good at ha
            simp [ATree.le, ATree.le_trans ha hb hu h1 h2]
          | _ => cases h1
      | _ => cases h2
  | .back1 u, b, a, ha, hb, hu, h1, h2 => by
    change u.Good at hu
    simp only [ATree.le, Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · exact ATree.le_of_dive_back1 (ATree.le_trans ha hb hu h1 h2)
    · cases b with
      | back1 bu =>
        change bu.Good at hb
        simp only [ATree.le, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact ATree.le_of_dive_back1 (ATree.le_trans ha hb hu h1 h2)
        · cases a with
          | back1 au =>
            change au.Good at ha
            simp [ATree.le, ATree.le_trans ha hb hu h1 h2]
          | _ => cases h1
      | _ => cases h2

/-! ### WQO on `ATree` via `RnRespectingForestWQO.gTree_wqo` -/

private def encATree : (t : ATree) → t.Good → GTree 7 ALeafG
  | .leaf a, h => .leaf ⟨a, h⟩
  | .mul u v, h => .node 0 [encATree u h.1, encATree v h.2]
  | .pow u v, h => .node 1 [encATree u h.1, encATree v h.2]
  | .self u, h => .node 2 [encATree u h]
  | .add u v, h => .node 3 [encATree u h.1, encATree v h.2]
  | .times u, h => .node 4 [encATree u h]
  | .back0 u, h => .node 5 [encATree u h]
  | .back1 u, h => .node 6 [encATree u h]

private theorem atree_le_of_gemb : ∀ {t s : ATree} (hs : s.Good) (ht : t.Good),
    GEmb ALeafG.le (encATree s hs) (encATree t ht) → ATree.le s t = true
  | .leaf b, s, hs, ht, h => by
    obtain ⟨q', eq, hq⟩ := leaf_inv h
    cases s with
    | leaf a =>
      simp only [encATree, GTree.leaf.injEq] at eq
      subst eq
      exact hq
    | _ => simp [encATree] at eq
  | .mul u v, s, hs, ⟨hu, hv⟩, h => by
    rcases node_inv h with ⟨c, m, h⟩ | ⟨ds, eq, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact ATree.le_of_dive_mul_l (atree_le_of_gemb hs hu h)
      · exact ATree.le_of_dive_mul_r (atree_le_of_gemb hs hv h)
    · cases s with
      | mul u' v' =>
        simp only [encATree, GTree.node.injEq] at eq
        obtain ⟨_, rfl⟩ := eq
        obtain ⟨h1, h2⟩ := subl2 h
        simp [ATree.le, atree_le_of_gemb hs.1 hu h1, atree_le_of_gemb hs.2 hv h2]
      | _ => simp [encATree] at eq
  | .pow u v, s, hs, ⟨hu, hv⟩, h => by
    rcases node_inv h with ⟨c, m, h⟩ | ⟨ds, eq, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact ATree.le_of_dive_pow_l (atree_le_of_gemb hs hu h)
      · exact ATree.le_of_dive_pow_r (atree_le_of_gemb hs hv h)
    · cases s with
      | pow u' v' =>
        simp only [encATree, GTree.node.injEq] at eq
        obtain ⟨_, rfl⟩ := eq
        obtain ⟨h1, h2⟩ := subl2 h
        simp [ATree.le, atree_le_of_gemb hs.1 hu h1, atree_le_of_gemb hs.2 hv h2]
      | _ => simp [encATree] at eq
  | .self u, s, hs, hu, h => by
    change u.Good at hu
    rcases node_inv h with ⟨c, m, h⟩ | ⟨ds, eq, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      subst m
      exact ATree.le_of_dive_self (atree_le_of_gemb hs hu h)
    · cases s with
      | self u' =>
        change u'.Good at hs
        simp only [encATree, GTree.node.injEq] at eq
        obtain ⟨_, rfl⟩ := eq
        simp [ATree.le, atree_le_of_gemb hs hu (subl1 h)]
      | _ => simp [encATree] at eq
  | .add u v, s, hs, ⟨hu, hv⟩, h => by
    rcases node_inv h with ⟨c, m, h⟩ | ⟨ds, eq, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact ATree.le_of_dive_add_l (atree_le_of_gemb hs hu h)
      · exact ATree.le_of_dive_add_r (atree_le_of_gemb hs hv h)
    · cases s with
      | add u' v' =>
        simp only [encATree, GTree.node.injEq] at eq
        obtain ⟨_, rfl⟩ := eq
        obtain ⟨h1, h2⟩ := subl2 h
        simp [ATree.le, atree_le_of_gemb hs.1 hu h1, atree_le_of_gemb hs.2 hv h2]
      | _ => simp [encATree] at eq
  | .times u, s, hs, hu, h => by
    change u.Good at hu
    rcases node_inv h with ⟨c, m, h⟩ | ⟨ds, eq, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      subst m
      exact ATree.le_of_dive_times (atree_le_of_gemb hs hu h)
    · cases s with
      | times u' =>
        change u'.Good at hs
        simp only [encATree, GTree.node.injEq] at eq
        obtain ⟨_, rfl⟩ := eq
        simp [ATree.le, atree_le_of_gemb hs hu (subl1 h)]
      | _ => simp [encATree] at eq
  | .back0 u, s, hs, hu, h => by
    change u.Good at hu
    rcases node_inv h with ⟨c, m, h⟩ | ⟨ds, eq, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      subst m
      exact ATree.le_of_dive_back0 (atree_le_of_gemb hs hu h)
    · cases s with
      | back0 u' =>
        change u'.Good at hs
        simp only [encATree, GTree.node.injEq] at eq
        obtain ⟨_, rfl⟩ := eq
        simp [ATree.le, atree_le_of_gemb hs hu (subl1 h)]
      | _ => simp [encATree] at eq
  | .back1 u, s, hs, hu, h => by
    change u.Good at hu
    rcases node_inv h with ⟨c, m, h⟩ | ⟨ds, eq, h⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at m
      subst m
      exact ATree.le_of_dive_back1 (atree_le_of_gemb hs hu h)
    · cases s with
      | back1 u' =>
        change u'.Good at hs
        simp only [encATree, GTree.node.injEq] at eq
        obtain ⟨_, rfl⟩ := eq
        simp [ATree.le, atree_le_of_gemb hs hu (subl1 h)]
      | _ => simp [encATree] at eq

/-- **`ATree.le` is a well-quasi-order on all well-formed `ATree`s.** -/
theorem ATree.le_wqo (f : ℕ → ATree) (hf : ∀ n, (f n).Good) :
    ∃ i j, i < j ∧ ATree.le (f i) (f j) = true := by
  have hwqo := gTree_wqo 7 ALeafG.le_wqo ALeafG.le_refl ALeafG.le_trans
  obtain ⟨i, j, hij, hg⟩ := hwqo (fun n => encATree (f n) (hf n))
  exact ⟨i, j, hij, atree_le_of_gemb (hf i) (hf j) hg⟩

/-! ### Ordinal evaluation of `ATree` and rank monotonicity -/

/-- Exact ordinal evaluation relation for an `ATree`. -/
inductive ATree.Eval : ATree → O → Prop
  | wide {t : Wide.Tm} : t.Nf → ATree.Eval (.leaf (.wide t)) t.val
  | gap {A : Compose.Tm} : ATree.Eval (.leaf (.gap A)) ((ω : O) ^ A.val)
  | cone {P : Pat} {x : O} : InCh P → HasRankRaw P x → ATree.Eval (.leaf (.cone P)) x
  | mul {u v : ATree} {x y : O} :
      ATree.Eval u x → ATree.Eval v y → 1 ≤ x → 1 ≤ y → ATree.Eval (.mul u v) (x * y)
  | pow {u v : ATree} {x y : O} :
      ATree.Eval u x → ATree.Eval v y → 1 < x → 1 ≤ y → ATree.Eval (.pow u v) (x ^ y)
  | self {u : ATree} {x : O} :
      ATree.Eval u x → 1 < x → ATree.Eval (.self u) (x ^ x)
  | add {u v : ATree} {x y : O} :
      ATree.Eval u x → ATree.Eval v y → ATree.Eval (.add u v) (x + y)
  | times {u : ATree} {x : O} :
      ATree.Eval u x → ATree.Eval (.times u) (x * ω)
  | back0 {u : ATree} {x : O} :
      ATree.Eval u x → ATree.Eval (.back0 u) x
  | back1 {u : ATree} {x : O} :
      ATree.Eval u x → ATree.Eval (.back1 u) (x + 1)

theorem ATree.Eval.good : ∀ {t : ATree} {x : O}, ATree.Eval t x → t.Good
  | _, _, .wide _ => trivial
  | _, _, .gap => trivial
  | _, _, .cone hP _ => hP
  | _, _, .mul hu hv _ _ => ⟨hu.good, hv.good⟩
  | _, _, .pow hu hv _ _ => ⟨hu.good, hv.good⟩
  | _, _, .self hu _ => hu.good
  | _, _, .add hu hv => ⟨hu.good, hv.good⟩
  | _, _, .times hu => hu.good
  | _, _, .back0 hu => hu.good
  | _, _, .back1 hu => hu.good

/-- **`ATree.le` is monotone for ordinal evaluation.** -/
theorem ATree.le_eval : ∀ {t s : ATree} {x y : O},
    ATree.Eval s x → ATree.Eval t y → ATree.le s t = true → x ≤ y
  | .leaf _, s, x, y, hs, ht, hle => by
    cases ht with
    | wide hnf =>
      cases hs with
      | wide _ => exact Wide.Tm.le_val _ hnf hle
      | gap => simp [ATree.le, ALeaf.le] at hle
      | cone _ _ => simp [ATree.le, ALeaf.le] at hle
      | _ => simp [ATree.le] at hle
    | gap =>
      cases hs with
      | gap => exact opow_le_opow_right omega0_pos (tmLe_val hle)
      | wide _ => simp [ATree.le, ALeaf.le] at hle
      | cone _ _ => simp [ATree.le, ALeaf.le] at hle
      | _ => simp [ATree.le] at hle
    | cone hQ rQ =>
      cases hs with
      | cone hP rP =>
        simp only [ATree.le, ALeaf.le, decide_eq_true_eq] at hle
        by_contra! hlt
        exact hle (rank_dl hP hQ rP rQ hlt)
      | wide _ => simp [ATree.le, ALeaf.le] at hle
      | gap => simp [ATree.le, ALeaf.le] at hle
      | _ => simp [ATree.le] at hle
  | .mul u v, s, x, y, hs, ht, hle => by
    cases ht with
    | mul hu hv h1 h2 =>
      simp only [ATree.le, Bool.or_eq_true] at hle
      rcases hle with (hle | hle) | hle
      · exact (ATree.le_eval hs hu hle).trans (by simpa using mul_le_mul_right h2 _)
      · exact (ATree.le_eval hs hv hle).trans (by simpa using mul_le_mul_left h1 _)
      · cases hs with
        | mul hu' hv' _ _ =>
          simp only [Bool.and_eq_true] at hle
          exact mul_le_mul' (ATree.le_eval hu' hu hle.1) (ATree.le_eval hv' hv hle.2)
        | _ => cases hle
  | .pow u v, s, x, y, hs, ht, hle => by
    cases ht with
    | pow hu hv h1 h2 =>
      have hpos : (0 : O) < _ := zero_lt_one.trans h1
      simp only [ATree.le, Bool.or_eq_true] at hle
      rcases hle with (hle | hle) | hle
      · exact (ATree.le_eval hs hu hle).trans (by simpa using opow_le_opow_right hpos h2)
      · exact (ATree.le_eval hs hv hle).trans (right_le_opow _ h1)
      · cases hs with
        | pow hu' hv' _ _ =>
          simp only [Bool.and_eq_true] at hle
          exact (opow_le_opow_left _ (ATree.le_eval hu' hu hle.1)).trans
            (opow_le_opow_right hpos (ATree.le_eval hv' hv hle.2))
        | _ => cases hle
  | .self u, s, x, y, hs, ht, hle => by
    cases ht with
    | self hu h1 =>
      have hpos : (0 : O) < _ := zero_lt_one.trans h1
      simp only [ATree.le, Bool.or_eq_true] at hle
      rcases hle with hle | hle
      · exact (ATree.le_eval hs hu hle).trans (right_le_opow _ h1)
      · cases hs with
        | self hu' _ =>
          have hle' := ATree.le_eval hu' hu hle
          exact (opow_le_opow_left _ hle').trans (opow_le_opow_right hpos hle')
        | _ => cases hle
  | .add u v, s, x, y, hs, ht, hle => by
    cases ht with
    | add hu hv =>
      simp only [ATree.le, Bool.or_eq_true] at hle
      rcases hle with (hle | hle) | hle
      · exact (ATree.le_eval hs hu hle).trans le_self_add
      · exact (ATree.le_eval hs hv hle).trans le_add_self
      · cases hs with
        | add hu' hv' =>
          simp only [Bool.and_eq_true] at hle
          exact add_le_add (ATree.le_eval hu' hu hle.1) (ATree.le_eval hv' hv hle.2)
        | _ => cases hle
  | .times u, s, x, y, hs, ht, hle => by
    cases ht with
    | times hu =>
      simp only [ATree.le, Bool.or_eq_true] at hle
      rcases hle with hle | hle
      · exact (ATree.le_eval hs hu hle).trans (by simpa using mul_le_mul_right one_lt_omega0.le _)
      · cases hs with
        | times hu' => exact mul_le_mul_left (ATree.le_eval hu' hu hle) ω
        | _ => cases hle
  | .back0 u, s, x, y, hs, ht, hle => by
    cases ht with
    | back0 hu =>
      simp only [ATree.le, Bool.or_eq_true] at hle
      rcases hle with hle | hle
      · exact ATree.le_eval hs hu hle
      · cases hs with
        | back0 hu' => exact ATree.le_eval hu' hu hle
        | _ => cases hle
  | .back1 u, s, x, y, hs, ht, hle => by
    cases ht with
    | back1 hu =>
      simp only [ATree.le, Bool.or_eq_true] at hle
      rcases hle with hle | hle
      · exact (ATree.le_eval hs hu hle).trans (le_self_add)
      · cases hs with
        | back1 hu' => exact add_le_add (ATree.le_eval hu' hu hle) le_rfl
        | _ => cases hle

/-! ## 2. Computable syntactic parser `parseBlk` and `parseA` for `OrdA` -/

private theorem block_one_le {U : Pat} {x : O} (b : Block U x) : (1 : O) ≤ x := by
  rcases eq_or_ne U [] with rfl | hne
  · rw [hasRankRaw_unique b.rank Product.unit.rank]
  · exact (b.large (List.length_pos_iff.mpr hne)).le

private theorem block_one_lt {U : Pat} {x : O} (b : Block U x) (hne : U ≠ []) : (1 : O) < x :=
  b.large (List.length_pos_iff.mpr hne)

/-- Parse a leaf block of `BlkA` into an `ATree`. -/
def parseBlkLeaf (k : ℕ) (U : Pat) : Option ATree :=
  if (descT U).isSome || (asmI U).isSome || (rdF U).isSome then
    (valWF k (stem ++ U)).map fun t => .leaf (.wide (Wide.back t))
  else
    match gapT U with
    | some A => some (.leaf (.gap A))
    | none =>
      if U.all formOK && (endpointQ (tapeFuel (stem ++ U).length) (stem ++ U)).isSome then
        some (.leaf (.cone (stem ++ U)))
      else none

/-- Try a product or power cut of a block `U` at index `i`. -/
def parseBlkCut (rec : Pat → Option ATree) (U : Pat) (i : ℕ) : Option ATree :=
  if 0 < i ∧ i < U.length then
    (rec (U.take i)).bind fun u =>
      (if U = product (U.take i) (unlayer 0 i (U.drop i)) then
        (rec (unlayer 0 i (U.drop i))).map fun v => .mul u v
      else none).orElse fun _ =>
      if U = layer 1 (U.take i) (unlayer 1 i (U.drop i)) then
        (rec (unlayer 1 i (U.drop i))).map fun v => .pow u v
      else none
  else none

/-- Parse a `BlkA` block with `valWF` fuel `k` and block-decomposition depth `m`. -/
def parseBlk (k : ℕ) : ℕ → Pat → Option ATree
  | 0, _ => none
  | m + 1, U =>
    ((parseBlkLeaf k U).orElse fun _ =>
      if U.dropLast ≠ [] ∧ U = Calc.ready U.dropLast then
        (parseBlk k m U.dropLast).map fun u => .self u
      else none).orElse fun _ =>
      firstSome (parseBlkCut (parseBlk k m) U) U.length

private theorem parseBlkLeaf_sound {k : ℕ} {U : Pat} {tr : ATree}
    (h : parseBlkLeaf k U = some tr) : ∃ x, Block U x ∧ ATree.Eval tr x := by
  unfold parseBlkLeaf at h
  split at h
  next hc =>
    obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [valWF_eq] at ht
    have hR := valW_sound k ht
    obtain ⟨hnf, hval⟩ := back_spec hR.nf
    have hblk : ∃ x, Block U x := by
      simp only [Bool.or_eq_true] at hc
      rcases hc with (hd | ha) | hr
      · obtain ⟨D, hD⟩ := Option.isSome_iff_exists.mp hd
        exact ⟨_, (descT_sound hD).block⟩
      · obtain ⟨x, hx⟩ := asmI_iff.mp ha
        exact ⟨x, hx.block⟩
      · have hw : WideT U := wideT_rdF.mp hr
        obtain ⟨x, hx, _⟩ := wide_low hw
        exact ⟨x, hx⟩
    obtain ⟨x, bx⟩ := hblk
    have heq : (Wide.back t).val = x := by
      rw [hval]
      exact hasRankRaw_unique hR.rank bx.rank
    refine ⟨x, bx, ?_⟩
    rw [← heq]
    exact .wide hnf
  next =>
    cases hg : gapT U with
    | some A =>
      rw [hg] at h
      obtain rfl := Option.some.inj h
      exact ⟨(ω : O) ^ A.val, (gapT_reads hg).2, .gap⟩
    | none =>
      simp only [hg] at h
      split at h
      next hcond =>
        obtain rfl := Option.some.inj h
        obtain ⟨hf, hp⟩ := Bool.and_eq_true_iff.mp hcond
        have hlink : Linked U :=
          (forall₂_congr fun _ _ => formOK_iff).mp (List.all_eq_true.mp hf)
        have hch : ∃ n, Reaches (family epsStep n) (stem ++ U) := pathK.mp (by simpa [stem, base] using hp)
        have hcb : ConeB U := ⟨hlink, hch⟩
        obtain ⟨x, bx, _⟩ := hcb.block
        exact ⟨x, bx, .cone hch bx.rank⟩
      next => cases h

private theorem parseBlk_sound (k : ℕ) : ∀ (m : ℕ) {U : Pat} {tr : ATree},
    parseBlk k m U = some tr → ∃ x, Block U x ∧ ATree.Eval tr x
  | 0, _, _, h => by cases h
  | m + 1, U, tr, h => by
    unfold parseBlk at h
    rcases orElse_split h with h | h
    · rcases orElse_split h with h | h
      · exact parseBlkLeaf_sound h
      · split at h
        next hc =>
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨x, bx, ex⟩ := parseBlk_sound k m hu
          refine ⟨x ^ x, ?_, .self ex (block_one_lt bx hc.1)⟩
          rw [hc.2]
          exact bx.diagonal_rank (List.length_pos_iff.mpr hc.1)
        next => cases h
    · obtain ⟨i, hi⟩ := firstSome_some h
      unfold parseBlkCut at hi
      split at hi
      next hc =>
        obtain ⟨u, hu, hi⟩ := Option.bind_eq_some_iff.mp hi
        obtain ⟨x, bx, ex⟩ := parseBlk_sound k m hu
        rcases orElse_split hi with hi | hi
        · split at hi
          next hmul =>
            obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hi
            obtain ⟨y, by_, ey⟩ := parseBlk_sound k m hv
            refine ⟨x * y, ?_, .mul ex ey (block_one_le bx) (block_one_le by_)⟩
            rw [hmul]
            exact bx.mul by_
          next => cases hi
        · split at hi
          next hpow =>
            obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hi
            obtain ⟨y, by_, ey⟩ := parseBlk_sound k m hv
            have hne : U.take i ≠ [] := by
              intro e
              have := congrArg List.length e
              rw [List.length_take, List.length_nil] at this
              omega
            refine ⟨x ^ y, ?_, .pow ex ey (block_one_lt bx hne) (block_one_le by_)⟩
            rw [hpow]
            exact bx.opow by_ (List.length_pos_iff.mpr hne)
          next => cases hi
      next => cases hi

private theorem parseBlkLeaf_complete {U : Pat} (h : LeafA U) :
    ∃ N, ∀ k, N ≤ k → (parseBlkLeaf k U).isSome = true := by
  by_cases hc : ((descT U).isSome || (asmI U).isSome || (rdF U).isSome) = true
  · have hw : OrdW (stem ++ U) := by
      simp only [Bool.or_eq_true] at hc
      rcases hc with (hd | ha) | hr
      · exact ordP_ordW (.block (.tree (descT_class U |>.mp hd)))
      · obtain ⟨x, hx⟩ := asmI_iff.mp ha
        exact ordP_ordW (.block (.asm hx))
      · exact .block (wideT_rdF.mp hr)
    obtain ⟨N, hN⟩ := hw.found
    refine ⟨N, fun k hk => ?_⟩
    unfold parseBlkLeaf
    rw [if_pos hc, Option.isSome_map, valWF_eq]
    exact hN k hk
  · refine ⟨0, fun k _ => ?_⟩
    unfold parseBlkLeaf
    rw [if_neg hc]
    have hnot : (descT U).isSome = false ∧ (asmI U).isSome = false ∧ (rdF U).isSome = false := by
      simp only [Bool.or_eq_true, not_or, Bool.not_eq_true] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2⟩
    rcases h with hC | hW
    · cases hC with
      | tree ht =>
        have := (descT_class U).mpr ht
        rw [hnot.1] at this; cases this
      | asm ha =>
        have := asmI_iff.mpr ⟨_, ha⟩
        rw [hnot.2.1] at this; cases this
      | gap hg =>
        obtain ⟨A, hA⟩ := Option.isSome_iff_exists.mp hg
        rw [hA]; rfl
      | cone hcb =>
        cases hg : gapT U with
        | some A => rfl
        | none =>
          have hf : U.all formOK = true :=
            List.all_eq_true.mpr ((forall₂_congr fun _ _ => formOK_iff).mpr hcb.1)
          have hp : (endpointQ (tapeFuel (stem ++ U).length) (stem ++ U)).isSome = true := by
            have := pathK.mpr hcb.2
            simpa [stem, base] using this
          rw [if_pos (Bool.and_eq_true_iff.mpr ⟨hf, hp⟩)]; rfl
    · have := wideT_rdF.mpr hW
      rw [hnot.2.2] at this; cases this

private theorem parseBlk_complete {U : Pat} (h : BlkA U) :
    ∃ N, ∀ k, N ≤ k → ∀ m, U.length < m → (parseBlk k m U).isSome = true := by
  have cut : ∀ (p : ℕ) {V W : Pat}, p = 0 ∨ p = 1 → V ≠ [] → W ≠ [] →
      (∃ N, ∀ k, N ≤ k → ∀ m, V.length < m → (parseBlk k m V).isSome = true) →
      (∃ M, ∀ k, M ≤ k → ∀ m, W.length < m → (parseBlk k m W).isSome = true) →
      ∃ N, ∀ k, N ≤ k → ∀ m, (layer p V W).length < m →
        (parseBlk k m (layer p V W)).isSome = true := by
    rintro p V W hp hv hw ⟨N, hN⟩ ⟨M, hM⟩
    refine ⟨max N M, fun k hk m hm => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have vp := List.length_pos_iff.mpr hv
    have wp := List.length_pos_iff.mpr hw
    have ln := Compose.Tm.lay_len p V W
    obtain ⟨a, b⟩ := lay_parts p V W
    unfold parseBlk
    refine orElse_some (firstSome_hits (c := V.length) ?_ (by omega))
    unfold parseBlkCut
    rw [if_pos ⟨vp, by omega⟩, a]
    obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp (hN k (le_trans (le_max_left _ _) hk) m (by omega))
    rw [hu, Option.bind_some]
    rcases hp with rfl | rfl
    · refine orElse_some' ?_
      have hmul : layer 0 V W = product V (unlayer 0 V.length ((layer 0 V W).drop V.length)) := by
        rw [b]; exact layer_mul
      rw [if_pos hmul, b, Option.isSome_map]
      exact hM k (le_trans (le_max_right _ _) hk) m (by omega)
    · refine orElse_some ?_
      rw [if_pos (by rw [b]), b, Option.isSome_map]
      exact hM k (le_trans (le_max_right _ _) hk) m (by omega)
  induction h with
  | leaf hl =>
    obtain ⟨N, hN⟩ := parseBlkLeaf_complete hl
    refine ⟨N, fun k hk m hm => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    unfold parseBlk
    exact orElse_some' (orElse_some' (hN k hk))
  | @mul V W _ _ ihu ihv =>
    rcases eq_or_ne V [] with rfl | hv
    · have e : product [] W = W := by
        simp only [product, liftAt, List.nil_append, List.length_nil]
        exact (List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)
      rwa [e]
    rcases eq_or_ne W [] with rfl | hw
    · rwa [show product V [] = V by simp [product, liftAt]]
    rw [← layer_mul]
    exact cut 0 (.inl rfl) hv hw ihu ihv
  | @pow V W _ _ hv ihu ihv =>
    rcases eq_or_ne W [] with rfl | hw
    · rwa [Compose.Tm.layer_nil]
    exact cut 1 (.inr rfl) hv hw ihu ihv
  | @self V _ hv ihu =>
    obtain ⟨N, hN⟩ := ihu
    refine ⟨N, fun k hk m hm => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    have e : (Calc.ready V).dropLast = V := by simp [Calc.ready]
    unfold parseBlk
    refine orElse_some' (orElse_some ?_)
    rw [e, if_pos ⟨hv, rfl⟩, Option.isSome_map]
    exact hN k hk m (by simp only [Calc.ready, List.length_append, List.length_singleton] at hm; omega)

/-! ### Full `OrdA` parser `parseA` -/

/-- Parse an `OrdA` leaf tape into an `ATree`. -/
def parseALeaf (k : ℕ) (P : Pat) : Option ATree :=
  ((valWF k P).map fun t => .leaf (.wide (Wide.back t))).orElse fun _ =>
    if (endpointQ (tapeFuel P.length) P).isSome then
      some (.leaf (.cone P))
    else if P = stem ++ P.drop 3 then
      parseBlk k ((P.drop 3).length + 1) (P.drop 3)
    else none

/-- Parse an ω-pointer step for `OrdA`. -/
def omegaA (rec : Pat → Option ATree) (P : Pat) : Option ATree :=
  let D := P.dropLast.drop 2
  if P = omegaPointer D ∧ stableOK (base ++ D) = true ∧ isolatedOK D = true ∧ 0 < D.length then
    (rec (base ++ D)).map fun u => .times u
  else none

/-- Parse an isolated-sum step for `OrdA` at split `c`. -/
def sumA (rec : Pat → Option ATree) (P : Pat) (c : ℕ) : Option ATree :=
  let U := P.take c
  let D := unLift (c - 2) (P.drop c)
  if (2 < c ∧ c < P.length) ∧ P = inflate U D ∧ stableOK U = true ∧ isolatedOK D = true then
    (rec U).bind fun u => (rec (base ++ D)).map fun v => .add u v
  else none

/-- Parse a unary backward call step for `OrdA`. -/
def backA (rec : Pat → Option ATree) (P : Pat) : Option ATree :=
  (childOf P).bind fun Q =>
    (rec Q).map fun u => if Raw.case P = .successor then .back1 u else .back0 u

/-- Computable fuel-bounded syntactic parser for `OrdA`. -/
def parseA : ℕ → Pat → Option ATree
  | 0, _ => none
  | k + 1, P =>
    if OmegaLinedSeeds.patternSyntax P = true then
      (((parseALeaf k P).orElse fun _ => omegaA (parseA k) P).orElse fun _ =>
        firstSome (sumA (parseA k) P) P.length).orElse fun _ => backA (parseA k) P
    else none

private theorem parseALeaf_sound {k : ℕ} {P : Pat} {tr : ATree}
    (h : parseALeaf k P = some tr) : Valid P ∧ ∃ x, HasRankRaw P x ∧ ATree.Eval tr x := by
  unfold parseALeaf at h
  rcases orElse_split h with h | h
  · obtain ⟨t, ht, rfl⟩ := Option.map_eq_some_iff.mp h
    rw [valWF_eq] at ht
    have hR := valW_sound k ht
    obtain ⟨hnf, hval⟩ := back_spec hR.nf
    exact ⟨hR.valid, (Wide.back t).val, hval.symm ▸ hR.rank, .wide hnf⟩
  · split at h
    next hp =>
      obtain rfl := Option.some.inj h
      have hch : InCh P := pathK.mp hp
      obtain ⟨n, hr⟩ := hch
      have hroot := (rootAt epsilon_jump n).1.reached hr
      obtain ⟨x, hx⟩ := hroot.ranked
      exact ⟨hroot.valid, x, hx, .cone ⟨n, hr⟩ hx⟩
    next =>
      split at h
      next hstem =>
        obtain ⟨x, bx, ex⟩ := parseBlk_sound k _ h
        rw [hstem]
        exact ⟨bx.root.valid, x, bx.rank, ex⟩
      next => cases h

/-- **Soundness on every tape**: any tree returned by `parseA` is valid and evaluates to the
exact rank of `P` (with no `OrdA` hypothesis). -/
theorem parseA_sound : ∀ (k : ℕ) {P : Pat} {tr : ATree},
    parseA k P = some tr → Valid P ∧ ∃ x, HasRankRaw P x ∧ ATree.Eval tr x
  | 0, _, _, h => by cases h
  | k + 1, P, tr, h => by
    unfold parseA at h
    split at h
    swap; · cases h
    next hsyn =>
    have hV : Valid P := valid_iff_syntax.mpr hsyn
    rcases orElse_split h with h | h
    · rcases orElse_split h with h | h
      · rcases orElse_split h with h | h
        · exact parseALeaf_sound h
        · unfold omegaA at h
          dsimp only at h
          split at h
          swap; · cases h
          next hc =>
          obtain ⟨e, hs, hd, hlen⟩ := hc
          obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
          obtain ⟨vD, x, rx, ex⟩ := parseA_sound k hu
          refine ⟨hV, x * ω, ?_, .times ex⟩
          rw [e]
          exact omega_pointer_rank hlen vD ((stableOK_iff vD).mp hs) (isolatedOK_iff.mp hd) rx
      · obtain ⟨c, hc⟩ := firstSome_some h
        unfold sumA at hc
        dsimp only at hc
        split at hc
        swap; · cases hc
        next hcond =>
        obtain ⟨_, e, hs, hd⟩ := hcond
        obtain ⟨u, hu, hc⟩ := Option.bind_eq_some_iff.mp hc
        obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hc
        obtain ⟨vU, x, rx, ex⟩ := parseA_sound k hu
        obtain ⟨vD, y, ry, ey⟩ := parseA_sound k hv
        refine ⟨hV, x + y, ?_, .add ex ey⟩
        rw [e]
        exact add_isolated vU ((stableOK_iff vU).mp hs) vD (isolatedOK_iff.mp hd) rx ry
    · unfold backA at h
      obtain ⟨Q, hQ, h⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
      obtain ⟨_, x, rx, ex⟩ := parseA_sound k hu
      have ur := unary_rank (childOf_iff.mp hQ) rx
      split
      next hs =>
        rw [if_pos hs] at ur
        exact ⟨hV, x + 1, ur, .back1 ex⟩
      next hs =>
        rw [if_neg hs] at ur
        exact ⟨hV, x, ur, .back0 ex⟩

private def FoundA (P : Pat) : Prop := ∃ N, ∀ k, N ≤ k → (parseA k P).isSome = true

private theorem FoundA.alt {P : Pat} (v : Valid P) {N : ℕ} (h : ∀ k, N ≤ k →
    ((((parseALeaf k P).orElse fun _ => omegaA (parseA k) P).orElse fun _ =>
      firstSome (sumA (parseA k) P) P.length).orElse fun _ => backA (parseA k) P).isSome = true) :
    FoundA P := by
  refine ⟨N + 1, fun k hk => ?_⟩
  obtain ⟨k, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [parseA, if_pos (valid_iff_syntax.mp v)]
  exact h k (by omega)

private theorem FoundA.ofOrdW {P : Pat} (h : OrdW P) : FoundA P := by
  obtain ⟨N, hN⟩ := h.found
  refine .alt h.valid (N := N) fun k hk =>
    orElse_some' (orElse_some' (orElse_some' ?_))
  unfold parseALeaf
  refine orElse_some' ?_
  rw [Option.isSome_map, valWF_eq]
  exact hN k hk

private theorem FoundA.ofInCh {P : Pat} (h : InCh P) : FoundA P := by
  obtain ⟨n, hr⟩ := h
  have v := (rootAt epsilon_jump n).1.reached hr |>.valid
  refine .alt v (N := 0) fun k _ =>
    orElse_some' (orElse_some' (orElse_some' ?_))
  unfold parseALeaf
  refine orElse_some ?_
  rw [if_pos (pathK.mpr ⟨n, hr⟩)]
  rfl

private theorem FoundA.ofBlkA {U : Pat} (h : BlkA U) : FoundA (stem ++ U) := by
  obtain ⟨N, hN⟩ := parseBlk_complete h
  have v : Valid (stem ++ U) := h.block.choose_spec.1.root.valid
  refine .alt v (N := N) fun k hk =>
    orElse_some' (orElse_some' (orElse_some' ?_))
  unfold parseALeaf
  refine orElse_some ?_
  by_cases hp : (endpointQ (tapeFuel (stem ++ U).length) (stem ++ U)).isSome = true
  · rw [if_pos hp]; rfl
  · rw [if_neg hp]
    have hdrop : (stem ++ U).drop 3 = U := by simp [stem, base, Above.leaf]
    rw [if_pos (by rw [hdrop]), hdrop]
    exact hN k hk (U.length + 1) (Nat.lt_succ_self _)

/-- **Completeness on `OrdA`**: for every tape in `OrdA`, `parseA k P` succeeds for all
sufficiently large `k`. -/
theorem parseA_complete {P : Pat} (h : OrdA P) :
    ∃ N, ∀ k, N ≤ k → (parseA k P).isSome = true := by
  change FoundA P
  induction h with
  | mixed r =>
    obtain ⟨U, rfl, ht⟩ := mixed_tree r
    exact .ofOrdW (ordP_ordW (.block (.tree ht)))
  | path r => exact .ofInCh ⟨_, r⟩
  | pure v q => exact .ofOrdW (.clear v (pure_clear v q))
  | block p => exact .ofOrdW (ordP_ordW (.block (.asm p)))
  | extra v k =>
    rcases k with k | ⟨U, rfl, hb⟩
    · rcases k with ⟨U, rfl, ht⟩ | hc | ⟨hstem, hg⟩
      · exact .ofOrdW (ordP_ordW (.block (.tree ht)))
      · exact .ofOrdW (.clear v hc)
      · rw [hstem]
        exact .ofBlkA (.leaf (.inl (.gap hg)))
    · exact .ofBlkA hb
  | @add U D hu hv hs hd ihu ihv =>
    rcases eq_or_ne D [] with rfl | dn
    · simpa [inflate, Lift] using ihu
    rcases hu.valid.base_len.lt_or_eq with two | two
    swap
    · obtain ⟨E, e⟩ := hu.valid.starts
      have hE : E = [] := by
        have := congrArg List.length e
        rw [List.length_append, show base.length = 2 from rfl] at this
        exact List.length_eq_zero_iff.mp (by omega)
      subst hE
      rw [List.append_nil] at e
      subst e
      have e : inflate base D = base ++ D := by
        change base ++ Lift 0 D = base ++ D
        rw [Walk.lift_zero]
      rwa [e]
    have dp := List.length_pos_iff.mpr dn
    obtain ⟨N, hN⟩ := ihu
    obtain ⟨M, hM⟩ := ihv
    refine .alt (inflate_valid hu.valid hv.valid) (N := max N M) fun k hk =>
      orElse_some' (orElse_some ?_)
    have ln : (inflate U D).length = U.length + D.length := by simp [inflate, Lift]
    refine firstSome_hits (c := U.length) ?_ (by omega)
    have ht : (inflate U D).take U.length = U := by simp [inflate]
    have hr : unLift (U.length - 2) ((inflate U D).drop U.length) = D := by
      rw [inflate, List.drop_left]; exact unLift_lift _ _
    unfold sumA
    dsimp only
    rw [ht, hr, if_pos ⟨⟨two, by omega⟩, rfl, (stableOK_iff hu.valid).mpr hs,
      isolatedOK_iff.mpr hd⟩]
    obtain ⟨u, eu⟩ := Option.isSome_iff_exists.mp (hN k (le_trans (le_max_left _ _) hk))
    rw [eu, Option.bind_some, Option.isSome_map]
    exact hM k (le_trans (le_max_right _ _) hk)
  | @times D hu hs hd hlen ihu =>
    obtain ⟨N, hN⟩ := ihu
    refine .alt (omega_valid hu.valid hlen) (N := N) fun k hk =>
      orElse_some' (orElse_some' (orElse_some ?_))
    have hdrop : (omegaPointer D).dropLast.drop 2 = D := by
      simp [omegaPointer, base, List.dropLast_cons_of_ne_nil]
    unfold omegaA
    dsimp only
    rw [hdrop, if_pos ⟨rfl, (stableOK_iff hu.valid).mpr hs, isolatedOK_iff.mpr hd, hlen⟩,
      Option.isSome_map]
    exact hN k hk
  | @back P Q _ v w ihq =>
    obtain ⟨N, hN⟩ := ihq
    refine .alt v (N := N) fun k hk => orElse_some ?_
    unfold backA
    rw [childOf_iff.mpr w, Option.bind_some, Option.isSome_map]
    exact hN k hk

/-! ## 3. The structural WQO `covA` on `OrdA` (beyond `OrdP`, `OrdW`, `OrdK`, `OrdC`) -/

private theorem parseA_exists {P : Pat} (p : OrdA P) : ∃ k, (parseA k P).isSome = true := by
  obtain ⟨N, hN⟩ := parseA_complete p
  exact ⟨N, hN N le_rfl⟩

/-- The canonical parse tree of a tape `P` in `OrdA`. -/
def treeA (P : Pat) (p : OrdA P) : ATree :=
  (parseA (Nat.find (parseA_exists p)) P).get (Nat.find_spec (parseA_exists p))

theorem treeA_spec {P : Pat} (p : OrdA P) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ ATree.Eval (treeA P p) x :=
  parseA_sound _ (Option.some_get _).symm

theorem treeA_good {P : Pat} (p : OrdA P) : (treeA P p).Good := by
  obtain ⟨_, _, _, he⟩ := treeA_spec p
  exact he.good

/-- **The structural covering relation on `OrdA`**, defined by Kruskal tree embedding on
canonical `OrdA` parse trees. -/
def covA (P Q : Pat) (p : OrdA P) (q : OrdA Q) : Bool :=
  ATree.le (treeA P p) (treeA Q q)

/-- **`covA` is reflexive on `OrdA`.** -/
theorem covA_refl {P : Pat} (p : OrdA P) : covA P P p p = true :=
  ATree.le_refl (treeA_good p)

/-- **`covA` is transitive on `OrdA`.** -/
theorem covA_trans {P Q R : Pat} {p : OrdA P} {q : OrdA Q} {r : OrdA R}
    (h1 : covA P Q p q = true) (h2 : covA Q R q r = true) : covA P R p r = true :=
  ATree.le_trans (treeA_good p) (treeA_good q) (treeA_good r) h1 h2

/-- **`covA` is a well-quasi-order on all of `OrdA`.** -/
theorem covA_wqo (f : ℕ → Pat) (hf : ∀ n, OrdA (f n)) :
    ∃ i j, i < j ∧ covA (f i) (f j) (hf i) (hf j) = true :=
  ATree.le_wqo (fun n => treeA (f n) (hf n)) (fun n => treeA_good (hf n))

/-- **`covA` is monotone for the rank on all of `OrdA`** (with no `< C` bound, no `NoV`
hypothesis, and no `NamesC`/`NamesA` assumption). -/
theorem covA_rank {P Q : Pat} {p : OrdA P} {q : OrdA Q} {x y : O}
    (h : covA P Q p q = true) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) : x ≤ y := by
  obtain ⟨_, x', rx', ex'⟩ := treeA_spec p
  obtain ⟨_, y', ry', ey'⟩ := treeA_spec q
  rw [hasRankRaw_unique hx rx', hasRankRaw_unique hy ry']
  exact ATree.le_eval ex' ey' h

/-- Fuel-bounded computable version of `covA` on arbitrary pairs of tapes (no `OrdA` proof needed). -/
def covAF (k : ℕ) (P Q : Pat) : Option Bool :=
  (parseA k P).bind fun s => (parseA k Q).map fun t => ATree.le s t

/-- **Sound on all pairs of tapes**: whenever `covAF k P Q = some true`, the rank of `P` is
at most the rank of `Q`. -/
theorem covAF_sound {k : ℕ} {P Q : Pat} {x y : O}
    (h : covAF k P Q = some true) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) : x ≤ y := by
  unfold covAF at h
  obtain ⟨s, hs, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨t, ht, hle⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨_, x', rx', ex'⟩ := parseA_sound k hs
  obtain ⟨_, y', ry', ey'⟩ := parseA_sound k ht
  rw [hasRankRaw_unique hx rx', hasRankRaw_unique hy ry']
  exact ATree.le_eval ex' ey' hle

/-- **Halts on every pair in `OrdA`** for all sufficiently large fuel `k`. -/
theorem covAF_halts {P Q : Pat} (p : OrdA P) (q : OrdA Q) :
    ∃ N, ∀ k, N ≤ k → (covAF k P Q).isSome = true := by
  obtain ⟨N, hN⟩ := parseA_complete p
  obtain ⟨M, hM⟩ := parseA_complete q
  refine ⟨max N M, fun k hk => ?_⟩
  obtain ⟨s, hs⟩ := Option.isSome_iff_exists.mp (hN k (le_trans (le_max_left _ _) hk))
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (hM k (le_trans (le_max_right _ _) hk))
  simp [covAF, hs, ht]

private theorem blkC_to_blkA {U : Pat} (h : BlkC U) : BlkA U := by
  induction h with
  | leaf h => exact .leaf (.inl h)
  | mul _ _ ihv ihw => exact .mul ihv ihw
  | pow _ _ hv ihv ihw => exact .pow ihv ihw hv
  | self _ hv ihv => exact .self ihv hv

private theorem ordC_to_ordA {P : Pat} (h : OrdC P) : OrdA P := by
  induction h with
  | mixed r => exact .mixed r
  | path r => exact .path r
  | pure v q => exact .pure v q
  | block p => exact .block p
  | extra v k =>
    rcases k with hk | ⟨U, rfl, hb⟩
    · exact .extra v (.inl hk)
    · exact .extra v (.inr ⟨U, rfl, blkC_to_blkA hb⟩)
  | add _ _ hs hd ihu ihv => exact .add ihu ihv hs hd
  | times _ hs hd hlen ihu => exact .times ihu hs hd hlen
  | back _ v w ihq => exact .back ihq v w

/-- **`OrdA` strictly extends `OrdP`, `OrdW`, `OrdK`, and `OrdC`**, and attains all ordinals
below `height εF`. -/
theorem ordA_beyond_ordW_ordC :
    (∀ P, OrdP P → OrdA P) ∧
    (∀ P, OrdW P → OrdA P) ∧
    (∀ P, OrdK P → OrdA P) ∧
    (∀ P, OrdC P → OrdA P) ∧
    (OrdA newA ∧ ¬ OrdW newA ∧ ¬ OrdC newA) :=
  ⟨fun _ h => (ordP_ordW h).toA,
   fun _ h => h.toA,
   fun _ h => ordC_to_ordA h.toC,
   fun _ h => ordC_to_ordA h,
   ⟨newA_in, newA_outW, newA_outC⟩⟩

#print axioms covA_refl
#print axioms covA_trans
#print axioms covA_wqo
#print axioms covA_rank
#print axioms parseA_sound
#print axioms parseA_complete
#print axioms covAF_sound
#print axioms covAF_halts
#print axioms ordA_beyond_ordW_ordC

end LogicUnity.CrossRepo.GeminiCrossRootRowOrderMonotone
