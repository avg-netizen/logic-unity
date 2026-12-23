import LogicUnity.CrossRepo.RoadCrossRootWqoVemb
import LogicUnity.CrossRepo.RoadCrossRootOpsClass

/-!
# CROSS-ROOT: a structural well-quasi-order on `OrdP` and `OrdZ`

Letters are compared by the embedding `Tr.le` of the canonical trees of their descriptions (`ixLe`), sums and powers by `Te.emb`.

* `covP P Q p q`: the embedding of the terms of the ranks of two tapes of `OrdP`. It depends on the ranks only (`covP_ranks`).
* **`covP_rank`**: monotone for the ranks. `covP_refl`, `covP_trans`, **`covP_wqo`**, `covP_equiv`: a partial order on the ranks of the class.
* **`covP_base`**: on tapes over blocks of the recursive class it is `cov`.
* `covPT`: with the embedding of the rows: a well-partial-order on the tapes of `OrdP`.
* `covZ`: the same through the reader of `OrdZ`; `covZ_eq`: it is `covP`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
variable {U V W P Q R P' Q' : Pat} {D E F : Ix} {s t : Te Ix} {x y : O}

/-- Letters: the canonical trees embed. -/
def ixLe (D E : Ix) : Bool := (treeW D.d).le (treeW E.d)
theorem ixLe_refl (D : Ix) : ixLe D D = true := Tr.le_refl _
theorem ixLe_trans (D E F : Ix) (h : ixLe D E = true) (k : ixLe E F = true) : ixLe D F = true := Tr.le_trans _ h k
theorem ixLe_wqo : WellQuasiOrdered fun D E => ixLe D E = true := fun f => Tr.le_wqo fun n => treeW (f n).d
theorem ixLe_rank (D E : Ix) (a : Att D.d) (b : Att E.d) (h : ixLe D E = true) : D.pos ≤ E.pos := by
  have k := Tr.le_rank _ h (treeW_desc D.ok a) (treeW_desc E.ok b)
  rw [← D.rank_eq,← E.rank_eq] at k
  exact epsilon_jump.normal.strictMono.le_iff_le.mp k

theorem allAtt_iff : ∀ {t : Te Ix}, AllAtt t ↔ Te.All (fun D => Att D.d) t
  | .z => Iff.rfl
  | .pw _ _ => and_congr allAtt_iff allAtt_iff
  | .ep _ _ => and_congr Iff.rfl allAtt_iff

/-- **The embedding of terms over descriptions.** -/
def tzLe (s t : Te Ix) : Bool := Te.emb ixLe s t
theorem tzLe_refl (t : Te Ix) : tzLe t t = true := Te.emb_refl ixLe_refl t
theorem tzLe_trans {s t u : Te Ix} (h : tzLe s t = true) (k : tzLe t u = true) : tzLe s u = true := Te.emb_trans ixLe_trans u h k
theorem tzLe_wqo : WellQuasiOrdered fun s t => tzLe s t = true := Te.emb_wqo ixLe_wqo ixLe_refl ixLe_trans
theorem tzLe_val (a : AllAtt s) (b : AllAtt t) (h : tzLe s t = true) : vl s ≤ vl t :=
  Te.emb_val (K:=fun D => Att D.d) ixLe_rank t (allAtt_iff.mp a) (allAtt_iff.mp b) h

/-! ## Tapes -/

/-- **The covering on `OrdP`.** -/
def covP (P Q : Pat) (p : OrdP P) (q : OrdP Q) : Bool := tzLe (termP P p) (termP Q q)

theorem termP_eq (p : OrdP P) (n : Nz t) (r : HasRankRaw P (vl t)) : termP P p = t :=
  Te.val_inj (termP_spec p).nf n (hasRankRaw_unique (termP_spec p).rank r)
theorem termP_same (p : OrdP P) (q : OrdP Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q x) : termP P p = termP Q q := by
  refine termP_eq p (termP_spec q).nf ?_
  rw [← hasRankRaw_unique hy (termP_spec q).rank]; exact hx

/-- **Monotone for the ranks.** -/
theorem covP_rank {p : OrdP P} {q : OrdP Q} (h : covP P Q p q = true) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) : x ≤ y := by
  rw [hasRankRaw_unique hx (termP_spec p).rank,hasRankRaw_unique hy (termP_spec q).rank]
  exact tzLe_val (termP_all p) (termP_all q) h
theorem covP_refl (p : OrdP P) : covP P P p p = true := tzLe_refl _
theorem covP_trans {p : OrdP P} {q : OrdP Q} {r : OrdP R} (h : covP P Q p q = true) (k : covP Q R q r = true) : covP P R p r = true := tzLe_trans h k
/-- **A well-quasi-order on the class**, by Kruskal's theorem. -/
theorem covP_wqo (f : ℕ → Pat) (h : ∀ n, OrdP (f n)) : ∃ i j, i < j ∧ covP (f i) (f j) (h i) (h j) = true := tzLe_wqo fun n => termP (f n) (h n)

/-- **No choices**: tapes of equal ranks are not separated. -/
theorem covP_ranks (p : OrdP P) (p' : OrdP P') (q : OrdP Q) (q' : OrdP Q') (a : HasRankRaw P x) (a' : HasRankRaw P' x) (b : HasRankRaw Q y) (b' : HasRankRaw Q' y) :
    covP P Q p q = covP P' Q' p' q' := by rw [covP,covP,termP_same p p' a a',termP_same q q' b b']
theorem covP_equiv (p : OrdP P) (q : OrdP Q) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) : (covP P Q p q = true ∧ covP Q P q p = true) ↔ x = y := by
  refine ⟨fun h => le_antisymm (covP_rank h.1 hx hy) (covP_rank h.2 hy hx),?_⟩
  rintro rfl
  rw [covP,covP,termP_same p q hx hy]
  exact ⟨tzLe_refl _,tzLe_refl _⟩

/-- **On the recursive class it is `cov`.** -/
theorem covP_base (hU : TreeBase U) (hV : TreeBase V) (p : OrdP (stem++U)) (q : OrdP (stem++V)) : covP _ _ p q = cov U V := by
  have one : ∀ {U : Pat}, TreeBase U → ∀ p : OrdP (stem++U), ∃ D : Ix, descT U = some D.d ∧ termP _ p = .ep D .z := by
    intro U h p
    obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp ((descT_class U).mpr h)
    have r := descT_sound hD
    exact ⟨⟨D,r.ok⟩,hD,termP_eq p (atom_nz _) (by rw [vl_atom]; exact r.block.rank)⟩
  obtain ⟨D,hD,e⟩ := one hU p
  obtain ⟨E,hE,e'⟩ := one hV q
  rw [covP,e,e',tzLe,Te.emb_atom,cov_eq hD hE]; rfl

/-! ## With the rows -/

def covPT (P Q : Pat) (p : OrdP P) (q : OrdP Q) : Bool := covP P Q p q && rowsLe P Q
theorem covPT_iff {p : OrdP P} {q : OrdP Q} : covPT P Q p q = true ↔ covP P Q p q = true ∧ rowsLe P Q = true := Bool.and_eq_true_iff
theorem covPT_refl (p : OrdP P) : covPT P P p p = true := covPT_iff.mpr ⟨covP_refl p,refl_of (fun l m => subL rowLe l m = true) P⟩
theorem covPT_trans {p : OrdP P} {q : OrdP Q} {r : OrdP R} (h : covPT P Q p q = true) (k : covPT Q R q r = true) : covPT P R p r = true := by
  rw [covPT_iff] at *
  exact ⟨covP_trans h.1 k.1,trans_of (fun l m => subL rowLe l m = true) h.2 k.2⟩
theorem rowsLe_antisymm (h : rowsLe P Q = true) (k : rowsLe Q P = true) : P = Q := by
  refine subL_antisymm (fun a b p q => ?_) h k
  rw [rowLe,Bool.and_eq_true] at p q
  refine Prod.ext (subL_antisymm (fun m n s t => ?_) p.1 q.1) ?_
  · simp only [decide_eq_true_eq] at s t; omega
  · have s := p.2; have t := q.2; simp only [decide_eq_true_eq] at s t; omega
/-- **A partial order on the tapes of the class.** -/
theorem covPT_antisymm {p : OrdP P} {q : OrdP Q} (h : covPT P Q p q = true) (k : covPT Q P q p = true) : P = Q :=
  rowsLe_antisymm (covPT_iff.mp h).2 (covPT_iff.mp k).2
/-- **A well-quasi-order.** -/
theorem covPT_wqo (f : ℕ → Pat) (h : ∀ n, OrdP (f n)) : ∃ i j, i < j ∧ covPT (f i) (f j) (h i) (h j) = true := by
  haveI : IsPreorder (Te Ix) fun s t => tzLe s t = true := { refl := tzLe_refl, trans := fun _ _ _ => tzLe_trans }
  obtain ⟨g,hg⟩ := tzLe_wqo.exists_monotone_subseq fun n => termP (f n) (h n)
  obtain ⟨i,j,l,q⟩ := (subL_wqo rowLe_wqo) fun n => f (g n)
  exact ⟨g i,g j,g.strictMono l,covPT_iff.mpr ⟨hg i j l.le,q⟩⟩

/-! ## The class `OrdZ` -/

/-- The covering through the reader of `OrdZ`. -/
def covZ (P Q : Pat) (p : OrdZ P) (q : OrdZ Q) : Bool := tzLe (termZ P p) (termZ Q q)
theorem covZ_eq (p : OrdZ P) (q : OrdZ Q) : covZ P Q p q = covP P Q p.toP q.toP := by
  rw [covZ,covP,termP_eq p.toP (termZ_spec p).1 (termZ_spec p).2.2,termP_eq q.toP (termZ_spec q).1 (termZ_spec q).2.2]
theorem covZ_rank {p : OrdZ P} {q : OrdZ Q} (h : covZ P Q p q = true) (hx : HasRankRaw P x) (hy : HasRankRaw Q y) : x ≤ y :=
  covP_rank ((covZ_eq p q).symm.trans h) hx hy
theorem covZ_wqo (f : ℕ → Pat) (h : ∀ n, OrdZ (f n)) : ∃ i j, i < j ∧ covZ (f i) (f j) (h i) (h j) = true := tzLe_wqo fun n => termZ (f n) (h n)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.ixLe_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tzLe_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tzLe_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tzLe_val
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covP_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covP_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covP_ranks
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covP_equiv
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covP_base
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covPT_trans
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covPT_antisymm
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covPT_wqo
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covZ_eq
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covZ_rank
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.covZ_wqo
