import Alexander313.Carlson.ComputablePointedPresentation
import Alexander313.Carlson.CoreIsominimal
import Proofs.N61.MixedAdmission

/-!
# Carlson's least copies and comparator on original unmarked order-two codes

The unconditional results use the positive covering semantics. The last theorem
isolates the local agreement needed to transport least maxima to another system.
-/
namespace LogicUnity.CrossRepo.RnCarlson313

open OriginalProblems.Patterns Alexander313.Carlson
open Alexander313.Carlson.Finite Alexander313.Carlson.ComputablePointedPresentation
open Proofs.N61 (rawRowBit primrec_rawRowBit)

def edges (c k : ℕ) : Finset (ℚ × ℚ) :=
  (((Finset.range (size c)) ×ˢ (Finset.range (size c))).filter
    (fun ij => rawRowBit c k ij.1 ij.2 = true)).image (fun ij => ((ij.1 : ℚ),(ij.2 : ℚ)))

def seed (c : ℕ) : RationalPresentation :=
  ⟨(Finset.range (size c)).image (fun i : ℕ => (i : ℚ)), edges c 1, edges c 2⟩

variable {c : ℕ}

def slot (i : Fin (size c)) : ℚ := i.val

theorem slot_mono : StrictMono (slot (c := c)) :=
  fun _ _ h => Nat.cast_lt.mpr h

theorem mem {x : ℚ} : x ∈ (seed c).toStr.U ↔ ∃ i : Fin (size c), slot i = x := by
  change x ∈ (Finset.range (size c)).image (fun i : ℕ => (i : ℚ)) ↔ _
  simp only [Finset.mem_image, Finset.mem_range]
  exact ⟨fun ⟨i,h,e⟩ => ⟨⟨i,h⟩,e⟩, fun ⟨i,e⟩ => ⟨i,i.2,e⟩⟩

theorem inside (i : Fin (size c)) : slot i ∈ (seed c).toStr.U := mem.mpr ⟨i,rfl⟩

private theorem edge {k : ℕ} (hk : k ≠ 0) (i j : Fin (size c)) :
    (slot i, slot j) ∈ edges c k ↔ rel c k i j := by
  simp [edges, Finset.mem_image, rel, hk, slot, rawRowBit]

theorem first (i j : Fin (size c)) :
    (seed c).toStr.r₁ (slot i) (slot j) ↔ rel c 1 i j := edge (by decide) i j

theorem second (i j : Fin (size c)) :
    (seed c).toStr.r₂ (slot i) (slot j) ↔ rel c 2 i j := edge (by decide) i j

private theorem zero (i j : Fin (size c)) :
    slot i ≤ slot j ↔ rel c 0 i j := slot_mono.le_iff_le

/-- In the respect clause, the apparently missing first-row premise follows
from the subrelation and convexity laws. -/
theorem pattern_iff : pattern 2 c ↔ 0 < size c ∧ (seed c).toStr.IsPattern := by
  constructor
  · intro h
    have h₁ (i j l : Fin (size c)) := h.2 0 (by decide) i i.2 j j.2 l l.2
    have h₂ (i j l : Fin (size c)) := h.2 1 (by decide) i i.2 j j.2 l l.2
    refine ⟨h.1, ?_⟩
    constructor <;> intro x hx <;> obtain ⟨i,rfl⟩ := mem.mp hx
    · intro y hy; obtain ⟨j,rfl⟩ := mem.mp hy
      exact fun e => (zero i j).mpr ((h₁ i j j).2.1 ((first i j).mp e))
    · intro y hy; obtain ⟨j,rfl⟩ := mem.mp hy
      exact fun e => (first i j).mpr ((h₂ i j j).2.1 ((second i j).mp e))
    · exact (first i i).mpr (h₁ i i i).1
    · exact (second i i).mpr (h₂ i i i).1
    all_goals
      intro y hy z hz
      obtain ⟨j,rfl⟩ := mem.mp hy
      obtain ⟨l,rfl⟩ := mem.mp hz
      simp only [first, second, zero]
    · exact (h₁ i j l).2.2.1
    · exact (h₂ i j l).2.2.1
    · exact (h₁ i j l).2.2.2
    · intro a b d e
      exact (h₂ i j l).2.2.2 ((h₁ i j l).2.2.2 a b ((h₂ i l l).2.1 d)) e d
  · rintro ⟨hn,h⟩
    refine ⟨hn, ?_⟩
    intro k hk x hx y hy z hz
    let i : Fin (size c) := ⟨x,hx⟩
    let j : Fin (size c) := ⟨y,hy⟩
    let l : Fin (size c) := ⟨z,hz⟩
    have a := inside i
    have b := inside j
    have d := inside l
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact ⟨(first i i).mp (h.refl₁ _ a),
        fun e => (zero i j).mp (h.le₁ _ a _ b ((first i j).mpr e)),
        fun e f => (first i l).mp (h.trans₁ _ a _ b _ d ((first i j).mpr e) ((first j l).mpr f)),
        fun e f g => (first i j).mp (h.convex₁ _ a _ b _ d
          ((zero i j).mpr e) ((zero j l).mpr f) ((first i l).mpr g))⟩
    · exact ⟨(second i i).mp (h.refl₂ _ a),
        fun e => (first i j).mp (h.sub₂ _ a _ b ((second i j).mpr e)),
        fun e f => (second i l).mp (h.trans₂ _ a _ b _ d ((second i j).mpr e) ((second j l).mpr f)),
        fun e f g => (second i j).mp (h.respect₂ _ a _ b _ d
          (h.le₁ _ a _ b ((first i j).mpr e)) (h.le₁ _ b _ d ((first j l).mpr f))
          ((second i l).mpr g) ((first j l).mpr f))⟩

open PrimitiveFiniteOperations PrimitiveRationalData

private theorem cast_primrec : Primrec (fun n : ℕ => (n : ℚ)) :=
  (rat_mkRat.comp int_ofNat (Primrec.const 1)).of_eq fun n => by simp [Rat.mkRat_one]

private theorem size_primrec : Primrec size := Primrec.fst.comp Primrec.unpair

private theorem edges_primrec (k : ℕ) : Primrec (fun c => edges c k) := by
  have bit : PrimrecRel (fun (c : ℕ) (ij : ℕ × ℕ) => rawRowBit c k ij.1 ij.2 = true) :=
    Primrec.eq.comp (primrec_rawRowBit.comp
      (Primrec.fst.pair ((Primrec.const k).pair Primrec.snd))) (Primrec.const true)
  have img : Primrec₂ (fun (_ : ℕ) (ij : ℕ × ℕ) => ((ij.1 : ℚ), (ij.2 : ℚ))) :=
    ((cast_primrec.comp (Primrec.fst.comp Primrec.snd)).pair
      (cast_primrec.comp (Primrec.snd.comp Primrec.snd))).to₂
  have r := finset_range.comp size_primrec
  exact (finset_image img).comp Primrec.id
    ((finset_filter bit).comp Primrec.id (finset_product.comp r r))

theorem seed_primrec : Primrec seed := by
  have img : Primrec₂ (fun (_ : ℕ) (i : ℕ) => (i : ℚ)) := (cast_primrec.comp Primrec.snd).to₂
  exact PrimitiveRationalPresentation.mk_primrec
    ((finset_image img).comp Primrec.id (finset_range.comp size_primrec))
    (edges_primrec 1) (edges_primrec 2)

def pointCode (c i : ℕ) := Encodable.encode (seed c, (i : ℚ))
def topCode (c : ℕ) := pointCode c (size c - 1)

theorem topCode_primrec : Primrec topCode :=
  Primrec.encode.comp (seed_primrec.pair
    (cast_primrec.comp (Primrec.nat_sub.comp size_primrec (Primrec.const 1))))

def rows : Rows
  | 0 => (· ≤ ·)
  | 1 => R1
  | 2 => R2
  | _ => fun _ _ => False

noncomputable def coord (c : ℕ) (i : Fin (size c)) := label (pointCode c i)
noncomputable def value (c : ℕ) := label (topCode c)

def test (p : ℕ × ℕ) := (comparison (topCode p.1) (topCode p.2)).2.1

theorem test_computable : Computable test :=
  Computable.fst.comp (Computable.snd.comp (comparison_computable.comp
    (topCode_primrec.to_comp.comp Computable.fst) (topCode_primrec.to_comp.comp Computable.snd)))

theorem test_correct (a b : ℕ) : test (a,b) = true ↔ value a ≤ value b :=
  (comparison_correct _ _).2.1

private def input (hc : pattern 2 c) : CoreSeed := ⟨seed c,(pattern_iff.mp hc).2⟩

private theorem coord_eq (hc : pattern 2 c) (i : Fin (size c)) :
    coord c i = (coreRealization (input hc)).label (slot i) := by
  let p : PointedPattern := ⟨input hc,slot i,inside i⟩
  change label (encodePoint p) = p.iota
  rw [label, point_encodePoint]

theorem exact_rows (hc : pattern 2 c) (i j : Fin (size c)) :
    (rel c 1 i j ↔ R1 (coord c i) (coord c j)) ∧
    (rel c 2 i j ↔ R2 (coord c i) (coord c j)) := by
  rw [coord_eq hc, coord_eq hc, ← first, ← second]
  exact (coreRealization (input hc)).seed_isIso.2.2 _ (inside i) _ (inside j)

theorem coord_covers (hc : pattern 2 c) : covers rows 2 c (coord c) := by
  have mono : StrictMono (coord c) := by
    intro i j h
    rw [coord_eq hc, coord_eq hc]
    exact (coreRealization (input hc)).seed_covering.1 _ (inside i) _ (inside j) (slot_mono h)
  refine ⟨mono, ?_⟩
  intro k hk i j e
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · exact mono.monotone (show i ≤ j from e)
  · exact (exact_rows hc i j).1.mp e
  · exact (exact_rows hc i j).2.mp e

theorem coord_le (hc : pattern 2 c) {f} (hf : covers rows 2 c f) (i : Fin (size c)) :
    coord c i ≤ f i := by
  letI : Nonempty (Fin (size c)) := ⟨i⟩
  let g := f ∘ Function.invFun (slot (c := c))
  have eq (j : Fin (size c)) : g (slot j) = f j :=
    congrArg f (Function.leftInverse_invFun slot_mono.injective j)
  rw [coord_eq hc, ← eq i]
  apply (coreRealization (input hc)).seed_minimal _ (inside i)
  change (seed c).toStr.CoveringR g
  refine ⟨?_,?_,?_⟩
  all_goals
    intro x hx y hy
    obtain ⟨j,rfl⟩ := mem.mp hx
    obtain ⟨l,rfl⟩ := mem.mp hy
    rw [eq,eq]
  · exact fun e => hf.1 (slot_mono.lt_iff_lt.mp e)
  · exact fun e => hf.2 1 (by decide) j l ((first j l).mp e)
  · exact fun e => hf.2 2 le_rfl j l ((second j l).mp e)

/-- No user-supplied mark. The final index realizes the least attainable maximum. -/
theorem valueIs_value (hc : pattern 2 c) : valueIs rows 2 c (value c) := by
  let t : Fin (size c) := ⟨size c - 1, by have := hc.1; omega⟩
  have h := coord_covers hc
  change valueIs rows 2 c (coord c t)
  refine ⟨⟨coord c,h,⟨⟨t,rfl⟩,?_⟩⟩,?_⟩
  · rintro _ ⟨i,rfl⟩
    apply h.1.monotone
    exact Fin.le_def.mpr (by dsimp [t]; omega)
  · rintro β ⟨f,hf,hm⟩
    exact (coord_le hc hf t).trans (hm.2 ⟨t,rfl⟩)

/-- The entire least vector is a single isominimal set. -/
theorem isominimal (hc : pattern 2 c) :
    IsominimalOrdinalSet (Finset.univ.image (coord c)) := by
  let A := coreRealization (input hc)
  have eq : Finset.univ.image (coord c) = (A.ordinal.stagePattern 0).U := by
    change _ = (A.sequence.stage 0).U.image A.label
    rw [A.seed]
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨slot i,inside i,(coord_eq hc i).symm⟩
    · rintro ⟨y,hy,rfl⟩
      obtain ⟨i,rfl⟩ := mem.mp (show y ∈ (seed c).toStr.U from hy)
      exact ⟨i,coord_eq hc i⟩
  rw [eq]
  exact fun _ _ e hle => A.ordinal.stage_isominimal 0 e hle

theorem value_lt_coreBound (c : ℕ) : value c < coreBound := label_lt_coreBound _

def CoreAgreement (R : Rows) : Prop :=
  ∀ k ≤ 2, ∀ x y, x < coreBound → y < coreBound → (R k x y ↔ rows k x y)

/-- A competing cover with smaller maximum must itself lie wholly in the core. -/
theorem transfer {R : Rows} (h : CoreAgreement R) (hc : pattern 2 c) :
    valueIs R 2 c (value c) := by
  obtain ⟨⟨f,hf,ht⟩,hmin⟩ := valueIs_value hc
  have low (i) : f i < coreBound := (ht.2 ⟨i,rfl⟩).trans_lt (value_lt_coreBound c)
  refine ⟨⟨f,⟨hf.1,fun k hk i j e =>
    (h k hk _ _ (low i) (low j)).mpr (hf.2 k hk i j e)⟩,ht⟩,?_⟩
  rintro β ⟨g,hg,hm⟩
  by_cases hb : β < coreBound
  · have small (i) : g i < coreBound := (hm.2 ⟨i,rfl⟩).trans_lt hb
    exact hmin ⟨g,⟨hg.1,fun k hk i j e =>
      (h k hk _ _ (small i) (small j)).mp (hg.2 k hk i j e)⟩,hm⟩
  · exact (value_lt_coreBound c).le.trans (le_of_not_gt hb)

end LogicUnity.CrossRepo.RnCarlson313
