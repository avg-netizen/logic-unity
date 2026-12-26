-- Origin: logic-unity, module LogicUnity.CrossRepo.RoadCoreGenBack; 408 of 491 lines, cut by cut.py.
-- Author: Claude Opus 5.6 (co-author line of the commit).
import LogicUnity.CrossRepo.RoadCarlsonDef
import LogicUnity.CrossRepo.RoadCoreGenList
import LogicUnity.CrossRepo.RoadFreeExtCover

/-! # RoadCoreGenBack

38 of the 38 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RoadCoreGen.Emb:
`LogicUnity.CrossRepo.RoadCoreGen.Emb`, `LogicUnity.CrossRepo.RoadCoreGen.Im`,
`LogicUnity.CrossRepo.RoadCoreGen.bk`, `LogicUnity.CrossRepo.RoadCoreGen.lst`, `bk_mem`, `bk_eq`, `bk_mono`,
`Ii`, `cl`, `mem_im`, `lst_pt`, `lst_map`, `LogicUnity.CrossRepo.RoadCoreGen.zz`,
`LogicUnity.CrossRepo.RoadCoreGen.code`, `LogicUnity.CrossRepo.RoadCoreGen.zz_mono`,
`LogicUnity.CrossRepo.RoadCoreGen.zz_mem`, `LogicUnity.CrossRepo.RoadCoreGen.zz_surj`,
`LogicUnity.CrossRepo.RoadCoreGen.Dat.code_z`, `refl`.
-/

namespace LogicUnity.CrossRepo.RoadCoreGen

open Classical Ordinal OriginalProblems.Patterns Proofs.N61 RoadWallsAddDef RoadWallsAddHat RoadWallsAddCore

open PatMat.Add (principal_of_row target_principal)

open RoadCarlson (acov_zero)

open RoadFree (Pt Str Laws Tm Rea Ref1 Ref2 Refl2 Bel Cop Cof ev il ir single_lt_single map_lt_on map_le_on map_lt_iff pt_single single_le_cons lt_single map_ev)

variable {B : Type*} [LinearOrder B] [Nonempty B] {S T : Rows} {K : Str B} {φ : B → O} {X Y Z Z₀ Z₁ : Finset O} {a b x y : O} {h h₀ : O → O} {m : Prop}

/-- `φ` is an isomorphism of `K` onto its image. -/
structure Emb (S : Rows) (K : Str B) (φ : B → O) : Prop where
  laws : Laws K
  mono : ∀ x ∈ K.E, ∀ y ∈ K.E, x < y → φ x < φ y
  ind : ∀ x ∈ K.E, Ind (φ x)
  r1 : ∀ x ∈ K.E, ∀ l, Pt K.E l → [x] < l → (K.R1 x l ↔ S 1 (φ x) (l.map φ).sum)
  r2 : ∀ x ∈ K.E, ∀ y ∈ K.E, x < y → (K.R2 x y ↔ S 2 (φ x) (φ y))

/-- The sums over the image. -/
def Im (K : Str B) (φ : B → O) : Set O := SumsOf (φ '' K.E)

/-- The point with the image `x`. -/
noncomputable def bk (K : Str B) (φ : B → O) (x : O) : B := Function.invFunOn φ K.E x

/-- The list of the points whose images are the terms of `x`. -/
noncomputable def lst (K : Str B) (φ : B → O) (x : O) : List B := (nf x).map (bk K φ)

namespace Emb

variable (e : Emb S K φ)

lemma bk_mem {K : Str B} {φ : B → O} (hx : x ∈ φ '' K.E) : bk K φ x ∈ K.E ∧ φ (bk K φ x) = x :=
  ⟨Function.invFunOn_mem hx, Function.invFunOn_eq hx⟩

include e

lemma inj {x y : B} (hx : x ∈ K.E) (hy : y ∈ K.E) (h : φ x = φ y) : x = y := by
  rcases lt_trichotomy x y with l | l | l
  · exact absurd h (e.mono x hx y hy l).ne
  · exact l
  · exact absurd h (e.mono y hy x hx l).ne'

lemma bk_eq {x : B} (hx : x ∈ K.E) : bk K φ (φ x) = x :=
  let h := bk_mem (K := K) (φ := φ) ⟨x, hx, rfl⟩
  e.inj h.1 hx h.2

lemma lt_iff {x y : B} (hx : x ∈ K.E) (hy : y ∈ K.E) : φ x < φ y ↔ x < y := by
  refine ⟨fun l => ?_, e.mono x hx y hy⟩
  by_contra no
  rcases (not_lt.1 no).eq_or_lt with rfl | l'
  · exact l.false
  · exact l.not_gt (e.mono y hy x hx l')

lemma bk_mono : ∀ x ∈ φ '' K.E, ∀ y ∈ φ '' K.E, x < y → bk K φ x < bk K φ y := fun x hx y hy l => by
  have h1 := bk_mem hx; have h2 := bk_mem hy
  rw [← e.lt_iff h1.1 h2.1, h1.2, h2.2]; exact l

lemma Ii : ∀ x ∈ φ '' K.E, Ind x := by rintro _ ⟨x, hx, rfl⟩; exact e.ind x hx

lemma cl : Cl (Im K φ) := sums_cl e.Ii

lemma mem_im (hx : Ind x) : x ∈ Im K φ ↔ x ∈ φ '' K.E := by
  unfold Im SumsOf; simp [nf_ind hx]

lemma lst_pt (hx : x ∈ Im K φ) : Pt K.E (lst K φ x) :=
  Pt.map (E := φ '' K.E) ⟨hx, (nf_pt x).2⟩ e.bk_mono fun _ h => (bk_mem h).1

omit e in
lemma lst_map (hx : x ∈ Im K φ) : (lst K φ x).map φ = nf x := by
  unfold lst; rw [List.map_map]
  conv_rhs => rw [← List.map_id (nf x)]
  exact List.map_congr_left fun d hd => (bk_mem (hx d hd)).2

lemma lst_lt (hx : x ∈ Im K φ) (hy : y ∈ Im K φ) : lst K φ x < lst K φ y ↔ x < y := by
  unfold lst; rw [map_lt_iff e.bk_mono hx hy, nf_lt_iff]

lemma one_iff (hx : x ∈ φ '' K.E) (hy : y ∈ Im K φ) (l : x < y) : K.R1 (bk K φ x) (lst K φ y) ↔ S 1 x y := by
  have h := bk_mem hx
  have := e.lst_lt ((e.mem_im (e.Ii x hx)).2 hx) hy
  have l' := this.2 l
  unfold lst at l'; rw [nf_ind (e.Ii x hx)] at l'
  rw [e.r1 _ h.1 _ (e.lst_pt hy) l', h.2, lst_map hy, nf_sum]

lemma two_iff (hx : x ∈ φ '' K.E) (hy : y ∈ φ '' K.E) (l : x < y) : K.R2 (bk K φ x) (bk K φ y) ↔ S 2 x y := by
  rw [e.r2 _ (bk_mem hx).1 _ (bk_mem hy).1 (e.bk_mono x hx y hy l), (bk_mem hx).2, (bk_mem hy).2]

end Emb

/-- A finite structure `T` on `Z₀ ∪ Z₁`, and one covering of it in `Im K φ`. -/
structure Dat (S : Rows) (K : Str B) (φ : B → O) (Z₀ Z₁ : Finset O) (T : Rows) (h₀ : O → O) : Prop where
  cl : AddClosed ((Z₀ ∪ Z₁ : Finset O) : Set O)
  lt : ∀ x ∈ Z₀, ∀ y ∈ Z₁, x < y
  new : ∀ z ∈ Z₁, ∃ c ∈ nf z, c ∈ Z₁
  cov : ACov S 0 (Z₀ ∪ Z₁) h₀
  mem : ∀ x ∈ Z₀ ∪ Z₁, h₀ x ∈ Im K φ
  row : ∀ x ∈ Z₀ ∪ Z₁, ∀ y ∈ Z₀ ∪ Z₁, ∀ k, 1 ≤ k → k ≤ 2 → T k x y → ¬ (k = 1 ∧ x ∈ Z₀ ∧ y ∈ Z₁) → S k (h₀ x) (h₀ y)

/-- The list of the new indecomposables. -/
noncomputable def zz (Z₁ : Finset O) : Fin (Z₁.filter Ind).card → O := (Z₁.filter Ind).orderEmbOfFin rfl

/-- A term as an entry of a target. -/
noncomputable def code (K : Str B) (φ : B → O) (Z₁ : Finset O) (h₀ : O → O) (c : O) : B ⊕ₗ Fin (Z₁.filter Ind).card :=
  if q : ∃ i, zz Z₁ i = c then ir q.choose else il (bk K φ (h₀ c))

/-- The template. -/
noncomputable def tpl (K : Str B) (φ : B → O) (Z₀ Z₁ : Finset O) (T : Rows) (h₀ : O → O) : Tm B where
  n := (Z₁.filter Ind).card
  P1 := (Finset.univ ×ˢ Z₁.image fun w => (nf w).map (code K φ Z₁ h₀)).filter fun p => ∃ w ∈ Z₁, T 1 (zz Z₁ p.1) w ∧ zz Z₁ p.1 < w ∧
    p.2 = (nf w).map (code K φ Z₁ h₀)
  P2 := Finset.univ.filter fun p => T 2 (zz Z₁ p.1) (zz Z₁ p.2) ∧ p.1 < p.2
  Px := ((Z₀.image fun c => bk K φ (h₀ c)) ×ˢ Finset.univ).filter fun p => ∃ c ∈ Z₀, Ind c ∧ T 2 c (zz Z₁ p.2) ∧ p.1 = bk K φ (h₀ c)

lemma zz_mono : StrictMono (zz Z₁) := ((Z₁.filter Ind).orderEmbOfFin rfl).strictMono

lemma zz_mem (i) : zz Z₁ i ∈ Z₁ ∧ Ind (zz Z₁ i) := Finset.mem_filter.1 (Finset.orderEmbOfFin_mem _ rfl i)

lemma zz_surj (hx : x ∈ Z₁) (hi : Ind x) : ∃ i, zz Z₁ i = x := by
  have e : x ∈ Set.range ((Z₁.filter Ind).orderEmbOfFin rfl) := by
    rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hx, hi⟩)
  exact e

lemma mem_P1 {i} {t} : (i, t) ∈ (tpl K φ Z₀ Z₁ T h₀).P1 ↔ ∃ w ∈ Z₁, T 1 (zz Z₁ i) w ∧ zz Z₁ i < w ∧ t = (nf w).map (code K φ Z₁ h₀) := by
  refine Finset.mem_filter.trans (and_iff_right_of_imp ?_)
  rintro ⟨w, hw, -, -, rfl⟩
  exact Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_image_of_mem _ hw⟩

lemma mem_P2 {i j} : (i, j) ∈ (tpl K φ Z₀ Z₁ T h₀).P2 ↔ T 2 (zz Z₁ i) (zz Z₁ j) ∧ i < j :=
  Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))

lemma mem_Px {x : B} {i} : (x, i) ∈ (tpl K φ Z₀ Z₁ T h₀).Px ↔ ∃ c ∈ Z₀, Ind c ∧ T 2 c (zz Z₁ i) ∧ x = bk K φ (h₀ c) := by
  refine Finset.mem_filter.trans (and_iff_right_of_imp ?_)
  rintro ⟨c, hc, -, -, rfl⟩
  exact Finset.mem_product.2 ⟨Finset.mem_image_of_mem _ hc, Finset.mem_univ _⟩

namespace Dat

variable (d : Dat S K φ Z₀ Z₁ T h₀)

omit [LinearOrder B] in
lemma code_z [LinearOrder B] (i) : code K φ Z₁ h₀ (zz Z₁ i) = ir i := by
  have q : ∃ j, zz Z₁ j = zz Z₁ i := ⟨i, rfl⟩
  unfold code; rw [dif_pos q, zz_mono.injective q.choose_spec]

include d

lemma dis (hx : x ∈ Z₀) : x ∉ Z₁ := fun h => (d.lt x hx x h).false

lemma code_o (hx : x ∈ Z₀) : code K φ Z₁ h₀ x = il (bk K φ (h₀ x)) := by
  unfold code; rw [dif_neg]; rintro ⟨i, rfl⟩; exact d.dis hx (zz_mem i).1

/-- The terms of a point are old, or in the list. -/
lemma ent (hx : x ∈ Z₀ ∪ Z₁) {c : O} (hc : c ∈ nf x) : c ∈ Z₀ ∪ Z₁ ∧ Ind c ∧ (c ∈ Z₀ ∨ ∃ i, zz Z₁ i = c) := by
  have h1 := nf_mem d.cl (Finset.mem_coe.2 hx) c hc
  have h2 := (nf_pt x).1 c hc
  exact ⟨h1, h2, (Finset.mem_union.1 (Finset.mem_coe.1 h1)).imp_right fun h => zz_surj h h2⟩

lemma ent_old (hx : x ∈ Z₀) {c : O} (hc : c ∈ nf x) : c ∈ Z₀ := by
  refine (Finset.mem_union.1 (d.ent (Finset.mem_union_left _ hx) hc).1).resolve_right fun h => ?_
  exact (d.lt x hx c h).not_ge (nf_le hc)

lemma par {y : B} (h : (tpl K φ Z₀ Z₁ T h₀).Par y) : ∃ c ∈ Z₀, Ind c ∧ y = bk K φ (h₀ c) := by
  rcases h with ⟨i, h⟩ | ⟨i, t, h, h'⟩
  · obtain ⟨c, h1, h2, -, h3⟩ := mem_Px.1 h; exact ⟨c, h1, h2, h3⟩
  · obtain ⟨w, hw, -, -, rfl⟩ := mem_P1.1 h
    obtain ⟨c, hc, hy⟩ := List.mem_map.1 h'
    obtain ⟨h1, h2, h3 | ⟨j, rfl⟩⟩ := d.ent (Finset.mem_union_right _ hw) hc
    · rw [d.code_o h3] at hy
      have hy : (il (bk K φ (h₀ c)) : B ⊕ₗ Fin (Z₁.filter Ind).card) = il y := hy
      exact ⟨c, h3, h2, by simpa using hy.symm⟩
    · rw [code_z] at hy
      have hy : (ir j : B ⊕ₗ Fin (Z₁.filter Ind).card) = il y := hy
      simp at hy

/-- Each covering that agrees with the first one on `Z₀` realizes the template. -/
theorem rea (e : Emb S K φ) (c : ACov S 0 (Z₀ ∪ Z₁) h) (hm : ∀ x ∈ Z₀ ∪ Z₁, h x ∈ Im K φ) (ho : ∀ x ∈ Z₀, h x = h₀ x)
    (hr : ∀ x ∈ Z₀ ∪ Z₁, ∀ y ∈ Z₀ ∪ Z₁, ∀ k, 1 ≤ k → k ≤ 2 → T k x y → ¬ (k = 1 ∧ x ∈ Z₀ ∧ y ∈ Z₁) → S k (h x) (h y)) :
    Rea K (tpl K φ Z₀ Z₁ T h₀) id (fun i => bk K φ (h (zz Z₁ i))) ∧
      ∀ w ∈ Z₁, ((nf w).map (code K φ Z₁ h₀)).map (ev id fun i => bk K φ (h (zz Z₁ i))) = lst K φ (h w) := by
  have mz : ∀ i, zz Z₁ i ∈ Z₀ ∪ Z₁ := fun i => Finset.mem_union_right _ (zz_mem i).1
  have iz : ∀ i, h (zz Z₁ i) ∈ φ '' K.E := fun i => (e.mem_im (c.ind _ (mz i) (zz_mem i).2)).1 (hm _ (mz i))
  have lw : ∀ w ∈ Z₁, ((nf w).map (code K φ Z₁ h₀)).map (ev id fun i => bk K φ (h (zz Z₁ i))) = lst K φ (h w) := fun w hw => by
    have hw := Finset.mem_union_right Z₀ hw
    unfold lst
    rw [acov_lift d.cl c w hw, nf_lift (good_of_acov c) fun u hu => ⟨(d.ent hw hu).1, (d.ent hw hu).2.1⟩, List.map_map, List.map_map]
    refine List.map_congr_left fun u hu => ?_
    obtain ⟨-, -, h3 | ⟨j, rfl⟩⟩ := d.ent hw hu
    · simp only [Function.comp_apply]; rw [d.code_o h3, ho u h3]; rfl
    · simp only [Function.comp_apply]; rw [code_z]; rfl
  refine ⟨⟨fun i j ij => e.bk_mono _ (iz i) _ (iz j) (c.mono _ (mz i) _ (mz j) (zz_mono ij)), fun i => (Emb.bk_mem (iz i)).1, fun i t ht => ?_,
    fun i j ij => ?_, fun x i hx => ?_⟩, lw⟩
  · obtain ⟨w, hw, h1, h2, rfl⟩ := mem_P1.1 ht
    have hw' := Finset.mem_union_right Z₀ hw
    have := (e.one_iff (iz i) (hm w hw') (c.mono _ (mz i) _ hw' h2)).2 (hr _ (mz i) _ hw' 1 le_rfl one_le_two h1 fun q => d.dis q.2.1 (zz_mem i).1)
    rw [← lw w hw] at this; exact this
  · obtain ⟨h1, h2⟩ := mem_P2.1 ij
    rw [e.two_iff (iz i) (iz j) (c.mono _ (mz i) _ (mz j) (zz_mono h2))]
    exact hr _ (mz i) _ (mz j) 2 one_le_two le_rfl h1 fun q => by omega
  · obtain ⟨u, hu, iu, h1, rfl⟩ := mem_Px.1 hx
    have hu' := Finset.mem_union_left Z₁ hu
    have iu' : h u ∈ φ '' K.E := (e.mem_im (c.ind _ hu' iu)).1 (hm _ hu')
    show K.R2 (bk K φ (h₀ u)) _
    rw [← ho u hu, e.two_iff iu' (iz i) (c.mono _ hu' _ (mz i) (d.lt u hu _ (zz_mem i).1))]
    exact hr _ hu' _ (mz i) 2 one_le_two le_rfl h1 fun q => by omega

/-- Each realization of the template above the parameters gives a covering that agrees with the first one on `Z₀`. -/
theorem back (hS : presents (· ≤ 2) true S) (e : Emb S K φ) {g : Fin (Z₁.filter Ind).card → B} (hg : Rea K (tpl K φ Z₀ Z₁ T h₀) id g)
    (gp : ∀ c ∈ Z₀, Ind c → ∀ i, bk K φ (h₀ c) < g i) : ∃ h, ACov S 0 (Z₀ ∪ Z₁) h ∧ (∀ x ∈ Z₀, h x = h₀ x) ∧ (∀ i, h (zz Z₁ i) = φ (g i)) ∧
      (∀ x ∈ Z₁, h x ∈ Im K φ) ∧
      (∀ x ∈ Z₀ ∪ Z₁, ∀ y ∈ Z₀ ∪ Z₁, ∀ k, 1 ≤ k → k ≤ 2 → T k x y → ¬ (k = 1 ∧ x ∈ Z₀ ∧ y ∈ Z₁) → S k (h x) (h y)) ∧
      (∀ y ∈ K.E, (∀ i, g i < y) → (∀ c ∈ Z₀, h₀ c < φ y) → ∀ z ∈ Z₁, h z < φ y) ∧
      ∀ δ ∈ Im K φ, (∀ c ∈ nf δ, ∀ i, bk K φ c < g i) → ∀ z ∈ Z₁, δ < h z := by
  let χ : O → O := fun c => if q : ∃ i, zz Z₁ i = c then φ (g q.choose) else h₀ c
  have χz : ∀ i, χ (zz Z₁ i) = φ (g i) := fun i => by
    have q : ∃ j, zz Z₁ j = zz Z₁ i := ⟨i, rfl⟩
    simp only [χ, dif_pos q]; rw [zz_mono.injective q.choose_spec]
  have χo : ∀ c ∈ Z₀, χ c = h₀ c := fun c hc => by
    have q : ¬ ∃ j, zz Z₁ j = c := by rintro ⟨j, rfl⟩; exact d.dis hc (zz_mem j).1
    simp only [χ, dif_neg q]
  have mz : ∀ i, zz Z₁ i ∈ Z₀ ∪ Z₁ := fun i => Finset.mem_union_right _ (zz_mem i).1
  have io : ∀ c ∈ Z₀, Ind c → h₀ c ∈ φ '' K.E := fun c hc ic =>
    (e.mem_im (d.cov.ind _ (Finset.mem_union_left _ hc) ic)).1 (d.mem _ (Finset.mem_union_left _ hc))
  have ig : ∀ i, φ (g i) ∈ φ '' K.E := fun i => ⟨g i, hg.mem i, rfl⟩
  have cs : ∀ c ∈ Z₀ ∪ Z₁, Ind c → c ∈ Z₀ ∨ ∃ i, zz Z₁ i = c := fun c hc ic => (d.ent hc (by rw [nf_ind ic]; simp)).2.2
  have og : ∀ c ∈ Z₀, Ind c → ∀ i, h₀ c < φ (g i) := fun c hc ic i => by
    have := e.mono _ (Emb.bk_mem (io c hc ic)).1 _ (hg.mem i) (gp c hc ic i)
    rwa [(Emb.bk_mem (io c hc ic)).2] at this
  have χI : ∀ c ∈ Z₀ ∪ Z₁, Ind c → χ c ∈ φ '' K.E := fun c hc ic => by
    rcases cs c hc ic with h | ⟨i, rfl⟩
    · rw [χo c h]; exact io c h ic
    · rw [χz]; exact ig i
  have good : Good₁ {c | c ∈ Z₀ ∪ Z₁ ∧ Ind c} χ := by
    refine ⟨fun c hc => ⟨hc.2, e.Ii _ (χI c hc.1 hc.2)⟩, fun c hc c' hc' l => ?_⟩
    rcases cs c hc.1 hc.2 with h | ⟨i, rfl⟩ <;> rcases cs c' hc'.1 hc'.2 with h' | ⟨j, rfl⟩
    · rw [χo c h, χo c' h']; exact d.cov.mono _ hc.1 _ hc'.1 l
    · rw [χo c h, χz]; exact og c h hc.2 j
    · exact absurd l (d.lt c' h' _ (zz_mem i).1).not_gt
    · rw [χz, χz]; exact e.mono _ (hg.mem i) _ (hg.mem j) (hg.mono (zz_mono.lt_iff_lt.1 l))
  have k := lift_acov (S := S) d.cl good
  have mD : ∀ x ∈ Z₀ ∪ Z₁, ∀ c ∈ nf x, c ∈ {c | c ∈ Z₀ ∪ Z₁ ∧ Ind c} := fun x hx c hc => ⟨(d.ent hx hc).1, (d.ent hx hc).2.1⟩
  have k0 : ∀ x ∈ Z₀, lift χ x = h₀ x := fun x hx => by
    rw [acov_lift d.cl d.cov x (Finset.mem_union_left _ hx)]
    exact lift_congr fun c hc => χo c (d.ent_old hx hc)
  have kz : ∀ i, lift χ (zz Z₁ i) = φ (g i) := fun i => by rw [lift_ind (zz_mem i).2, χz]
  have kI : ∀ x ∈ Z₁, lift χ x ∈ Im K φ := fun x hx c hc => by
    have hx := Finset.mem_union_right Z₀ hx
    rw [nf_lift good (mD x hx)] at hc
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hc
    exact χI u (mD x hx u hu).1 (mD x hx u hu).2
  have bi : ∀ x ∈ Z₀ ∪ Z₁, Ind (h₀ x) → Ind x := fun x hx i => by
    by_contra no
    have h0 : x ≠ 0 := fun h => i.1 (by subst h; exact d.cov.zero hx)
    obtain ⟨p, hp, q, hq, l1, l2, r⟩ := d.cl _ hx (split h0 no)
    exact Ind.not_split i (d.cov.mono _ hp _ hx l1) (d.cov.mono _ hq _ hx l2) (d.cov.add _ hp _ hq _ hx r)
  refine ⟨lift χ, k, k0, kz, kI, ?_, fun y hy gy oy z hz => ?_, fun δ hδ hl z hz => ?_⟩
  · intro u hu v hv k' k1 k2 t ex
    have s := d.row u hu v hv k' k1 k2 t ex
    rcases lt_trichotomy u v with l | rfl | l
    swap
    · exact RnHardWall.rows_refl_of_allowed hS k1 k2 _
    swap
    · exact absurd (presented_row_le hS k2 s) (d.cov.mono v hv u hu l).not_ge
    have l' := d.cov.mono u hu v hv l
    have iu : Ind u := bi u hu (principal_of_row hS (by norm_num) (presented_row_down hS (by norm_num) k2 k1 s) l')
    have iv : k' = 2 → Ind v := by
      rintro rfl; exact bi v hv ⟨(zero_le.trans_lt l').ne', target_principal hS (by norm_num) le_rfl k2 s l'⟩
    rcases Finset.mem_union.1 hv with hv' | hv'
    · have hu' : u ∈ Z₀ := (Finset.mem_union.1 hu).resolve_right fun h => (d.lt v hv' u h).not_gt l
      rw [k0 u hu', k0 v hv']; exact s
    rcases Finset.mem_union.1 hu with hu' | hu'
    · obtain rfl : k' = 2 := by
        by_contra h; exact ex ⟨by omega, hu', hv'⟩
      obtain ⟨j, rfl⟩ := zz_surj hv' (iv rfl)
      have q := hg.rx _ _ (mem_Px.2 ⟨u, hu', iu, t, rfl⟩)
      have b := Emb.bk_mem (io u hu' iu)
      rw [k0 u hu', kz, ← b.2]
      exact (e.r2 _ b.1 _ (hg.mem j) (gp u hu' iu j)).1 q
    · obtain ⟨i, rfl⟩ := zz_surj hu' iu
      rcases (show k' = 1 ∨ k' = 2 by omega) with rfl | rfl
      · have q : K.R1 (g i) (((nf v).map (code K φ Z₁ h₀)).map (ev (n := (Z₁.filter Ind).card) id g)) := hg.r1 _ _ (mem_P1.2 ⟨v, hv', t, l, rfl⟩)
        have p := e.laws.s1 q
        have := (e.r1 _ p.1 _ p.2.1 p.2.2).1 q
        rw [kz]
        convert this using 1
        unfold lift; rw [List.map_map, List.map_map]
        refine congrArg _ (List.map_congr_left fun c hc => ?_)
        simp only [Function.comp_apply]
        rcases (d.ent hv hc).2.2 with h | ⟨j, rfl⟩
        · rw [d.code_o h, χo c h]; exact (Emb.bk_mem (io c h (d.ent hv hc).2.1)).2.symm
        · rw [code_z, χz]; rfl
      · obtain ⟨j, rfl⟩ := zz_surj hv' (iv rfl)
        have ij := zz_mono.lt_iff_lt.1 l
        rw [kz, kz]
        exact (e.r2 _ (hg.mem i) _ (hg.mem j) (hg.mono ij)).1 (hg.r2 _ _ (mem_P2.2 ⟨t, ij⟩))
  · have hz := Finset.mem_union_right Z₀ hz
    refine sum_lt_ind (e.ind y hy) _ fun c hc => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hc
    rcases (d.ent hz hu).2.2 with h | ⟨j, rfl⟩
    · rw [χo u h]; exact oy u h
    · rw [χz]; exact e.mono _ (hg.mem j) _ hy (gy j)
  · obtain ⟨c, hc, hc'⟩ := d.new z hz
    obtain ⟨j, rfl⟩ := zz_surj hc' ((nf_pt z).1 c hc)
    refine lt_of_lt_of_le ?_ (le_sum _ (List.mem_map.2 ⟨_, hc, χz j⟩))
    rw [← nf_sum δ]
    refine sum_lt_ind (e.ind _ (hg.mem j)) _ fun u hu => ?_
    have b := Emb.bk_mem (hδ u hu)
    rw [← b.2]; exact e.mono _ b.1 _ (hg.mem j) (hl u hu j)

end Dat

/-! ### Reflection in the image -/

namespace Emb

variable (e : Emb S K φ)

include e

/-- Clause 1. -/
theorem rl (hS : presents (· ≤ 2) true S) {x : B} (hx : x ∈ K.E) (hb : b ∈ Im K φ) (ab : φ x < b)
    (q : ∀ P : Tm B, (∀ y, P.Par y → y < x) → ∀ g, Rea K P id g → (∀ i, x ≤ g i ∧ [g i] < lst K φ b) →
      (∀ i t, (i, t) ∈ P.P1 → t.map (ev id g) < lst K φ b) → ∀ F, Bel K x F → ∃ g', Cop K P x F g' ∧ ∀ i, m → S 1 (φ (g i)) b → S 1 (φ (g' i)) (φ x)) :
    Rl m S (Im K φ) (φ x) b := by
  intro X Y hX hY hc
  have ix := e.ind x hx
  have xI : φ x ∈ Im K φ := (e.mem_im ix).2 ⟨x, hx, rfl⟩
  have d : Dat S K φ X Y S id := by
    refine ⟨hc, fun x hx y hy => (hX x hx).2.trans_le (hY y hy).2.1, fun z hz => ?_, acov_zero (cov_id _), fun x hx => ?_, fun _ _ _ _ _ _ _ s _ => s⟩
    · by_contra no
      push Not at no
      have := sum_lt_ind ix (nf z) fun c hc' => (hX c ((Finset.mem_union.1 (Finset.mem_coe.1
        (nf_mem hc (Finset.mem_coe.2 (Finset.mem_union_right _ hz)) c hc'))).resolve_right (no c hc'))).2
      rw [nf_sum] at this; exact this.not_ge (hY z hz).2.1
    · exact (Finset.mem_union.1 hx).elim (fun h => (hX x h).1) fun h => (hY x h).1
  obtain ⟨r1, r2⟩ := d.rea e (h := id) d.cov d.mem (fun _ _ => rfl) d.row
  have zI : ∀ i, zz Y i ∈ φ '' K.E := fun i => (e.mem_im (zz_mem i).2).1 (hY _ (zz_mem i).1).1
  have oI : ∀ c ∈ X, Ind c → c ∈ φ '' K.E := fun c hc ic => (e.mem_im ic).1 (hX c hc).1
  have par : ∀ c ∈ X, Ind c → bk K φ c ∈ K.E ∧ bk K φ c < x := fun c hc ic => by
    have b := bk_mem (oI c hc ic)
    refine ⟨b.1, ?_⟩
    rw [← e.lt_iff b.1 hx, b.2]; exact (hX c hc).2
  obtain ⟨g', ⟨h1, h2⟩, h3⟩ := q _ (fun y hy => by obtain ⟨c, hc, ic, rfl⟩ := d.par hy; exact (par c hc ic).2) _ r1 (fun i => by
      have hz := hY _ (zz_mem (Z₁ := Y) i).1
      have b' := bk_mem (zI i)
      constructor
      · refine not_lt.1 fun h => ?_
        have := (e.lt_iff b'.1 hx).2 h
        rw [b'.2] at this; exact this.not_ge hz.2.1
      · have := (e.lst_lt hz.1 hb).2 hz.2.2
        unfold lst at this ⊢; rwa [nf_ind (zz_mem i).2] at this) (fun i t ht => by
      obtain ⟨w, hw, -, -, rfl⟩ := mem_P1.1 ht
      have := (e.lst_lt (hY w hw).1 hb).2 (hY w hw).2.2
      have q := r2 w hw
      simp only [id] at q
      rw [← q] at this; exact this) ((X.filter Ind).image (bk K φ)) (fun y hy => by
      obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hy
      exact par c (Finset.mem_filter.1 hc).1 (Finset.mem_filter.1 hc).2)
  have gp : ∀ c ∈ X, Ind c → ∀ i, bk K φ c < g' i := fun c hc ic i => (h2 i).2 _ (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hc, ic⟩))
  obtain ⟨h, c, o, z, mI, row, up, lo⟩ := d.back hS e h1 gp
  have lt : ∀ y ∈ Y, h y < φ x := up x hx (fun i => (h2 i).1) fun c hc => (hX c hc).2
  have gt : ∀ u ∈ X, ∀ y ∈ Y, u < h y := fun u hu y hy => lo u (hX u hu).1 (fun c hc i =>
    gp c (d.ent_old hu hc) ((nf_pt u).1 c hc) i) y hy
  refine ⟨h, ⟨c.mono, c.zero, c.add, c.ind, fun u hu v hv k k1 k2 s => ?_⟩, o, fun y hy => ⟨mI y hy, fun u hu => gt u hu y hy, lt y hy, fun hm s => ?_⟩⟩
  · by_cases ex : k = 1 ∧ u ∈ X ∧ v ∈ Y
    · obtain ⟨rfl, hu', hv'⟩ := ex
      rw [o u hu']
      have h5 := rowOne_between hS (by norm_num) (hX u hu').2.le (hY v hv').2.1 s
      exact rowOne_between hS (by norm_num) (gt u hu' v hv').le (lt v hv').le h5
    · exact row u hu v hv k k1 k2 s ex
  · have hy' := hY y hy
    have iy : Ind y := principal_of_row hS (by norm_num) s hy'.2.2
    obtain ⟨i, rfl⟩ := zz_surj hy iy
    rw [z i]
    refine h3 i hm ?_
    simp only [id, (bk_mem (zI i)).2]; exact s

/-- Clause 2. -/
theorem ul (hS : presents (· ≤ 2) true S) {x y : B} (hx : x ∈ K.E) (hy : y ∈ K.E) (xy : x < y) (q : RoadFree.Up K x y) : Ul S (Im K φ) (φ x) (φ y) := by
  intro Z₀ Z₁ T f hc hT hf low
  have ix := e.ind x hx
  have x0 : 0 < φ x := pos_iff_ne_zero.2 ix.1
  -- one copy above the parameters
  have mxZ : ∃ δ ∈ Im K φ, δ < φ x ∧ ∀ z ∈ Z₀, f z ≤ δ := by
    rcases Z₀.eq_empty_or_nonempty with rfl | ne
    · exact ⟨0, e.cl.zero, x0, by simp⟩
    · obtain ⟨u, hu, mx⟩ := Finset.exists_max_image Z₀ f ne
      exact ⟨f u, (hf u hu).1, (hf u hu).2, mx⟩
  obtain ⟨δ, hδ, δx, δZ⟩ := mxZ
  obtain ⟨h₀, ⟨c0, r0⟩, o0, n0⟩ := low δ hδ δx
  have Zlt : ∀ u ∈ Z₀, ∀ v ∈ Z₁, u < v := fun u hu v hv => by
    by_contra no
    have l : h₀ u < h₀ v := by rw [o0 u hu]; exact (δZ u hu).trans_lt (n0 v hv).2.1
    rcases (not_lt.1 no).eq_or_lt with h | h
    · rw [h] at l; exact l.false
    · exact l.not_gt (c0.mono _ (Finset.mem_union_right _ hv) _ (Finset.mem_union_left _ hu) h)
  have memo : ∀ {h : O → O}, (∀ z ∈ Z₀, h z = f z) → (∀ z ∈ Z₁, h z ∈ Im K φ) → ∀ z ∈ Z₀ ∪ Z₁, h z ∈ Im K φ := fun {h} h1 h2 z hz => by
    rcases Finset.mem_union.1 hz with q | q
    · rw [h1 z q]; exact (hf z q).1
    · exact h2 z q
  have d : Dat S K φ Z₀ Z₁ T h₀ := by
    refine ⟨hc, Zlt, fun z hz => ?_, c0, memo o0 fun z hz => (n0 z hz).1, fun u hu v hv k k1 k2 t _ => r0 u hu v hv k k1 k2 t⟩
    by_contra no
    push Not at no
    have hz' := Finset.mem_union_right Z₀ hz
    obtain ⟨h, ⟨c1, -⟩, o1, n1⟩ := low (h₀ z) (n0 z hz).1 (n0 z hz).2.2
    have : h z = h₀ z := by
      rw [acov_lift hc c1 z hz', acov_lift hc c0 z hz']
      refine lift_congr fun c hc' => ?_
      have := (Finset.mem_union.1 (Finset.mem_coe.1 (nf_mem hc (Finset.mem_coe.2 hz') c hc'))).resolve_right (no c hc')
      rw [o0 c this, o1 c this]
    exact (n1 z hz).2.1.ne' this
  have oI : ∀ c ∈ Z₀, Ind c → h₀ c ∈ φ '' K.E := fun c hc ic =>
    (e.mem_im (c0.ind _ (Finset.mem_union_left _ hc) ic)).1 (d.mem _ (Finset.mem_union_left _ hc))
  have par : ∀ c ∈ Z₀, Ind c → bk K φ (h₀ c) ∈ K.E ∧ bk K φ (h₀ c) < x := fun c hc ic => by
    have b := bk_mem (oI c hc ic)
    refine ⟨b.1, ?_⟩
    rw [← e.lt_iff b.1 hx, b.2, o0 c hc]; exact (hf c hc).2
  have co : Cof K (tpl K φ Z₀ Z₁ T h₀) x := by
    intro G hG
    obtain ⟨η, hη, ηx, ηG⟩ : ∃ η ∈ Im K φ, η < φ x ∧ ∀ u ∈ G, φ u ≤ η := by
      rcases G.eq_empty_or_nonempty with rfl | ne
      · exact ⟨0, e.cl.zero, x0, by simp⟩
      · obtain ⟨u, hu, mx⟩ := Finset.exists_max_image G φ ne
        exact ⟨φ u, (e.mem_im (e.ind u (hG u hu).1)).2 ⟨u, (hG u hu).1, rfl⟩, e.mono _ (hG u hu).1 _ hx (hG u hu).2, mx⟩
    obtain ⟨h, ⟨c1, r1⟩, o1, n1⟩ := low η hη ηx
    have := d.rea e c1 (memo o1 fun z hz => (n1 z hz).1) (fun z hz => by rw [o1 z hz, o0 z hz]) fun u hu v hv k k1 k2 t _ => r1 u hu v hv k k1 k2 t
    refine ⟨_, this.1, fun i => ?_⟩
    have mz := (zz_mem (Z₁ := Z₁) i)
    have b := bk_mem ((e.mem_im (c1.ind _ (Finset.mem_union_right _ mz.1) mz.2)).1 (n1 _ mz.1).1)
    refine ⟨?_, fun u hu => ?_⟩
    · rw [← e.lt_iff b.1 hx, b.2]; exact (n1 _ mz.1).2.2
    · rw [← e.lt_iff (hG u hu).1 b.1, b.2]; exact (ηG u hu).trans_lt (n1 _ mz.1).2.1
  have co' := q _ (fun y hy => by obtain ⟨c, hc, ic, rfl⟩ := d.par hy; exact (par c hc ic).2) co
  intro η hη ηy
  obtain ⟨g, hg, hl⟩ := co' (((Z₀.filter Ind).image fun c => bk K φ (h₀ c)) ∪ (nf η).toFinset.image (bk K φ)) (fun u hu => by
    rcases Finset.mem_union.1 hu with hu | hu
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
      have := par c (Finset.mem_filter.1 hc).1 (Finset.mem_filter.1 hc).2
      exact ⟨this.1, this.2.trans xy⟩
    · obtain ⟨c, hc, rfl⟩ := Finset.mem_image.1 hu
      have hc := List.mem_toFinset.1 hc
      have b := bk_mem (hη c hc)
      refine ⟨b.1, ?_⟩
      rw [← e.lt_iff b.1 hy, b.2]; exact (nf_le hc).trans_lt ηy)
  have gp : ∀ c ∈ Z₀, Ind c → ∀ i, bk K φ (h₀ c) < g i := fun c hc ic i =>
    (hl i).2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem (fun c => bk K φ (h₀ c)) (Finset.mem_filter.2 ⟨hc, ic⟩)))
  obtain ⟨h, c, o, z, mI, row, up, lo⟩ := d.back hS e hg gp
  refine ⟨h, ⟨c, fun u hu v hv k k1 k2 t => row u hu v hv k k1 k2 t ?_⟩, fun z hz => (o z hz).trans (o0 z hz), fun z hz => ⟨mI z hz, ?_, ?_⟩⟩
  · rintro ⟨rfl, hu', hv'⟩; exact hT u hu' v hv' t
  · exact lo η hη (fun c hc i => (hl i).2 _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (List.mem_toFinset.2 hc)))) z hz
  · exact up y hy (fun i => (hl i).1) (fun c hc => by rw [o0 c hc]; exact (hf c hc).2.trans (e.mono _ hx _ hy xy)) z hz

/-- **The relations reflect in the image.** -/
theorem refl (hS : presents (· ≤ 2) true S) (f1 : ∀ x l, K.R1 x l → Ref1 K x l) (f2 : ∀ x y, K.R2 x y → Refl2 K x y) :
    (∀ a ∈ Im K φ, ∀ b ∈ Im K φ, a < b → S 1 a b → Rl False S (Im K φ) a b) ∧
      ∀ a ∈ Im K φ, ∀ b ∈ Im K φ, a < b → S 2 a b → Rl True S (Im K φ) a b ∧ Ul S (Im K φ) a b := by
  constructor
  · intro a ha b hb ab s
    have ia := principal_of_row hS (by norm_num) s ab
    obtain ⟨x, hx, rfl⟩ := (e.mem_im ia).1 ha
    have r := (e.one_iff ⟨x, hx, rfl⟩ hb ab).2 s
    rw [e.bk_eq hx] at r
    refine e.rl hS hx hb ab fun P h1 g h2 h3 h4 F hF => ?_
    obtain ⟨g', h⟩ := f1 _ _ r P h1 g h2 h3 h4 F hF
    exact ⟨g', h, fun _ => False.elim⟩
  · intro a ha b hb ab s
    have s1 := presented_row_down hS (by norm_num) (by norm_num) one_le_two s
    have ia := principal_of_row hS (by norm_num) s1 ab
    have ib : Ind b := ⟨(zero_le.trans_lt ab).ne', target_principal hS (by norm_num) le_rfl le_rfl s ab⟩
    obtain ⟨x, hx, rfl⟩ := (e.mem_im ia).1 ha
    obtain ⟨y, hy, rfl⟩ := (e.mem_im ib).1 hb
    have xy := (e.lt_iff hx hy).1 ab
    have r := f2 _ _ ((e.r2 x hx y hy xy).2 s)
    have ly : lst K φ (φ y) = [y] := by unfold lst; rw [nf_ind ib]; simp [e.bk_eq hy]
    refine ⟨e.rl hS hx hb ab fun P h1 g h2 h3 h4 F hF => ?_, e.ul hS hx hy xy r.2⟩
    rw [ly] at h3
    have h3' : ∀ i, x ≤ g i ∧ g i < y := fun i => ⟨(h3 i).1, single_lt_single.1 (h3 i).2⟩
    obtain ⟨g', h, mk⟩ := r.1 P h1 g h2 h3' F hF
    refine ⟨g', h, fun i _ t => ?_⟩
    have p : Pt K.E [y] := pt_single.2 hy
    have := mk i ((e.r1 _ (h2.mem i) [y] p (h3 i).2).2 (by simpa using t))
    simpa using (e.r1 _ (h.1.mem i) [x] (pt_single.2 hx) (single_lt_single.2 (h.2 i).1)).1 this

end Emb

end LogicUnity.CrossRepo.RoadCoreGen
