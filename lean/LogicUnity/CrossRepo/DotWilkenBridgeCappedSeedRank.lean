import LogicUnity.CrossRepo.DotWilkenBridgeGenericSeededRank

namespace LogicUnity.CrossRepo.DotWilkenBridgeCappedSeedRank
open DotWilkenBridgeGenericSeededRank
open RnSerialCalibration (rows_le)
open RnTernaryVeblen (tveb)
open DotWilkenBridgeDisjointRankReflection (Q Q_alt_reflect Q_below_of_rowOne)
open Classical OriginalProblems.Patterns Ordinal Proofs.N61
open Order (IsNormal IsSuccLimit isNormal_iff)
open Alexander313.Carlson (coreBound)
open LogicUnity.TrackA
open LogicUnity.Lanes.AstraA (diagonal)
open LogicUnity.Lanes.AstraA6 (rangeHierarchy rangeHierarchy_zero rangeHierarchy_succ
  higherDerivative higherDerivative_step finiteVeblen_eq_rangeHierarchy
  mem_range_finiteVeblen_leading leadingCoordinates)
open LogicUnity.CrossRepo.FiniteArityVeblen (Sec V sec_props sec_zero base_fixes)
open LogicUnity.CrossRepo.RnDepthTwo (Ex Ex.lt Ex.le Ex.comp Ex.guard Ex.reflect Ex.lift
  rowOne_of_rowTwo opow_succ_dvd_of_cofinal opow_dvd_of_forall_lt lt_add_cases)
open LogicUnity.CrossRepo.RnKappaIndex
open LogicUnity.CrossRepo.RnCanonicalValueLimit
open LogicUnity.CrossRepo.RnCodedMinima (codeValue_eq_canonical codeValue_valueIs)
open LogicUnity.CrossRepo.RnEncoderCore
open LogicUnity.CrossRepo.RnIndexOmegaOmega (idxBelow exists_lt_of_lt_idxBelow
  succ_valueIndex_le_idxBelow idxBelow_mono idxBelow_eq_valueIndex lt_root_of_canonical_lt
  idxBelow_lt_of_lt_root idxBelow_pos_of_pos)
open LogicUnity.CrossRepo.RnUnmarkedCore313 (unmarkedOrderType)
open scoped Ordinal

variable {rows : Rows}

set_option maxHeartbeats 3500000
set_option maxRecDepth 4000


noncomputable section
variable [L : LeafSystem]

def LeafDomBelow (cap : Ord) (R : Rows) : Prop :=
  ∀ i u e, e<cap → L.head R i u e → ∀ β < L.level i,
    ∃ s : Term L.Key, ∃ d, β≤val s ∧ val s<L.level i ∧ d<e ∧ Cov R s u d

/-- **Unified Domination Theorem (`dom`) by plain structural induction on `TTm`.** -/
theorem dom_below {cap : Ord} (hR : presents (· ≤ 2) false rows) (LD : LeafDomBelow cap rows) :
    ∀ (t : Term L.Key) (u y : Ord), y<cap → Cov rows t u y →
      ∀ β < val t, ∃ s z, β ≤ val s ∧ val s < val t ∧ z < y ∧ Cov rows s u z := by
  intro t
  induction t with
  | nil =>
    intro u y _ _ β hβ
    exact absurd hβ (not_lt.2 zero_le)
  | atom i r IH =>
    rintro u y Bound ⟨e,T,C⟩ β B
    rcases lt_add_cases B with G|⟨γ,G,rfl⟩
    · obtain ⟨s,d,H,S,D,F⟩ := LD i u e (C.le.trans_lt Bound) T β G
      exact ⟨s,d,H,S.trans_le le_self_add,D.trans_le C.le,F⟩
    · obtain ⟨s,d,H,S,D,C'⟩ := IH e y Bound C γ G
      exact ⟨.atom i s,d,(add_le_add_iff_left _).2 H,
        (add_lt_add_iff_left _).2 S,D,⟨e,T,C'⟩⟩
  | zeroNode b r ihb ihr =>
    rintro u y Bound ⟨z₁, ⟨x, hux, hCb, h1xz₁⟩, hCr⟩ β hβ
    rcases lt_add_cases hβ with hβ1 | ⟨δ, hδ, rfl⟩
    · obtain ⟨s, z, hβs, hsv, hzy, hCs⟩ :=
        dom_zeroNode hR hux hCb h1xz₁ hCr (fun α hα => ihb x z₁ (hCr.le.trans_lt Bound) hCb α hα) hβ1
      exact ⟨s, z, hβs, hsv.trans_le le_self_add, hzy, hCs⟩
    · obtain ⟨s, z, hδs, hsv, hzy, hCs⟩ := ihr z₁ y Bound hCr δ hδ
      exact ⟨.zeroNode b s, z,
        by rw [val]; exact add_le_add_right hδs _,
        by rw [val]; exact (add_lt_add_iff_left _).2 hsv,
        hzy, ⟨z₁, ⟨x, hux, hCb, h1xz₁⟩, hCs⟩⟩
  | baseNode j t k b r iht ihb ihr =>
    rintro u y Bound ⟨e, ⟨c, huc, ⟨d, hPB, hCb⟩, h1ce⟩, hCr⟩ β hβ
    rw [val_baseNode] at hβ
    rcases lt_add_cases hβ with hβ1 | ⟨δ, hδ, rfl⟩
    · have hmain : ∃ s z, β ≤ val s ∧ val s < tveb j (lvlOrd j t k) (val b) ∧
          z < y ∧ Cov rows s u z := by
        cases k with
        | succ k' =>
          obtain ⟨⟨b₀, hb₀, hb₀d⟩, h2cd⟩ := hPB
          exact dom_base_succ hR huc hb₀ hb₀d h2cd hCb h1ce hCr
            (fun α hα => ihb d e (hCr.le.trans_lt Bound) hCb α hα) hβ1
        | zero =>
          cases t with
          | nil =>
            cases j with
            | zero =>
              exact dom_base_zero_one hR huc hPB.1 hPB.2 hCb h1ce hCr
                (fun α hα => ihb d e (hCr.le.trans_lt Bound) hCb α hα) hβ1
            | succ j' =>
              exact dom_base_diag hR huc hPB hCb h1ce hCr
                (fun α hα => ihb d e (hCr.le.trans_lt Bound) hCb α hα) hβ1
          | atom i r₁ =>
            obtain ⟨γ, hPγ, hCt, h1γd⟩ := hPB
            exact dom_base_lim hR (by simp) huc hPγ hCt h1γd hCb h1ce hCr
              (fun α hα => iht γ d (hCb.le.trans_lt (hCr.le.trans_lt Bound)) hCt α hα) (fun α hα => ihb d e (hCr.le.trans_lt Bound) hCb α hα) hβ1
          | zeroNode b₁ r₁ =>
            obtain ⟨γ, hPγ, hCt, h1γd⟩ := hPB
            exact dom_base_lim hR (by simp) huc hPγ hCt h1γd hCb h1ce hCr
              (fun α hα => iht γ d (hCb.le.trans_lt (hCr.le.trans_lt Bound)) hCt α hα) (fun α hα => ihb d e (hCr.le.trans_lt Bound) hCb α hα) hβ1
          | baseNode j₁ t₁ k₁ b₁ r₁ =>
            obtain ⟨γ, hPγ, hCt, h1γd⟩ := hPB
            exact dom_base_lim hR (by simp) huc hPγ hCt h1γd hCb h1ce hCr
              (fun α hα => iht γ d (hCb.le.trans_lt (hCr.le.trans_lt Bound)) hCt α hα) (fun α hα => ihb d e (hCr.le.trans_lt Bound) hCb α hα) hβ1
      obtain ⟨s, z, hβs, hsv, hzy, hCs⟩ := hmain
      exact ⟨s, z, hβs, by rw [val_baseNode]; exact hsv.trans_le le_self_add, hzy, hCs⟩
    · obtain ⟨s, z, hδs, hsv, hzy, hCs⟩ := ihr e y Bound hCr δ hδ
      exact ⟨.baseNode j t k b s, z,
        by rw [val_baseNode]; exact add_le_add_right hδs _,
        by rw [val_baseNode]; exact (add_lt_add_iff_left _).2 hsv,
        hzy, ⟨e, ⟨c, huc, ⟨d, hPB, hCb⟩, h1ce⟩, hCs⟩⟩

theorem rank_idx_below {cap : Ord} (hR : presents (· ≤ 2) false rows) (LD : LeafDomBelow cap rows) :
    ∀ β : Ord, ∀ t : Term L.Key, val t = β → ∀ x y : Ord, x < coreBound →
      y<cap → rows 1 x y → Cov rows t x y → (ω : Ord) ^ β ∣ idxBelow x := by
  intro β
  induction β using WellFoundedLT.induction with
  | ind β ih =>
    intro t ht x y hxcb Y h1xy hCt
    subst ht
    refine opow_dvd_of_forall_lt fun γ hγ => opow_succ_dvd_of_cofinal fun α hα => ?_
    obtain ⟨w, hwx, hαw⟩ := exists_lt_of_lt_idxBelow hα
    have hw_lt_rx : w.1 < root (rows 1) x := lt_root_of_canonical_lt hR hwx
    obtain ⟨s, z, hγs, hsv, hzy, hCs⟩ := dom_below hR LD t x y Y hCt γ hγ
    have h1xz : rows 1 x z := rowOne_between hR (by decide) hCs.le hzy.le h1xy
    have h1ry : rows 1 (root (rows 1) x) y := (laws hR).trans (root_mem (laws hR) x) h1xy
    obtain ⟨z', hz'r, x', hwx', hCx', hx'1⟩ :=
      wrap_reflect_at hR h1ry (root_le (laws hR) x) hzy hCs h1xz w.1 hw_lt_rx
    have hx'_lt_rx : x' < root (rows 1) x := hCx'.le.trans_lt hz'r
    have hx'_cb : x' < coreBound := (hx'_lt_rx.trans_le (root_le (laws hR) x)).trans hxcb
    refine ⟨idxBelow x', hαw.trans_le (succ_valueIndex_le_idxBelow hwx'),
      idxBelow_lt_of_lt_root hR hxcb hx'_lt_rx, ?_⟩
    exact (opow_dvd_opow ω hγs).trans (ih (val s) hsv s rfl x' z' hx'_cb (hz'r.trans_le ((root_le (laws hR) x).trans (rows_le hR (by decide) h1xy)) |>.trans Y) hx'1 hCx')


#print axioms dom_below
#print axioms rank_idx_below
end
end LogicUnity.CrossRepo.DotWilkenBridgeCappedSeedRank
