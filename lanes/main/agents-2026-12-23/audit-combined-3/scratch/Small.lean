import LogicUnity.CrossRepo.RoadCrossRootMainCoitSamTwo
import LogicUnity.CrossRepo.RoadCrossRootMainCoitSamUnif

/-! Tests for `SmL`: not empty words. -/
namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal FirstOrder Cardinal
open SubtleOmega (NormalMeasure)
open Rel Str Cert Stg Sam
universe u

/-- `WfAll` speaks about something at every small level: there is an order of type d with a point at ξ, and all its iterates along well-orders are well-founded. -/
theorem wf_real {W : Set ZFSet.{u}} {ξ d : Ordinal.{u}} (h : SmL W ξ d) :
    ∃ (A : Type u) (_ : LinearOrder A) (_ : WellFoundedLT A) (c : A) (hE : Ample (typeLT A)) (H : NormalAt W (place c) (typeLT A)), typeLT A = d ∧ place c = ξ ∧
      ∀ (I : Type u) [LinearOrder I] [WellFoundedLT I], WellFounded (SIter.mem hE H I) := by
  have tA : typeLT d.ToType = d := Ordinal.type_toType _
  obtain ⟨c, hc⟩ := place_onto (A := d.ToType) (o := ξ) (by rw [tA]; exact h.lt)
  have hE : Ample (typeLT d.ToType) := by rw [tA]; exact h.ample
  have H : NormalAt W (place c) (typeLT d.ToType) := by rw [tA, hc]; exact h.normal
  exact ⟨_, _, inferInstance, c, hE, H, tA, hc, fun I _ _ => h.wf _ c hE H tA hc I⟩

/-- d < ξ⁺ in the words of the page. -/
theorem below_plus {W : Set ZFSet.{u}} {ξ d : Ordinal.{u}} (h : SmL W ξ d) : d < (Order.succ ξ.card).ord :=
  Cardinal.lt_ord.mpr (Order.lt_succ_of_le h.card)

/-- No element of W is bounded in ξ: so the measure is not a point. -/
theorem unbounded {W : Set ZFSet.{u}} {ξ d : Ordinal.{u}} (h : SmL W ξ d) {y : ZFSet.{u}} (hy : y ∈ W) (m : y ∈ Lev W d) (a : Ordinal.{u}) (ha : a < ξ) :
    ∃ b < ξ, a < b ∧ b.toZFSet ∈ y := by
  by_contra no
  push Not at no
  let T := ZFSet.sep (fun x => a.toZFSet ∈ x) ξ.toZFSet
  have hT := h.normal.tail a ha
  -- T is in the level: it is ξ minus a+1, both ordinals of the level
  by_cases mT : T ∈ Lev W d
  · have := h.normal.inter y m T mT hy hT
    have e : y ∩ T = ∅ := by
      ext z
      simp only [ZFSet.mem_inter, ZFSet.notMem_empty, iff_false, not_and]
      intro h1 h2
      obtain ⟨h3, h4⟩ := ZFSet.mem_sep.mp h2
      obtain ⟨b, hb, rfl⟩ := Ordinal.mem_toZFSet_iff.mp h3
      exact no b hb (Ordinal.toZFSet_mem_toZFSet_iff.mp h4) h1
    exact h.normal.empty (e ▸ this)
  · exact mT (by
      have L := (h.ample.closed (pos_of_gt h.lt)).limit
      have k : ξ.toZFSet ∈ Lev W d := (ord_mem _ _).mpr h.lt
      obtain ⟨b, hb, mb⟩ : ∃ b < d, ξ.toZFSet ∈ Lev W b := ⟨Order.succ ξ, L.succ_lt h.lt, (ord_mem _ _).mpr (Order.lt_succ _)⟩
      have mb' : a.toZFSet ∈ Lev W b := lev_transitive _ _ mb _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr ha)
      obtain ⟨z, hz, e⟩ := Dl.cut (V := W) (a := b) (Q := fun z => z ∈ ξ.toZFSet ∧ a.toZFSet ∈ z) ((Dl.memc mb 0).and
        ((Dl.mem (Fin.last 1) ((0 : Fin 1).castSucc)).fix (⟨a.toZFSet, mb'⟩ : Lev W b) |>.congr fun v => by simp only [Fin.snoc_last, Fin.snoc_castSucc]))
      have : T = z := by
        ext x; rw [ZFSet.mem_sep, e]
        exact ⟨fun h => ⟨lev_transitive _ _ mb _ h.1, h⟩, fun h => h.2⟩
      rw [this]; exact lev_mono (L.succ_lt hb).le hz)

#print axioms Sam.levels_disagree
#print axioms Sam.not_initial
#print axioms Sam.levels_two
#print axioms Sam.no_unif_level
#print axioms Tru.small_level_exact
#print axioms Tru.no_extension
#print axioms Tru.truth_mem
#print axioms Tru.truth_not
#print axioms Tru.ptw_kap_unique
#print axioms Tru.countable_unique
#print axioms wf_real
#print axioms unbounded
#check @los_all_iff
end LogicUnity.CrossRepo.MainCoitPart
