import LogicUnity.CrossRepo.WideEarlyResidual
import LogicUnity.CrossRepo.RawExactRoute
import LogicUnity.CrossRepo.WideHeaderRawPrimitive

/-! The two-row residue before the first early ribbon is
a lone atom with its first-row caller. Its exact rank is
that of the strict older prefix, even after an arbitrary
affine relocation of the atom and its own caller. -/
namespace LogicUnity.CrossRepo.WideEarlyAtomResidual

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6
open LogicUnity.CrossRepo.WideBareWarmTile WideBareWarmAtom WideBareWarmSource WideBareWarmFan
open LogicUnity.CrossRepo.WideFirstHistory
open LogicUnity.CrossRepo.WideHeaderTicket (first_trim)
open LogicUnity.CrossRepo.WideHeaderRawPrimitive (lone_atom_reaches)
open LogicUnity.CrossRepo.WideWarmExit WideWarmRibbon WideNormalizationTrace
open LogicUnity.CrossRepo.WideCompletionWord (stable_even_suffix)
open LogicUnity.CrossRepo.RawExactRoute

def residue {k : ℕ} (T : Tile k) (P : Pat) (p : ℕ) : Pat :=
  (P++[atomAt T.stamp.s T.stamp.t T.stamp.p T.stamp.h T.chart.u T.chart.v p])++
  [firstRow T.chart.u T.chart.v p (p+1)]

theorem residue_exact {k : ℕ} (T : Tile k) (P : Pat) (p : ℕ)
    (retained : T.stamp.atomPrefix<+:P) (st : Stable P) (addr : P.length+1=p) :
    Exact (residue T P p) P := by
  let A := atomAt T.stamp.s T.stamp.t T.stamp.p T.stamp.h T.chart.u T.chart.v p
  let Q := P++[A]
  have va := T.chart.parent_gap
  have old := T.stamp.addr
  have vp : T.chart.v+1<p := by have := retained.length_le; omega
  have atOld : T.chart.v≤T.stamp.atomPrefix.length := by omega
  have pre : T.stamp.atomPrefix<+:T.chart.older := by rw [T.stamp.shape]; exact List.prefix_append ..
  have ancestry := (first_trim T.stamp.firstHistory pre atOld).extend
    (retained.trans (List.prefix_append P [A]))
  have qStable : Stable Q := stable_even_suffix st (by simp [A,atomAt,suitable])
  have base := T.baseBefore.trans retained
  have big : Q.length≠1 := by have a := base.length_le; change 2≤P.length at a; simp only [Q,List.length_append,List.length_singleton]; omega
  have step := ancestry.first_return p (p+1) (by omega) big qStable
  have fault := T.fault.extend retained
  have ph := T.stamp.anchors
  exact (of_replay step).trans
    ⟨lone_atom_reaches fault ph.1.le ph.2 T.chart.head_order vp addr base,
      lone_atom_rank fault ph.1.le ph.2 T.chart.head_order vp addr base⟩

theorem original_early_prelude {T : Tile 0} :
    Exact T.chart.site.preRows T.stamp.atomPrefix := by
  have e : T.chart.site.preRows=residue T T.stamp.atomPrefix T.chart.parent := by
    simp only [Chart.site,residue,T.stamp.shape,firstRow,T.stamp.base_owner]
  rw [e]
  exact residue_exact T _ _ List.prefix_rfl T.stableBefore T.stamp.addr

end LogicUnity.CrossRepo.WideEarlyAtomResidual

#print axioms LogicUnity.CrossRepo.WideEarlyAtomResidual.residue_exact
