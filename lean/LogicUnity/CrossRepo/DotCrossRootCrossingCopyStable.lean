import LogicUnity.CrossRepo.DotCrossRootCrossingCopySplice
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootCrossingCopy
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawCompletionLocality RawCompletionTransport RawAncestrySignatures RawCompletionNormal
open DotCrossRootLowCut DotCrossRootWideSeam DotCrossRootWideSum DotCrossRootJunkWord
open scoped Ordinal

theorem span_len_snoc {Z : Pat} {r : Row×ℕ} (v : Valid (Z++[r])) (pos : 0 < cutLo r) :
    (spanRows Z r).length=cutHi r-cutLo r := by
  have c := cuts (rowAt_last v)
  simp only [spanRows,List.length_take,List.length_drop]
  omega

theorem copy_source_at {Z C : Pat} {r : Row×ℕ} (v : Valid (Z++[r])) (pos : 0 < cutLo r)
    (run : optMap (remap r) (spanRows Z r)=some C)
    {x : ℕ} (lo : cutLo r ≤ x) (hi : x < cutHi r) :
    ∃ (j : x-1 < Z.length) (k : x-cutLo r < C.length),
      remap r Z[x-1]=some C[x-cutLo r] := by
  have rel := optMap_rel _ run
  have len := span_len_snoc v pos
  let n := x-cutLo r
  have nf : n < (spanRows Z r).length := by rw [len];dsimp [n];omega
  have nc : n < C.length := by rw [←rel.length_eq];exact nf
  obtain ⟨j,e⟩ := span_get n nf
  have h : cutLo r-1+n=x-1 := by dsimp [n];omega
  have j' : x-1 < Z.length := h ▸ j
  have p := rel.get nf nc
  change remap r (spanRows Z r)[n]=some C[n] at p
  rw [e] at p
  exact ⟨j',nc,by simpa only [h,n] using p⟩

/-- Within the copied interval the predecessor of a copied row
is the actual partial image of the old predecessor. No affinity or
stable prefix premise is needed. -/
theorem copied_predecessor {Z C : Pat} {r : Row×ℕ} (v : Valid (Z++[r])) (pos : 0 < cutLo r)
    (run : optMap (remap r) (spanRows Z r)=some C)
    {x : ℕ} (lo : cutLo r ≤ x) (hi : x < cutHi r) :
    apEntry r.1 r.2 (predecessor Z x)=
      some (predecessor (Z++C) (Z.length+1+x-cutLo r)) := by
  obtain ⟨j,k,e⟩ := copy_source_at v pos run lo hi
  have row := v.rows (x-1) (j.trans_le (by simp))
  rw [List.getElem_append_left j] at row
  obtain ⟨Y,hY,eq⟩ := Option.map_eq_some_iff.mp e
  have eqY : C[x-cutLo r].1=Y := congrArg Prod.fst eq.symm
  have mapPred := ap_fromEnd hY (j:=3) (by decide) row.nontrivial
  unfold predecessor
  rw [List.getD_eq_getElem _ _ j]
  have address : Z.length+1+x-cutLo r-1=Z.length+(x-cutLo r) := by omega
  rw [address,List.getD_eq_getElem _ _ (by simp only [List.length_append];omega),
    List.getElem_append_right (Nat.le_add_right ..)]
  simp only [Nat.add_sub_cancel_left,eqY]
  exact mapPred

theorem suitable_gapHi_ge_two {i : ℕ} {r : Row×ℕ} (u : RowAt i r)
    (suit : suitable r.1=true) : 2 ≤ gapHi r := by
  obtain ⟨sz,step⟩ := suitable_size u suit
  have x := List.pairwise_iff_getElem.mp u.increasing 0 1 (by omega) (by omega) (by decide)
  have y := List.pairwise_iff_getElem.mp u.increasing 1 r.2 (by omega) (by omega) (by omega)
  rw [gapHi,List.getD_eq_getElem _ _ (by omega)]
  omega

theorem stable_from_predecessors {P : Pat} (v : Valid P)
    (h : ∀ r∈P,suitable r.1=true  →  predecessor P (gapHi r) ≤ gapLo r) :
    Stable P := by
  apply stable_of_local
  intro r m suit
  obtain ⟨j,jf,e⟩ := List.getElem_of_mem m
  have rr : RowAt (j+1) r := e ▸ v.rows j jf
  have g := gap_bounds rr suit
  refine .inr ⟨?_,h r m suit⟩
  change gapHi r-1 < P.length
  omega

theorem stable_predecessors {P : Pat} (v : Valid P) (s : Stable P)
    {r : Row×ℕ} (m : r∈P) (suit : suitable r.1=true) :
    predecessor P (gapHi r) ≤ gapLo r := by
  obtain ⟨j,jf,e⟩ := List.getElem_of_mem m
  have rr : RowAt (j+1) r := e ▸ v.rows j jf
  have g := gap_bounds rr suit
  exact (triv_iff_predecessor v g.1 (by omega)).mp (by simpa using s [] r m suit)

/-- When all copied suitable rows read their upper gap anchor
inside the donor interval, a stable old prefix produces an entirely
stable copy. In particular this always holds for lower cuts 1,2. -/
theorem stable_copy_internal_upper {Z C : Pat} {r : Row×ℕ}
    (v : Valid (Z++[r])) (vz : Valid Z) (s : Stable Z) (pos : 0 < cutLo r)
    (run : optMap (remap r) (spanRows Z r)=some C)
    (inner : ∀ t∈spanRows Z r,suitable t.1=true  →  cutLo r ≤ gapHi t) :
    Stable (Z++C) := by
  have vc := copied_valid v (by rw [copy_span v pos vz.base_len,run];rfl)
  apply stable_from_predecessors vc
  intro t m suit
  rcases List.mem_append.mp m with old|new
  · have b := stable_predecessors vz s old suit
    obtain ⟨j,jf,e⟩ := List.getElem_of_mem old
    have rr : RowAt (j+1) t := e ▸ vz.rows j jf
    have g := gap_bounds rr suit
    have eq : predecessor (Z++C) (gapHi t)=predecessor Z (gapHi t) := by
      unfold predecessor
      rw [List.getD_eq_getElem _ _ (by simp only [List.length_append];omega),
        List.getD_eq_getElem _ _ (by omega),List.getElem_append_left (by omega)]
    exact eq.symm ▸ b
  · obtain ⟨k,kf,e⟩ := List.getElem_of_mem new
    have rel := optMap_rel _ run
    have ks : k < (spanRows Z r).length := by rw [rel.length_eq];exact kf
    obtain ⟨j,se⟩ := span_get k ks
    let donor := Z[cutLo r-1+k]
    have dmem : donor∈spanRows Z r := by change Z[cutLo r-1+k]∈spanRows Z r;rw [←se];exact List.getElem_mem ks
    have dr : RowAt (cutLo r-1+k+1) donor := vz.rows _ j
    have go : remap r donor=some t := by
      have z := rel.get ks kf
      change remap r (spanRows Z r)[k]=some C[k] at z
      rw [se,e] at z
      exact z
    obtain ⟨Y,p,eq⟩ := Option.map_eq_some_iff.mp go
    have tt : t=(Y,donor.2) := eq.symm
    have eqL := ap_length p
    have ds : suitable donor.1=true := by rw [tt] at suit;simpa [suitable,←eqL] using suit
    have bd := gap_bounds dr ds
    have inside := inner donor dmem ds
    have len := span_len_snoc v pos
    have high : gapHi donor < cutHi r := by omega
    have maps := ap_rel p
    have hi : apEntry r.1 r.2 (gapHi donor)=some (gapHi t) := by
      rw [tt];exact rel_at maps (by have :=dr.step_fits;omega)
    have lo : apEntry r.1 r.2 (gapLo donor)=some (gapLo t) := by
      rw [tt];exact rel_at maps (by have :=dr.step_fits;omega)
    have rr := rowAt_last v
    have hiEq := entry_affine rr.increasing rr.step_fits inside high.le
    rw [rr.own] at hiEq
    have loc : gapHi t=Z.length+1+gapHi donor-cutLo r := Option.some.inj (hi.symm.trans hiEq)
    have pre := copied_predecessor v pos run inside high
    rw [←loc] at pre
    have stop := stable_predecessors vz s (List.getElem_mem j) ds
    rcases stop.eq_or_lt with same|lt
    · rw [same,lo] at pre
      exact (Option.some.inj pre).ge
    · exact (apEntry_strict rr.increasing rr.step_pos rr.step_fits lt pre lo).le

theorem low_copy_stable {Z Q : Pat} {r : Row×ℕ}
    (v : Valid (Z++[r])) (vz : Valid Z) (s : Stable Z) (pos : 0 < cutLo r)
    (low : cutLo r ≤ 2) (run : copied (Z++[r])=some Q) : Stable Q := by
  have e := copy_span v pos vz.base_len
  rw [run] at e
  obtain ⟨C,c,eq⟩ := Option.map_eq_some_iff.mp e.symm
  rw [←eq]
  apply stable_copy_internal_upper v vz s pos c
  intro t m suit
  obtain ⟨k,kf,h⟩ := List.getElem_of_mem m
  obtain ⟨j,e⟩ := span_get k kf
  rw [h] at e
  exact low.trans (suitable_gapHi_ge_two (e ▸ vz.rows _ j) suit)

theorem low_M_is_copy {Z Q : Pat} {r : Row×ℕ} (v : Valid (Z++[r]))
    (vz : Valid Z) (s : Stable Z) (pos : 0 < cutLo r) (low : cutLo r ≤ 2)
    (run : copied (Z++[r])=some Q) : M (Z++[r])=some Q := by
  have h := low_copy_stable v vz s pos low run
  change (copied (Z++[r])).map canonical=some Q
  rw [run,Option.map_some,←stable_fixed h (canonical_path Q)]

#print axioms copied_predecessor
#print axioms stable_copy_internal_upper
#print axioms low_copy_stable
#print axioms low_M_is_copy
end LogicUnity.CrossRepo.DotCrossRootCrossingCopy
