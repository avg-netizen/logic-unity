import LogicUnity.CrossRepo.DotRankWidthCompressionLiveBound
import LogicUnity.CrossRepo.RawStableCopy

namespace LogicUnity.CrossRepo.DotRankWidthCompressionNaturality
open LogicUnity.TrackA.Raw RawBLPWellFormed RawOrderedCopy RawStableCopy
open DotRankWidthCompressionColumns DotRankWidthCompressionPrune DotRankWidthCompressionLiveBound

def renameRow (f : ℕ → ℕ) (r : Row×ℕ) : Row×ℕ := (r.1.map f,r.2)
def renamePairs (f : ℕ → ℕ) (A : Pairs) : Pairs := A.map (fun q=>(f q.1,f q.2))

theorem rename_select (f : ℕ→ℕ) (F : Function.Injective f) (A : Pairs) (live : Row) :
    selectPairs (renamePairs f A) (live.map f)=renamePairs f (selectPairs A live) := by
  unfold selectPairs renamePairs
  simp only [←List.map_take,←List.map_drop,List.map_append,List.filter_map]
  congr 2
  apply List.filter_congr
  intro q M
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq]
  constructor
  · intro H
    obtain ⟨x,X,E⟩ := List.mem_map.mp H
    exact (F E) ▸ X
  · intro H
    exact List.mem_map.mpr ⟨q.1,H,rfl⟩

theorem rename_rig (f : ℕ→ℕ) (A : Pairs) (J : Row) (i : ℕ)
    (H : f (i+1)=f i+1) :
    renameRow f (rig A J i)=rig (renamePairs f A) (J.map f) (f i) := by
  simp [renameRow,rig,renamePairs,lefts,rights,List.map_map,Function.comp_def,H]

/-- Selection is a natural operation on paired columns under a common
renaming. This identity permits movement of the reduced representation
instead of repeatedly reconstructing the removed names. -/
theorem pruning_natural (f : ℕ→ℕ) (F : Function.Injective f)
    (A : Pairs) (J : Row) (i : ℕ) (live : Row) (H : f (i+1)=f i+1) :
    renameRow f (rig (selectPairs A live) J i) =
      rig (selectPairs (renamePairs f A) (live.map f)) (J.map f) (f i) := by
  rw [rename_rig _ _ _ _ H,rename_select f F]

private theorem donor_names (f : ℕ→ℕ) (D : Pat) :
    (D.map (renameRow f)).flatMap Prod.fst=(D.flatMap Prod.fst).map f := by
  induction D with
  | nil => rfl
  | cons r D IH => simp [renameRow,IH]

theorem head_rename {f : ℕ→ℕ} {r : Row×ℕ} (N : r.1≠[]) :
    (renameRow f r).1.headD 0=f (r.1.headD 0) := by
  obtain ⟨a,b⟩ := r
  cases a with
  | nil => contradiction
  | cons x xs => rfl

theorem cut_rename {f : ℕ→ℕ} {r : Row×ℕ} {i : ℕ} (V : RowAt i r) :
    cutLo (renameRow f r)=f (cutLo r) := by
  unfold cutLo
  exact fromEnd_map f r.1 (by omega) V.step_fits

/-- If the donor interval is transported as a whole (rather than sliced
by a seam), it is not merely the physical row width that is invariant:
the complete live external name list is the image of the old one. -/
theorem live_transport {P P' : Pat} {r : Row×ℕ} {i : ℕ}
    {f : ℕ→ℕ} (F : StrictMono f) (V : RowAt i r)
    (S : spanRows (P'++[renameRow f r]) (renameRow f r) =
      (spanRows (P++[r]) r).map (renameRow f)) :
    liveExternal P' (renameRow f r)=(liveExternal P r).map f := by
  have N : r.1≠[] := by have := V.nontrivial;intro H;rw [H] at this;simp at this
  unfold liveExternal liveNames
  rw [S,donor_names,head_rename N,cut_rename V,List.filter_map]
  congr 1
  apply List.filter_congr
  intro x X
  apply Bool.eq_iff_iff.mpr
  simp only [Function.comp_apply,decide_eq_true_eq,F.le_iff_le,F.lt_iff_lt]

theorem card_transport {P P' : Pat} {r : Row×ℕ} {i : ℕ}
    {f : ℕ→ℕ} (F : StrictMono f) (V : RowAt i r)
    (S : spanRows (P'++[renameRow f r]) (renameRow f r) =
      (spanRows (P++[r]) r).map (renameRow f)) :
    (liveExternal P' (renameRow f r)).toFinset.card=(liveExternal P r).toFinset.card := by
  rw [live_transport F V S]
  have E : ((liveExternal P r).map f).toFinset=(liveExternal P r).toFinset.map ⟨f,F.injective⟩ := by
    ext x
    simp [List.mem_map]
  rw [E,Finset.card_map]

#print axioms pruning_natural
#print axioms live_transport
#print axioms card_transport
end LogicUnity.CrossRepo.DotRankWidthCompressionNaturality
