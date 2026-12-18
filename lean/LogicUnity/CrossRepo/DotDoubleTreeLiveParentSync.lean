import LogicUnity.CrossRepo.DotDoubleTreeLiveParentPaths

namespace LogicUnity.CrossRepo.DotDoubleTreeLiveParent
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open RankLowerBounds DoubleTreeQiDerivedWQO

def TapeParents (P : Pat) : List ℕ := (P.drop 2).map liveParent

def RawPositive (P Q : Pat) (f : ℕ→ℕ) : Prop :=
  (∀ i<(TapeParents P).length, f i<(TapeParents Q).length) ∧
  (∀ i j, i<j → j<(TapeParents P).length → f i<f j) ∧
  (∀ i j, i<(TapeParents P).length → j<(TapeParents P).length →
    LiveAnc (TapeParents P) 3 i j → LiveAnc (TapeParents Q) 3 (f i) (f j))

theorem tag_positive {x y : F} {f : ℕ→ℕ} (h : RawPositive (pat x) (pat y) f) : Pos x y f := by
  unfold RawPositive TapeParents at h
  rw [pat_tags_actual,pat_tags_actual,tag_length,tag_length] at h
  refine ⟨h.1,h.2.1,?_⟩
  intro i j ij jx a
  have ix := ij.trans jx
  exact ((liveAnc_span (by decide : (0:ℕ)<3) (h.1 i ix) (h.1 j jx)).1 (h.2.2 i j ix jx
    ((liveAnc_span (by decide : (0:ℕ)<3) ix jx).2 ⟨ij,a⟩))).2

/-- Public rank statement in terms of actual row addresses, with no ordinal
ranks in the tags or in the cover condition. -/
theorem raw_positive_rank {x y : F} {f : ℕ→ℕ} (h : RawPositive (pat x) (pat y) f)
    {α β : Ordinal.{0}} (hp : HasRankRaw (pat x) α) (hq : HasRankRaw (pat y) β) : α≤β := by
  have e := positive_rank (tag_positive h)
  have lp := hasRankRaw_unique hp (repr_ofF x ▸ forest_rank_is_notation x)
  have lq := hasRankRaw_unique hq (repr_ofF y ▸ forest_rank_is_notation y)
  simpa only [lp,lq] using e

/-- The affine diagram includes every ordinary raw row. The same finite map
must serve both forests; separate existence of each cover is not assumed to
synchronize. -/
structure Full (k : ℕ) extends Marked k where
  row_bound : ∀ i<(TapeParents tape).length, i+3<diagram.M+1

def AffineWitness {k} (P Q : DerivedQiDiagram k)
    (f : Fin (P.M+1)→Fin (Q.M+1)) : Prop :=
  StrictMono f ∧
  (∀ i j : Fin (P.M+1), DerivedR1 P.hist P.M P.lvl i.val j.val →
    DerivedR1 Q.hist Q.M Q.lvl (f i).val (f j).val) ∧
  (∀ i j : Fin (P.M+1), DerivedR2 P.hist P.M P.lvl i.val j.val →
    DerivedR2 Q.hist Q.M Q.lvl (f i).val (f j).val) ∧
  (∀ i : Fin (P.M+1), DerivedLvl P.hist P.M P.lvl i.val =
    DerivedLvl Q.hist Q.M Q.lvl (f i).val)

/-- Derived charts are indexed by DFS slots; these are not raw row names. -/
def pinAt {k} (D : DerivedQiDiagram k) (i : Fin (D.M+1)) : Fin (D.M+1) :=
  ⟨(derivedPins D.hist D.M D.lvl)[i.val]'(by simpa [derivedPins_length] using i.isLt),
    Nat.lt_succ_of_le (mem_derivedPins_iff.mp (List.getElem_mem _))⟩

noncomputable def pinPerm {k} (D : DerivedQiDiagram k) : Fin (D.M+1) ≃ Fin (D.M+1) :=
  Equiv.ofBijective (pinAt D) (Finite.injective_iff_bijective.mp (by
    intro i j e
    apply Fin.ext
    exact (List.Nodup.getElem_inj_iff (derivedPins_nodup D.hist D.M D.lvl)).mp
      (congrArg Fin.val e)))

noncomputable def rawImage {k} {P Q : DerivedQiDiagram k}
    (f : Fin (P.M+1) → Fin (Q.M+1)) (i : Fin (P.M+1)) : Fin (Q.M+1) :=
  pinPerm Q (f ((pinPerm P).symm i))

noncomputable def Synchronized {k} (P Q : Full k) : Prop :=
  ∃ f : Fin (P.diagram.M+1)→Fin (Q.diagram.M+1), AffineWitness P.diagram Q.diagram f ∧
  ∃ g : ℕ→ℕ, RawPositive P.tape Q.tape g ∧
    ∀ i (h : i<(TapeParents P.tape).length), (rawImage f ⟨i+3,P.row_bound i h⟩).val=g i+3

theorem Synchronized.affine {k} {P Q : Full k} (h : Synchronized P Q) : DoubleCover P.diagram Q.diagram := by
  obtain ⟨f,h,_⟩ := h
  exact ⟨f,h⟩

theorem Synchronized.rank {k} {P Q : Full k} (h : Synchronized P Q)
    {α β : Ordinal.{0}} (hp : HasRankRaw P.tape α) (hq : HasRankRaw Q.tape β) : α≤β := by
  obtain ⟨_,_,g,r,_⟩ := h
  rw [←P.actual,←Q.actual] at r
  exact raw_positive_rank r (P.actual.symm ▸ hp) (Q.actual.symm ▸ hq)

#print axioms raw_positive_rank
#print axioms Synchronized.rank


end LogicUnity.CrossRepo.DotDoubleTreeLiveParent
