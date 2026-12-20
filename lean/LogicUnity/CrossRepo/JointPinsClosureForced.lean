import LogicUnity.CrossRepo.JointPinsClosureCluster

/-!
# A forced increase at one marked coordinate

A finite test up through stage one can force the image of a point
to pass a later pinned coordinate. Such a constraint transfers
backwards along every stage-one motion. A single test then witnesses
failure of one-mark reflection, with least top exactly stage one.
-/

namespace LogicUnity.CrossRepo.JointPinsClosure

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsStageOneBarriers
  JointPinsStageOneParamThreshold JointPinsOpusRestart JointPinsSlidingDichotomy
  JointPinsRoom JointPinsParamClosureEquiv JointPinsLaneTwoSidedPin
open JointPinsCutPrefixLowering (replacePrefix)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open SubtleOmega

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q t : Ω} {m n s : ℕ} {x y z : ℕ → Ω}
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
local notation "o" => botElem hreg


variable {F : Finset Ω}

def Forced (z a c p : Ω) := ∃ F : Finset Ω, p ∈ F ∧ a ∈ F ∧ (∀ u ∈ F, u ≤ a) ∧
  ∀ f : Ω → Ω, PosCopy a z F f → c ≤ f p

theorem Forced.right (h : Forced d a c p) (j : p ≤ q) (v : q ≤ a) :
    Forced d a c q := by
  classical
  rcases j.eq_or_lt with rfl|j
  · exact h
  obtain ⟨F,i,k,b,g⟩ := h
  have u := Finset.subset_insert q F
  refine ⟨insert q F,Finset.mem_insert_self _ _,u k,?_,fun f K =>
    (g _ (K.restrict u)).trans (K.mono _ (u i) _ (Finset.mem_insert_self _ _) j).le⟩
  intro r w
  exact (Finset.mem_insert.mp w).elim (fun h => h.le.trans v) (b r)

theorem Forced.diagram_at (h : Forced (o) S c p) (l : p < c) (v : p < S) :
    ∃ (k : ℕ) (D : PosDemand (k+1)) (i : Fin (k+1)),
      LeastTopParam (nameAt v D i) (S) ∧
      ∀ w, Realizes D w → w (Fin.last k) < S → c ≤ w i := by
  obtain ⟨F,j,z,b,H⟩ := h
  obtain ⟨k,w,D,m,r,g⟩ := diagram (show F.Nonempty from ⟨_,j⟩)
  have e (u) : u ∈ F ↔ ∃ i, w i = u := by
    change u ∈ (F : Set Ω) ↔ u ∈ Set.range w
    rw [m]
  obtain ⟨i,d⟩ := (e p).mp j
  obtain ⟨y,x⟩ := (e (S)).mp z
  have t := le_antisymm (b _ ((e _).mpr ⟨Fin.last k,rfl⟩))
    (x.ge.trans (r.1.monotone (Fin.le_last y)))
  have R : ∀ v', Realizes D v' → v' (Fin.last k) < S → c ≤ v' i := by
    intro v' Z L
    obtain ⟨f,Y,A⟩ := g _ Z
    exact (H f (A _ _ L (fun r _ v' => (no_bottom hreg r v').elim))).trans_eq
      ((congrArg f d.symm).trans (Y i))
  refine ⟨k,D,i,⟨⟨w,(realizes_nameAt v _).mpr ⟨r,d⟩,t⟩,?_⟩,R⟩
  intro w' V
  obtain ⟨Q,J⟩ := (realizes_nameAt v _).mp V
  exact le_of_not_gt fun a => l.not_ge ((R _ Q a).trans_eq J)

theorem Forced.no_mark (h : Forced (o) S c p) (l : p < c) (v : p < S) :
    ¬ OneMark S p := by
  obtain ⟨k,D,i,A,_⟩ := h.diagram_at hreg l v
  exact (no_mark_iff v).mpr ⟨k,D,i,_,A,le_rfl⟩

theorem pin_eventual (h : PinnedBelowBelow a p) :
    ∃ z < a, ∀ t, z < t → t ≤ a → PinnedBelowBelow t p := by
  obtain ⟨k,D,i,⟨w,r,j,b⟩,v⟩ := h
  exact ⟨_,b,fun _ l u => ⟨k,D,i,⟨w,r,j,l⟩,fun _ m g => v _ m (g.trans_le u)⟩⟩

theorem Forced.motion (h : Forced (o) S c q) (M : Motion (o) S p q)
    (P : PinnedBelowBelow S c) : Forced (o) S c p := by
  classical
  obtain ⟨F,i,j,L,K⟩ := h
  obtain ⟨z,b,v⟩ := pin_eventual P
  obtain ⟨t,_,A,d,g,w⟩ := limitOfTops_stageOne hreg z b
  obtain ⟨W,m,B,V⟩ := Level.test A (z:=(o)) (S)
  let G := insert (o) (insert p (F ∪ W))
  have u : F ⊆ G := fun _ r => by simp [G,r]
  have a : W ⊆ G := fun _ r => by simp [G,r]
  have r : p ∈ G := by simp [G]
  refine ⟨G,r,u j,?_,?_⟩
  · intro y Y
    simp only [G,Finset.mem_insert,Finset.mem_union] at Y
    rcases Y with rfl|rfl|Y|Y
    exacts [(M.lo.trans (M.1.trans M.hi)).le,(M.1.trans M.hi).le,L _ Y,
      (B _ Y).trans (g.trans w).le]
  intro f H
  have t' := ((V _ a f H).trans_lt (H.mono _ (a m) _ (u j) (g.trans w)))
  have N := M.map H (by simp [G]) r (u i) (u j)
  have p' := v _ (d.trans_lt t') (H.bound _ (u j)).le
  exact le_of_not_gt fun q' => N.unpinned q'.le (K _ (H.restrict u)) p'

theorem Forced.gap (h : Forced (o) S c p) (l : p < c) (v : p < S) : S < C :=
  gap_of_no_mark hreg v (h.no_mark hreg l v)

theorem Forced.not_recurrent (h : Forced (o) S c p) (l : p < c) (v : p < S) :
    ¬ Recurrent S := by
  classical
  intro R
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨u,g⟩ := exists_covBy_of_noMaxOrder (S)
  obtain ⟨F,i,j,b,H⟩ := h
  obtain ⟨f,K⟩ := ((next_iff g).mpr R).respond F (fun r m => (b _ m).trans_lt g.lt)
  have q := H _ ⟨K.mono,fun r _ d => (no_bottom hreg r d).elim,K.bound,K.keep⟩
  exact l.not_ge (q.trans_eq (K.fix _ i v))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Forced.diagram_at
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Forced.motion
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Forced.not_recurrent
