import LogicUnity.CrossRepo.JointPinsClosureWideRestore

/-!
# A bound on late motions yields a restart

For a proper cut the only remaining obstruction to restarting
is another input moving to the boundary above that cut. If a
response moves its lower endpoint up, it jumps the entire cut
and its image anchor fixes the required lower positions.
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



variable {i : ℕ}

variable {δ : Ω}

theorem TowerBoundary.local_respond (U : TowerBoundary q d t δ)
    (e : E n x y) (v : y n < δ)
    (j : i < n) (g : d ≤ y i) (h : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (F : Finset Ω) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ d ≤ f d := by
  classical
  obtain ⟨A,L,N⟩ := M
  let V := insert q (F.filter (· < d))
  have m : V.Nonempty := Finset.insert_nonempty _ _
  have l : V.max' m < d := (Finset.mem_insert.mp (V.max'_mem m)).elim
    (fun e => e.trans_lt U.limit.1) (fun i => (Finset.mem_filter.mp i).2)
  obtain ⟨r,w,z,_,T⟩ := U.limit.2 _ l
  let G := F ∪ A
  have Z : F ⊆ G := Finset.subset_union_left
  obtain ⟨f,H,I⟩ := T.fixed _ _ _ e v _ j (z.le.trans g) h G (by
    intro x s
    exact (Finset.mem_union.mp s).elim (low _) (L _))
  have H' : PosCopy (x n) (x 0) G f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have Q := H'.restrict Z
  refine ⟨f,⟨Q.mono,Q.fix,fun _ m h => H.pin _ m (Z h),Q.bound,Q.keep⟩,
    ⟨Q.mono,?_,Q.bound,Q.keep⟩,N _ _ H Finset.subset_union_right⟩
  intro v i a
  exact I _ (Z i) ((V.le_max' _ (Finset.mem_insert_of_mem
    (Finset.mem_filter.mpr ⟨i,a⟩))).trans w.le)

theorem TowerBoundary.respond (U : TowerBoundary q d t S)
    (e : E n x y) (v : y n < S)
    (j : i < n) (g : d ≤ y i) (h : y i ≤ t)
    (M : Marked (Response n x y E E) (y n) d d)
    (F : Finset Ω) (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ PosCopy (x n) d F f ∧ d ≤ f d :=
  U.local_respond e v j g h M F low

theorem ProperCut.mark_cap (B : ProperCut (o) d b t δ) (U : RestartObstruction q d t δ)
    (cap : ∀ r, b < r → r ≤ t → ¬AnyMotion (o) d r)
    (e : E n x y) (v : y n < δ) (k : b < y n)
    (j : i < n) (g : d ≤ y i) (h : y i ≤ t) :
    Marked (Response n x y E E) (y n) d d := by
  have X := U.limit.floor e v j g h
  have W := row_system hreg e j ((botElem_le hreg _).trans_lt U.limit.1)
    ((U.limit.reach hreg U.lt.le).2.lower X ((e.shape.le _ j.le).trans h))
  refine (W.dichotomy hreg (U.limit.rigid hreg U.lt U.base.bound)).resolve_right ?_
  rintro ⟨w,N⟩
  exact cap _ ((w.le_of_lt k).lt_of_ne fun h => B.still ⟨_,h.symm ▸ N⟩) h ⟨_,N⟩

theorem ProperCut.fixed_cap (B : ProperCut (o) d b t δ) (U : RestartObstruction q d t δ)
    (cap : ∀ r, b < r → r ≤ t → ¬AnyMotion (o) d r)
    (e : E n x y) (v : y n < δ) (k : b < y n)
    (j : i < n) (g : d ≤ y i) (h : y i ≤ t) :
    FixThrough d n x y := by
  classical
  have X := U.limit.floor e v j g h
  have M := B.mark_cap hreg U cap e v k j g h
  rcases le_or_gt (x i) b with z|z
  · exact (B.hold _ _ _ e k v _ j X z M).2
  intro F low
  obtain ⟨A,J⟩ := U.base.out
  let G := insert (o) (insert q (insert d (insert b (insert (y i) (A ∪ F)))))
  have D : d ∈ G := by simp [G]
  have H : b ∈ G := by simp [G]
  have Y : y i ∈ G := by simp [G]
  have Z : F ⊆ G := fun _ j => by simp [G,j]
  have o' := U.limit.1.trans (B.low.trans k)
  have W : ∀ z ∈ G, z < y n := by
    intro z m
    simp only [G,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|m|m
    exacts [(botElem_le hreg _).trans_lt o',o',B.low.trans k,k,e.shape.right _ _ j le_rfl,
      (J.1 _ m).trans_lt o',low _ m]
  obtain ⟨f,V,Q,fd⟩ := U.local_respond e v j g h M G W
  rcases fd.eq_or_lt with l|l
  · have I := Q.restrict Z
    refine ⟨f,⟨I.mono,fun _ i => V.fix _ (Z i),fun _ j h => V.pin _ j (Z h),I.bound,I.keep⟩,?_⟩
    intro z i u
    rcases u.eq_or_lt with rfl|u
    exacts [l.symm,I.fix _ i u]
  have R : Reach (f d) (f (y i)) := Q.keep _ _ _
    ((U.limit.reach hreg U.lt.le).2.lower g h) (fun _ _ => ⟨D,Y⟩)
  rw [V.pin _ j.le Y] at R
  have g' : b < f d := lt_of_not_ge fun u => z.not_ge (B.level.blocks (R.param l) u)
  have P : WideCopy (o) q d b t δ (x n) G f :=
    ⟨Q,D,by simp [G],by simp [G],H,(g'.trans (Q.mono _ D _ H B.low)).le,
      fun _ j => (W _ j).trans v,A,J,fun _ i => by simp [G,i]⟩
  have I := (P.keep hreg U B
    (fun _ _ _ e X Y _ _ _ => through_head e (X.trans Y.symm) (g'.le.trans_eq X.symm))
    (.inr cap)).restrict Z
  refine ⟨_,⟨I.mono,?_,?_,I.bound,I.keep⟩,fun _ _ u => if_pos (u.trans B.low.le)⟩
  · intro r i u
    by_cases h : r ≤ b
    · exact if_pos h
    exact (show restoreThrough b f r = f r from if_neg h).trans (V.fix _ (Z i) u)
  intro r i m
  by_cases l : y r ≤ b
  · have y' : y r < d := lt_of_not_ge fun t =>
      l.not_gt (g'.trans_le ((t.eq_or_lt.elim (fun g => (congrArg f g).le)
        (fun g => (Q.mono _ D _ (Z m) g).le)).trans_eq (V.pin _ i (Z m)) |>.trans
          (e.shape.le _ i)))
    exact (show restoreThrough b f (y r) = y r from if_pos l).trans
      ((Q.fix _ (Z m) y').symm.trans (V.pin _ i (Z m)))
  exact (show restoreThrough b f (y r) = f (y r) from if_neg l).trans (V.pin _ i (Z m))

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.ProperCut.fixed_cap
