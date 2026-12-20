import LogicUnity.CrossRepo.JointPinsClosureFiniteKeep

/-!
# Restarting after any finite cap

The position of the last exceptional motion may be anywhere
in the finite succession from the limiting start. Closing the
support under predecessors handles both fixed and raised images
of that start.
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


theorem FiniteCap.through (L : FiniteCap hreg q d b t) :
    ∀ n (x y : ℕ → Ω), E n x y → y n < S → b < y n →
      ∀ i < n, d ≤ y i → y i ≤ t → FixThrough b n x y := by
  classical
  obtain ⟨A,J⟩ := L.base.out
  suffices main : ∀ r ≤ S, ∀ n (x y : ℕ → Ω), E n x y → y n < r → b < y n →
      ∀ i < n, d ≤ y i → y i ≤ t → FixThrough b n x y from main _ le_rfl
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro h n x y e w s i j l v F low
    have z := w.trans_le h
    have d' := L.gt.trans s
    have q' := L.limit.1.trans d'
    let C' := insert b (insert d (insert q (A ∪ F)))
    obtain ⟨B,I,O,P⟩ := close_test C'
    have D : d ∈ B := I (by simp [C'])
    have H : b ∈ B := I (by simp [C'])
    have Q : q ∈ B := I (by simp [C'])
    have U : A ⊆ B := fun _ m => I (by simp [C',m])
    have M : F ⊆ B := fun _ m => I (by simp [C',m])
    have Y : ∀ u ∈ B, u < y n := by
      intro u m
      obtain ⟨r,k,p⟩ := P _ m
      apply p.trans_lt
      simp only [C',Finset.mem_insert,Finset.mem_union] at k
      rcases k with rfl|rfl|rfl|m|m
      exacts [s,d',q',(J.1 _ m).trans_lt q',low _ m]
    obtain ⟨f,V,X,K⟩ := L.prepare hreg e z s j l v D H Y
    rcases K with K|⟨_,K⟩
    · obtain ⟨T,W⟩ := L.based hreg e z s ⟨X,O,D,K⟩ V Y
      have N : PosCopy (x n) (x 0) B (backTo d f) := ⟨T.mono,T.fix,T.bound,T.keep⟩
      have Z := N.restrict M
      exact ⟨_,⟨Z.mono,Z.fix,fun _ p g => T.pin _ p (M g),Z.bound,Z.keep⟩,fun _ m => W _ (M m)⟩
    have I := restore_order V.mono H K.raised
    refine ⟨restoreThrough b f,⟨fun _ l _ h => I _ (M l) _ (M h),?_,?_,?_,?_⟩,?_⟩
    · intro u m k
      by_cases a : u ≤ b
      · exact if_pos a
      exact (show restoreThrough b f u = f u from if_neg a).trans (V.fix _ (M m) k)
    · intro r m k
      by_cases a : y r ≤ b
      · rw [show restoreThrough b f (y r) = y r from if_pos a]
        rcases lt_or_ge (y r) d with Y|Y
        · exact (K.copy.fix _ (M k) Y).symm.trans (V.pin _ m (M k))
        have j' := m.lt_of_ne (fun l => (lt_irrefl _) (low _ (l ▸ k : y n ∈ F)))
        exact (L.hold hreg e z s j' ((L.long hreg).pass hreg e j'
          (L.band.lower Y a))).symm
      exact (show restoreThrough b f (y r) = f (y r) from if_neg a).trans (V.pin _ m (M k))
    · intro u m
      by_cases a : u ≤ b
      · exact (show restoreThrough b f u = u from if_pos a).trans_lt
          ((a.trans K.raised).trans_lt (V.bound _ H))
      exact (show restoreThrough b f u = f u from if_neg a).trans_lt (V.bound _ (M m))
    · intro m X Y e' mem
      have W : On B m X Y := fun _ j => ⟨M (mem _ j).1,M (mem _ j).2⟩
      have u := (e.shape.le _ le_rfl).trans_lt w
      have J' : ThroughBand b t (x n) := fun _ _ _ r t _ p a l =>
        ih _ u (u.le.trans h) _ _ _ r t (a.trans_lt (r.shape.right _ _ p le_rfl)) _ p
          (L.gt.le.trans a) l
      exact L.keep hreg J U Q K J' e' ((low _ (mem _ le_rfl).2).trans z) W
    exact fun _ _ l => if_pos l

theorem FiniteCap.restart (L : FiniteCap hreg q d b t) : RestartRegion d b t S := by
  classical
  have g := L.limit.1
  have h := L.band.le
  have k := L.bound hreg
  obtain ⟨A,J⟩ := L.base.out
  refine ⟨L.gt.trans k,h,k,L.band.level,?_,
    L.base.bound,⟨L.high hreg,?_⟩,?_,?_,insert q A,?_,?_⟩
  · intro n x y e u v i j a l
    exact L.hold hreg e v (u.trans_le (e.shape.le _ le_rfl)) j (L.band.lower a.le l)
  · intro z m
    exact L.base.top.2 (JointPinsCoreHardWalls.reach_trans
      (Reach.lower L.base.top.1 g.le (L.gt.trans k).le) m)
  · intro n x y e v i j l
    exact L.base.proper _ _ _ e v _ j (g.le.trans l)
  · intro n x y e v i j l u z F low
    obtain ⟨f,H,V⟩ := L.through hreg _ _ _ e v z i j l u F low
    exact ⟨f,H,fun _ m w => V _ m (w.trans h)⟩
  · intro z m
    exact (Finset.mem_insert.mp m).elim (fun u => u.le.trans g.le) (fun v => (J.1 _ v).trans g.le)
  intro n x y e v h z s
  obtain ⟨n',l,V⟩ := J.2 _ _ _ e v (g.trans h) z s
  refine ⟨n',fun _ m => (l _ m).trans g,?_⟩
  intro F a f Z m K _ _ j
  have Q := Z (Finset.mem_insert_self _ _)
  exact V _ _ _ (fun _ z => Z (Finset.mem_insert_of_mem z)) m
    ⟨K.mono,fun _ m h => K.fix _ m (h.trans g),K.bound,K.keep⟩ Q (K.fix _ Q g) j

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FiniteCap.restart
