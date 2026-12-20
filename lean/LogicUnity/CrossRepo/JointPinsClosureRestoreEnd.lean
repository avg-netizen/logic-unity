import LogicUnity.CrossRepo.JointPinsClosureEndCompress

/-!
# Restoring a terminal source from full compression

When the entire input interval compresses below q, this bound can
be substituted for the terminal source. After a positive copy fixing
q, weakening recovers the original source.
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


variable {F : Finset Ω} {f : Ω → Ω}

theorem compress_end (e : E n x y) (k : q < x n)
    (V : Compresses (Response n x y E E) (y n) q (y n)) :
    0 < n ∧ E n (Function.update x n q) y := by
  classical
  have L := k.trans_le (e.shape.le _ le_rfl)
  have l : 0 < n := by
    by_contra! h
    obtain rfl := Nat.eq_zero_of_le_zero h
    obtain ⟨B,f,H,Y,D⟩ := V {q} (by simpa using L)
    have m := Finset.mem_singleton_self q
    exact (D q m L).ne (H.fix _ (Y m) k)
  have a (i) (j : i < n) : x i < q := by
    have r := e.shape.right _ _ j le_rfl
    obtain ⟨B,f,H,Y,D⟩ := V {y i} (by simpa using r)
    have m := Finset.mem_singleton_self (y i)
    exact (H.pin _ j.le (Y m)).symm.trans_lt (D _ m r)
  refine ⟨l,unfold_E.mpr ⟨⟨update_inc e.shape.left k.le a,e.shape.right,?_⟩,?_⟩⟩
  · intro i h
    rcases h.eq_or_lt with rfl|h
    · rw [Function.update_self]
      exact L.le
    rw [Function.update_of_ne h.ne]
    exact e.shape.le _ h.le
  intro F low
  obtain ⟨B,f,H,Y,D⟩ := V F low
  refine ⟨f,fun _ m _ j => H.mono _ (Y m) _ (Y j),?_,?_,?_,?_⟩
  · rw [Function.update_of_ne l.ne]
    exact fun _ m => H.fix _ (Y m)
  · intro i h m
    rcases h.eq_or_lt with rfl|h
    · exact (lt_irrefl _ (low _ m)).elim
    rw [Function.update_of_ne h.ne]
    exact H.pin _ h.le (Y m)
  · rw [Function.update_self]
    exact fun _ m => D _ m (low _ m)
  exact fun _ _ _ a m => H.keep _ _ _ a (fun _ j => ⟨Y (m _ j).1,Y (m _ j).2⟩)

theorem restore_compressed_end (e : E n x y) (k : q < x n)
    (V : Compresses (Response n x y E E) (y n) q (y n))
    (H : PosCopy a b F f) (M : On F n x y) (Q : q ∈ F) (Z : f q = q)
    (s : x n ≤ f (y n)) :
    E n (Function.update (f ∘ x) n (x n)) (f ∘ y) := by
  obtain ⟨l,A⟩ := compress_end e k V
  have D := H.keep _ _ _ A (by
    intro i h
    refine ⟨?_,(M _ h).2⟩
    rcases h.eq_or_lt with rfl|h
    · simpa using Q
    rw [Function.update_of_ne h.ne]
    exact (M _ h.le).1)
  have P : (f ∘ Function.update x n q) n ≤ x n := by simpa [Z] using k.le
  have W := D.weaken P s le_rfl (fun _ j => D.shape.right _ _ j le_rfl) (.inl l)
  refine W.congr ?_ ?_ <;> intro i h <;> rcases h.eq_or_lt with rfl|h <;>
    first | solve | simp | simp [h.ne]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.restore_compressed_end
