import LogicUnity.CrossRepo.JointPinsClosureNestedKeep

/-!
# Closure of the interval construction under nesting

Induction on the roof of a row gives responses fixing the next
base. All interval properties, including the exterior condition,
then hold at the new pair of endpoints.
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

theorem FixThrough.response (A : FixThrough d n x y) (h : d < y n)
    (low : ∀ z ∈ F, z < y n) :
    ∃ f, Response n x y E E F f ∧ f d = d := by
  classical
  obtain ⟨f,H,K⟩ := A (insert d F) (by
    intro z m
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [h,low _ m])
  have J : PosCopy (x n) (x 0) (insert d F) f := ⟨H.mono,H.fix,H.bound,H.keep⟩
  have M := Finset.subset_insert d F
  have U := J.restrict M
  exact ⟨f,⟨U.mono,U.fix,fun _ k m => H.pin _ k (M m),U.bound,U.keep⟩,
    K _ (Finset.mem_insert_self _ _) le_rfl⟩

include hreg in
theorem Nested.child (H : Nested q d a t c) : Region d a c := by
  classical
  obtain ⟨U,J⟩ := H.outer.out
  refine ⟨H.high,H.sub.trans_lt H.outer.bound,H.top,
    fun _ _ _ e b _ j => H.proper e b j,?_,⟨_,H.exterior J⟩⟩
  suffices main : ∀ r ≤ c, ∀ n (x y : ℕ → Ω), E n x y → y n < r →
      ∀ i < n, d ≤ y i → y i ≤ a → FixThrough d n x y from main _ le_rfl
  intro r
  induction r using WellFoundedLT.induction with
  | ind r ih =>
    intro h n x y e b i j l v F low
    have z := b.trans_le h
    have o' := l.trans_lt (e.shape.right _ _ j le_rfl)
    let B := insert d (insert q (U ∪ F))
    have Z : insert q U ⊆ B := by
      intro x m
      rcases Finset.mem_insert.mp m with rfl|m
      · simp [B]
      simp [B,m]
    have D : d ∈ B := Finset.mem_insert_self _ _
    have M : F ⊆ B := fun _ m => by simp [B,m]
    obtain ⟨f,V,g,k,G⟩ := H.prepare hreg e z j l v (F:=B) (by
      intro u m
      simp only [B,Finset.mem_insert,Finset.mem_union] at m
      rcases m with rfl|rfl|m|m
      exacts [o',H.low.trans o',(J.1 _ m).trans_lt (H.low.trans o'),low _ m])
    have I := update_lower G D g
    refine ⟨Function.update f d d,⟨fun _ l _ h => I _ (M l) _ (M h),?_,?_,?_,?_⟩,?_⟩
    · intro u m l
      by_cases t : u = d
      · simp [t]
      rw [Function.update_of_ne t]
      exact V.fix _ (M m) l
    · intro s m w
      by_cases t : y s = d
      · have j' := m.lt_of_ne (fun l => (lt_irrefl _) (low _ (l ▸ w : y n ∈ F)))
        rw [t,Function.update_self,(H.fixed_iff hreg e z j').mpr t]
      rw [Function.update_of_ne t]
      exact V.pin _ m (M w)
    · intro u m
      by_cases t : u = d
      · rw [t,Function.update_self]; exact g.trans_lt (V.bound _ D)
      rw [Function.update_of_ne t]
      exact V.bound _ (M m)
    · intro m X Y e' mem
      have W : On B m X Y := fun _ j => ⟨M (mem _ j).1,M (mem _ j).2⟩
      have A := (V.bound _ (W _ le_rfl).2).trans_le (e.shape.le _ le_rfl)
      refine H.keep hreg J e' ((low _ (mem _ le_rfl).2).trans z) W G Z D g k ?_
      intro i j u v
      have E' := V.keep _ _ _ e' W
      exact fun _ l => (ih _ b z.le m _ _ E' A i j u.le v).response
        (u.trans (E'.shape.right _ _ j le_rfl)) l
    intro u m r
    rcases r.eq_or_lt with m'|m'
    · simp [m']
    rw [Function.update_of_ne m'.ne]
    exact G.fix _ (M m) m'

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Nested.child
