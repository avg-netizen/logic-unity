import LogicUnity.CrossRepo.JointPinsClosureNestedPrepare

/-!
# Restoring the starting point in a nested interval

An escaping terminal pair uses the enclosing interval's exterior
rule. A terminal pair inside the interval uses transitivity of
reach. A proper occurrence uses a response at a smaller roof.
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


variable {F U : Finset Ω} {f : Ω → Ω} {r : Ω}

theorem Nested.terminal (H : Nested q d a t c) (J : Exterior q t c U)
    (e : E n x y) (b : y n < c) (X : x n = d) (Y : d < y n)
    (G : PosCopy r d F f) (M : On F n x y)
    (Z : insert q U ⊆ F) (D : d ∈ F) (k : d ≤ f d) (v : f d ≤ a) :
    (∀ i < n, y i < d) ∧ At n x y d (f (y n)) := by
  classical
  rcases lt_or_ge a (y n) with l|l
  · obtain ⟨_,h,W⟩ := H.outer.cross J H.level H.sub e b (H.low.trans_eq X.symm)
      (X.le.trans H.high.le) l
    have V : PosCopy r q F f :=
      ⟨G.mono,fun _ m l => G.fix _ m (l.trans H.low),G.bound,G.keep⟩
    have Q := Z (Finset.mem_insert_self _ _)
    have g := k.trans (G.mono _ D _ (M _ le_rfl).2 Y).le
    have R := W _ _ _ (fun _ m => Z (Finset.mem_insert_of_mem m)) M V Q
      (G.fix _ Q H.low) (X.le.trans g)
    rw [X] at R
    exact ⟨fun _ j => (h _ j).trans H.low,R⟩
  have L (i) (j : i < n) : y i < d := by
    have s := (e.shape.left _ _ j le_rfl).trans_eq X
    exact lt_of_not_ge fun h => s.not_ge (H.pass e b j h
      ((e.shape.right _ _ j le_rfl).le.trans l))
  have V : Reach (f d) (f (y n)) :=
    G.keep _ _ _ (Reach.lower H.top.1 Y.le l) (fun _ _ => ⟨D,(M _ le_rfl).2⟩)
  have R : Reach d (f (y n)) := E.comp (Reach.lower H.top.1 k v) V
  refine ⟨L,?_⟩
  rcases Nat.eq_zero_or_pos n with rfl|j
  · exact R.congr (by intro i j; interval_cases i; simp)
      (by intro i j; interval_cases i; simp)
  have W := G.keep _ _ _ e M
  have A : d ≤ (f ∘ x) n := by simpa [X] using k
  have B (i) (j : i < n) : (f ∘ y) i < d :=
    (G.fix _ (M _ j.le).2 (L i j)).trans_lt (L i j)
  have E' := shorten_terminal W j R A B le_rfl (A.trans (W.shape.le _ le_rfl)) le_rfl
  refine E.congr E' ?_ ?_ <;> intro i h <;> rcases h.eq_or_lt with rfl|h
  · simp
  · simp [h.ne,G.fix _ (M _ h.le).1 ((e.shape.le _ h.le).trans_lt (L _ h))]
  · simp
  simp [h.ne,G.fix _ (M _ h.le).2 (L _ h)]

include hreg in
theorem Nested.keep (H : Nested q d a t c) (J : Exterior q t c U)
    (e : E n x y) (b : y n < c) (m : On F n x y)
    (G : PosCopy r d F f) (Z : insert q U ⊆ F) (z : d ∈ F)
    (v : d ≤ f d) (g : f d ≤ a)
    (D : Ready d a n (f ∘ x) (f ∘ y)) :
    E n (Function.update f d d ∘ x) (Function.update f d d ∘ y) := by
  classical
  have W := G.keep _ _ _ e m
  rcases v.eq_or_lt with h|h
  · have U : Function.update f d d = f := by
      convert Function.update_eq_self d f using 1
      exact congrArg (Function.update f d) h
    rwa [U]
  by_cases L : ∃ i < n, y i = d
  · obtain ⟨i,j,r⟩ := L
    have X := (H.fixed_iff hreg e b j).mpr r
    have P := D.lower W j (by simpa [r] using h) (by simpa [r] using g)
      (by simp [r,X]) (by
        intro s k
        have l := (e.shape.right _ _ k j.le).trans_eq r
        exact (G.fix _ (m _ (k.le.trans j.le)).2 l).trans_lt l)
    exact P.congr (fun _ k => update_at_unique e.shape.left j.le X k)
      (fun _ k => update_at_unique e.shape.right j.le r k)
  have Y (i) (j : i < n) : y i ≠ d := fun e => L ⟨i,j,e⟩
  have X (i) (j : i < n) : x i ≠ d :=
    fun h => Y i j ((H.fixed_iff hreg e b j).mp h)
  have fix (r) (j : r ∈ F) (k : r ≤ d) : Function.update f d d r = r := by
    rcases k.eq_or_lt with rfl|l
    · simp
    rw [Function.update_of_ne l.ne]; exact G.fix _ j l
  by_cases l : y n = d
  · have U (i) (j : i ≤ n) : y i ≤ d := by
      rcases j.eq_or_lt with rfl|l'
      exacts [l.le,(e.shape.right _ _ l' le_rfl).le.trans l.le]
    exact e.congr (fun _ j => (fix _ (m _ j).1 ((e.shape.le _ j).trans (U _ j))).symm)
      (fun _ j => (fix _ (m _ j).2 (U _ j)).symm)
  by_cases B : x n = d
  · have b' := (B.ge.trans (e.shape.le _ le_rfl)).lt_of_ne (Ne.symm l)
    obtain ⟨K,P⟩ := H.terminal J e b B b' G m Z z h.le g
    refine E.congr P ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
    · simp [B]
    · rw [Function.update_of_ne j.ne]
      exact (fix _ (m _ j.le).1 ((e.shape.le _ j.le).trans (K _ j).le)).symm
    · simp [l]
    rw [Function.update_of_ne j.ne]
    exact (fix _ (m _ j.le).2 (K _ j).le).symm
  refine W.congr ?_ ?_ <;> intro i j <;> rcases j.eq_or_lt with rfl|j
  · simp [B]
  · simp [X _ j]
  · simp [l]
  simp [Y _ j]

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Nested.terminal
#print axioms LogicUnity.CrossRepo.JointPinsClosure.Nested.keep
