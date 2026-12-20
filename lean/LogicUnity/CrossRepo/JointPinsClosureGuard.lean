import LogicUnity.CrossRepo.JointPinsClosureAncestors

/-!
# Forcing a response above any specified lower bound

When q cannot move as an input, an earlier image reaching q must
exceed any prescribed bound below q, after a suitable finite test.
Otherwise one can raise all those images to the same bound and
obtain a motion. In particular, bounded reach predecessors suffice
to guard q itself.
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

def FloorTest (q : Ω) (A : Finset Ω) : Prop :=
  (∀ z ∈ A, z ≤ q) ∧
    ∀ n (x y : ℕ → Ω), E n x y → ∀ F f, Response n x y E E F f →
      A ⊆ F → q ∈ F → Reach (f q) q → q ≤ f q

theorem response_bot (e : E n x y) (H : Response n x y E E F f) (O : o ∈ F) :
    f (o) = (o) := by
  rcases (botElem_le hreg (x 0)).eq_or_lt with h|h
  · exact bottom_fix hreg H O (by rwa [from_bottom hreg e h.symm])
  exact H.fix _ O h

include hreg in
theorem lower_test (w : q ⋖ p) (I : InputRigid (o) q) (d : a < q) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ q) ∧
      ∀ n (x y : ℕ → Ω), E n x y → ∀ F f, Response n x y E E F f →
        A ⊆ F → q ∈ F → Reach (f q) q → a < f q := by
  classical
  by_contra! g
  have W (F : Finset Ω) (low : ∀ z ∈ F, z ≤ q) :
      ∃ f, PosCopy p (o) F f ∧ f (o) = (o) ∧ f q ≤ a ∧ Reach (f q) a ∧
        ∀ z ∈ F, z < q → f z < f q := by
    let A := insert (o) (insert q F)
    have O : o ∈ A := by simp [A]
    obtain ⟨n,x,y,e,B,f,H,K,Q,R,M⟩ := g A (by
      intro z m
      simp only [A,Finset.mem_insert] at m
      rcases m with rfl|rfl|m
      exacts [botElem_le hreg _,le_rfl,low _ m])
    have Z : F ⊆ B := fun _ v => K (by simp [A,v])
    have V (z) (m : z ∈ F) (l : z < q) := H.mono _ (Z m) _ Q l
    refine ⟨f,⟨fun _ c _ h => H.mono _ (Z c) _ (Z h),
      fun z _ l => (no_bottom hreg z l).elim,?_,
      fun _ _ _ e b => H.keep _ _ _ e (fun _ i => ⟨Z (b _ i).1,Z (b _ i).2⟩)⟩,
      response_bot hreg e H (K O),M,R.lower M d.le,V⟩
    intro z m
    rcases (low _ m).eq_or_lt with rfl|l
    · exact M.trans_lt (d.trans w.lt)
    exact (V _ m l).trans (M.trans_lt (d.trans w.lt))
  have oa : o < a := by
    have oq := (botElem_le hreg a).trans_lt d
    obtain ⟨f,_,o',k,_,l⟩ := W {o} (by simpa using oq.le)
    exact o'.symm.trans_lt ((l _ (by simp) oq).trans_le k)
  refine I p a ⟨d,unfold_E.mpr ⟨trip_shape oa d.le w.lt,?_⟩⟩
  intro F u
  have low (z) (m : z ∈ F) := w.le_of_lt (u _ m)
  obtain ⟨f,H,O,k,R,V⟩ := W F low
  have M : OrderOn F f := H.mono
  refine ⟨Function.update f q a,M.top low k,
    fun z _ l => (no_bottom hreg z l).elim,?_,?_,?_⟩
  · intro i j l
    interval_cases i
    · exact (Function.update_of_ne (oa.trans d).ne _ _).trans O
    · exact Function.update_self _ _ _
    exact (lt_irrefl p (u _ l)).elim
  · intro z m
    change Function.update f q a z < p
    rcases (low _ m).eq_or_lt with rfl|l
    · rw [Function.update_self]; exact d.trans w.lt
    rw [Function.update_of_ne l.ne]
    exact H.bound _ m
  exact fun _ _ _ e b => (top_iff M low b R).mpr (H.keep _ _ _ e b)

include hreg in
theorem bounded_floor_test (w : q ⋖ p) (I : InputRigid (o) q) (d : a < q)
    (B : ∀ z ∈ Earlier q, z ≤ a) : ∃ A, FloorTest q A := by
  obtain ⟨A,h,K⟩ := lower_test hreg w I d
  refine ⟨A,h,?_⟩
  intro n x y e F f H G Q R
  exact le_of_not_gt fun l => (K n x y e F f H G Q R).not_ge (B _ ⟨l,R⟩)

theorem FloorTest.floor {A : Finset Ω} (D : FloorTest q A)
    (e : E n x y) (H : Response n x y E E F f) (G : A ⊆ F)
    (Q : q ∈ F) (T : t ∈ F) (R : Reach q t) (u : q ≤ f t) :
    q ≤ f q := by
  have V : Reach (f q) (f t) := H.keep _ _ _ R (fun _ _ => ⟨Q,T⟩)
  exact le_of_not_gt fun l => l.not_ge (D.2 _ _ _ e F f H G Q (V.lower l.le u))

theorem finite_floor_test (D : (Earlier q).Finite) : ∃ A, FloorTest q A := by
  classical
  refine ⟨D.toFinset,fun _ m => (D.mem_toFinset.mp m).1.le,?_⟩
  intro n x y e F f H G Q R
  by_contra! g
  have mem (r) : r ∈ D.toFinset ↔ r < q ∧ Reach r q := Set.Finite.mem_toFinset D
  have B : insert q D.toFinset ⊆ F := Finset.insert_subset Q G
  refine no_injection_insert (fun k => (lt_irrefl _) ((mem _).mp k).1) H.mono B ?_
  intro r h
  apply (mem _).mpr
  rcases Finset.mem_insert.mp h with rfl|m
  · exact ⟨g,R⟩
  obtain ⟨l,k⟩ := (mem _).mp m
  have V : Reach (f r) (f q) := H.keep _ _ _ k (fun _ _ => ⟨G m,Q⟩)
  exact ⟨(H.mono _ (G m) _ Q l).trans g,E.comp V R⟩

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.lower_test
#print axioms LogicUnity.CrossRepo.JointPinsClosure.bounded_floor_test
