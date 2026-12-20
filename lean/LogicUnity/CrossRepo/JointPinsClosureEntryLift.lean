import LogicUnity.CrossRepo.JointPinsClosureFloorReplace

/-!
# Pulling immediate rows through finite substitutions

Only positive copies on finite tests through the last proper input
are needed. They may change any lower point above the fixed prefix.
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


variable {i : ℕ} {X Y : ℕ → Ω}

def EntryLift (q b t : Ω) :=
  ∀ F : Finset Ω, (∀ z ∈ F, z ≤ b) → ∀ c, t < c →
    ∃ g, PosCopy c q F g ∧ g b = t

theorem TerminalLift.entry (L : TerminalLift b t) (u : b ≤ t) (g : q ≤ b) :
    EntryLift q b t := by
  classical
  intro F low c l
  let h := Function.update id b t
  have T : h b = t := Function.update_self ..
  refine ⟨h,⟨OrderOn.top (f:=id) (fun _ _ _ _ k => k) low u,
    fun _ _ k => Function.update_of_ne (k.trans_le g).ne _ _,?_,?_⟩,T⟩
  · intro z m
    rcases (low _ m).eq_or_lt with rfl|k
    · exact T.trans_lt l
    exact (show h z = z from Function.update_of_ne k.ne _ _).trans_lt
      (k.trans_le u |>.trans l)
  exact fun _ _ _ e M => L _ _ _ e (low _ (M _ le_rfl).2)

theorem EntryLift.pull (L : EntryLift q (Y i) (y i))
    (e : E n x y) (j : i < n) (v : x i = q)
    (T : Shape n X Y) (w : Y i ⋖ Y n) (u : X i = q)
    (D : ∀ k < i, y k < q ∧ X k = x k ∧ Y k = y k) : E n X Y := by
  classical
  refine unfold_E.mpr ⟨T,?_⟩
  intro F low
  let B := insert (Y i) F
  have P : Y i ∈ B := Finset.mem_insert_self _ _
  have Z : F ⊆ B := Finset.subset_insert _ _
  obtain ⟨g,H,A⟩ := L B (fun _ m => (Finset.mem_insert.mp m).elim Eq.le
    (fun k => w.le_of_lt (low _ k))) _ (e.shape.right _ _ j le_rfl)
  let G := B.image g
  have M (z) (m : z ∈ B) : g z ∈ G := Finset.mem_image_of_mem _ m
  obtain ⟨f,R⟩ := e.respond G (by
    intro z m
    obtain ⟨a,k,rfl⟩ := Finset.mem_image.mp m
    exact H.bound _ k)
  have J := M _ P
  have Q := (congrArg f A).trans ((R.pin _ j.le (A ▸ J)).trans v)
  have Z0 : X 0 = x 0 := (Nat.zero_le i).eq_or_lt.elim
    (fun t => t.symm ▸ u.trans v.symm) (fun t => (D _ t).2.1)
  have X0 : X 0 ≤ q := (Nat.zero_le i).eq_or_lt.elim
    (fun t => ((congrArg X t).trans u).le) (fun t => ((T.left _ _ t j.le).trans_eq u).le)
  refine ⟨f ∘ g,fun _ m _ l h =>
    R.mono _ (M _ (Z m)) _ (M _ (Z l)) (H.mono _ (Z m) _ (Z l) h),?_,?_,?_,?_⟩
  · intro z m h
    have B' := H.fix _ (Z m) (h.trans_le X0)
    exact (congrArg f B').trans (R.fix _ (B' ▸ M _ (Z m)) (h.trans_eq Z0))
  · intro k l m
    by_cases h : k = i
    · subst k
      exact Q.trans u.symm
    have r := last_index T j w l (low _ m) h
    have K := D _ r
    have G' := (H.fix _ (Z m) (K.2.2.trans_lt K.1)).trans K.2.2
    exact (congrArg f G').trans ((R.pin _ l (G' ▸ M _ (Z m))).trans K.2.1.symm)
  · intro z m
    have R' := u.symm.trans_lt (T.left _ _ j le_rfl)
    rcases (w.le_of_lt (low _ m)).eq_or_lt with rfl|d
    · exact Q.trans_lt R'
    exact (R.mono _ (M _ (Z m)) _ J (H.mono _ (Z m) _ P d)).trans (Q.trans_lt R')
  intro k a b' t h
  exact R.keep _ _ _ (H.keep _ _ _ t (fun _ l => ⟨Z (h _ l).1,Z (h _ l).2⟩))
    (fun _ l => ⟨M _ (Z (h _ l).1),M _ (Z (h _ l).2)⟩)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.EntryLift.pull
