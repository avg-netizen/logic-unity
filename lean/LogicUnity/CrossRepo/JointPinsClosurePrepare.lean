import LogicUnity.CrossRepo.JointPinsClosureTestTerminal

/-!
# Preparing all tested positions for simultaneous restoration

For a limit, add its first reach to the test. A changed image
then lies strictly above its successor, because no successor
starts a strict reach. This lets one use only successor bounds
in the subsequent induction.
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

def PastStep (q a z u : Ω) :=
  z = u ∨ ∃ b, q < b ∧ Step b ∧ z ≤ b ∧ b ≤ a ∧ b < u

omit [WellFoundedLT Ω] in
theorem PastStep.le (H : PastStep q a d b) : d ≤ b :=
  H.elim Eq.le (fun ⟨_,_,_,h,_,k⟩ => h.trans k.le)

include hreg in
theorem Guarded.prepare (G : Guarded q a) (K : Step a) (d : Ω)
    (g : q < d) (l : d ≤ a) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ a) ∧
      ∀ F, A ⊆ F → ∀ v u f, PosCopy v u F f → f q = q → PastStep q a d (f d) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨A,U,H⟩ := G.test K g l
  rcases G d g l with ⟨J,_⟩|⟨J,R,_⟩
  · refine ⟨A,U,?_⟩
    intro F b v u f D Y
    exact (H F b _ _ _ D Y).eq_or_lt.imp id (fun h => ⟨d,g,J,le_rfl,l,h⟩)
  obtain ⟨r,w⟩ := exists_covBy_of_noMaxOrder d
  have m : r ≤ a := le_of_not_gt (w.2 (l.lt_of_ne fun e => J (e.symm ▸ K)))
  refine ⟨insert d (insert r A),?_,?_⟩
  · intro x j
    simp only [Finset.mem_insert] at j
    rcases j with rfl|rfl|j
    exacts [l,m,U _ j]
  intro F b v u f D Y
  rcases (H F (fun _ j => b (by simp [j])) _ _ _ D Y).eq_or_lt with h|h
  · exact .inl h
  have Z : d ∈ F := b (by simp)
  have W : r ∈ F := b (by simp)
  have V : Reach (f d) (f r) :=
    D.keep _ _ _ ((next_iff w).mpr R) (fun _ _ => ⟨Z,W⟩)
  have L := D.mono _ Z _ W w.lt
  refine .inr ⟨r,g.trans w.lt,⟨d,w⟩,w.le,m,(le_of_not_gt (w.2 h)).lt_of_ne ?_⟩
  intro e
  rw [←e] at L V
  exact JointPinsQFreeResetReduction.not_reach_of_covBy_lt w L V

include hreg in
theorem Guarded.package (G : Guarded q a) (K : Step a) (F : Finset Ω) :
    ∃ A : Finset Ω, (∀ z ∈ A, z ≤ a) ∧
      ∀ B, A ⊆ B → ∀ v u f, PosCopy v u B f → f q = q →
        ∀ d ∈ F, q < d → d ≤ a → PastStep q a d (f d) := by
  classical
  let M := F.filter fun d => q < d ∧ d ≤ a
  have j (d : {z // z ∈ M}) := (Finset.mem_filter.mp d.property).2
  choose A V J using fun d : {z // z ∈ M} =>
    G.prepare hreg K d (j d).1 (j d).2
  refine ⟨M.attach.biUnion A,?_,?_⟩
  · intro z m
    obtain ⟨d,_,b⟩ := Finset.mem_biUnion.mp m
    exact V d _ b
  intro B k v u f H Z d m l w
  let y : {z // z ∈ M} := ⟨d,Finset.mem_filter.mpr ⟨m,l,w⟩⟩
  exact J y _ (fun _ a => k (Finset.mem_biUnion.mpr ⟨y,Finset.mem_attach _ _,a⟩))
    _ _ _ H Z

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.Guarded.package
