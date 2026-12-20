import LogicUnity.CrossRepo.JointPinsClosureCofinal

/-!
# Chains with decreasing roofs

If the same motion appears cofinally often below stage one, use
a fresh copy of the motion above any previously constructed finite
chain. The stage-one motion then moves the whole configuration
down by one step. Both the points and the roofs decrease, and
separate positive tests can bound them from below.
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


variable {r v : Ω} {F : Finset Ω} {f : Ω → Ω}

inductive RoofChain (v l h : Ω) : Ω → ℕ → Ω → Prop where
  | base {a p : Ω} (k : l < p) (u : p < a) : RoofChain v l h a 0 p
  | step {n : ℕ} {a b p q : Ω} (k : h < b) (u : b < a)
      (M : Motion v b p q) (Y : RoofChain v l h b n p) :
      RoofChain v l h a (n+1) q

theorem RoofChain.bounds (H : RoofChain v d t a n p) : d < p ∧ p < a := by
  induction H with
  | base l k => exact ⟨l,k⟩
  | step _ g M _ h => exact ⟨h.1.trans M.1,M.hi.trans g⟩

theorem RoofChain.lower (H : RoofChain v d t a n p)
    (zv : b ≤ v) (l : q ≤ d) (u : r ≤ t) : RoofChain b q r a n p := by
  induction H with
  | base j k => exact .base (l.trans_lt j) k
  | step h g M _ J => exact .step (u.trans_lt h) g ⟨M.1,E_lower_param zv M.2⟩ J

theorem RoofChain.remember (H : RoofChain v d t a n p) :
    ∃ F : Finset Ω, p ∈ F ∧ (∀ r ∈ F, r < a) ∧
      ∀ (b c : Ω) (f : Ω → Ω), PosCopy b c F f → RoofChain (f v) (f d) (f t) b n (f p) := by
  classical
  induction H with
  | @base a p l u =>
    refine ⟨{d,p},by simp,?_,fun b c f H =>
      .base (H.mono _ (by simp) _ (by simp) l) (H.bound _ (by simp))⟩
    intro z m
    rcases Finset.mem_insert.mp m with rfl|k
    · exact l.trans u
    exact (Finset.mem_singleton.mp k).trans_lt u
  | @step n a b p q k l M Y ih =>
    obtain ⟨A,P,V,J⟩ := ih
    let F := insert v (insert t (insert b (insert q A)))
    have B : A ⊆ F := fun _ m => by simp [F,m]
    have Z : v ∈ F := by simp [F]
    have T : t ∈ F := by simp [F]
    have U : b ∈ F := by simp [F]
    have Q : q ∈ F := by simp [F]
    refine ⟨F,Q,?_,?_⟩
    · intro z m
      simp only [F,Finset.mem_insert] at m
      rcases m with rfl|rfl|rfl|rfl|m
      exacts [M.lo.trans (Y.bounds.2.trans l),k.trans l,l,M.hi.trans l,(V _ m).trans l]
    intro h c f G
    have D := G.restrict B
    have W : PosCopy (f b) c A f :=
      ⟨D.mono,D.fix,fun _ m => G.mono _ (B m) _ U (V _ m),D.keep⟩
    exact .step (G.mono _ T _ U k) (G.bound _ U) (M.map G Z (B P) Q U) (J _ _ _ W)

theorem RoofChain.restrict (H : RoofChain v d t a n p) :
    ∃ r < a, ∀ b, r < b → RoofChain v d t b n p := by
  classical
  obtain ⟨A,P,V,J⟩ := H.remember
  have N : A.Nonempty := ⟨p,P⟩
  refine ⟨A.max' N,V _ (A.max'_mem N),fun b g => J _ v id ?_⟩
  exact ⟨fun _ _ _ _ l => l,fun _ _ _ => rfl,
    fun z m => (A.le_max' _ m).trans_lt g,fun _ _ _ e _ => e⟩

def OftenMoves (v a p q : Ω) := ∀ r < a, ∃ b < a, r < b ∧ Motion v b p q

theorem high_chain (M : Motion (o) S p q) (D : OftenMoves (o) S p q)
    (l : d < p) (P : PinnedBelowBelow S d) (T : PinnedBelowBelow S t) (n : ℕ) :
    RoofChain (o) d t S n p := by
  classical
  induction n with
  | zero => exact .base l (M.1.trans M.hi)
  | succ n ih =>
    obtain ⟨r,h,K⟩ := ih.restrict
    obtain ⟨G,m,z,Y⟩ := pin_test (d:=(o)) T
    obtain ⟨b,k,u,N⟩ := D _ (max_lt h (z _ m))
    obtain ⟨r',t'⟩ := max_lt_iff.mp u
    have H : RoofChain (o) d t S (n+1) q := .step t' k N (K _ r')
    obtain ⟨A,Q,B,W⟩ := H.remember
    obtain ⟨F,_,y,V⟩ := pin_test (d:=(o)) P
    let Z := A ∪ F ∪ G
    have g : A ⊆ Z := fun _ m => by simp [Z,m]
    have e : F ⊆ Z := fun _ m => by simp [Z,m]
    have j : G ⊆ Z := fun _ m => by simp [Z,m]
    obtain ⟨f,J,fo,fq⟩ := M.copy hreg (F:=Z) (by
      intro v m
      simp only [Z,Finset.mem_union] at m
      rcases m with (m|m)|m
      exacts [B _ m,y _ m,z _ m])
    have out := W _ _ _ (J.restrict g)
    rw [fo,fq] at out
    exact out.lower le_rfl (V _ e _ J) (Y _ j _ J)

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.RoofChain.remember
#print axioms LogicUnity.CrossRepo.JointPinsClosure.high_chain
