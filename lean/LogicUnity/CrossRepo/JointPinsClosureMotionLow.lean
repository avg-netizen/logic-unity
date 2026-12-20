import LogicUnity.CrossRepo.JointPinsClosureBeforeFinite

/-!
# An additional low point can be sent arbitrarily high below q

Whenever q moves as a source inside its reach, the responses send
q cofinally below itself. In fact the same holds for points strictly
below q, even with any prescribed finite test. Otherwise the entire
lower test could be sent below a fixed earlier reach, producing an
incoming movement to q.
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

include hreg in
theorem motion_response_above (I : InputRigid (o) q) (w : q ⋖ p)
    (R : Reach q b) (M : Motion (o) a q b) (l : d < q)
    (F : Finset Ω) (L : ∀ z ∈ F, z < a) :
    ∃ f, PosCopy a (o) F f ∧ f (o) = (o) ∧ f b = q ∧
      d < f q ∧ f q < q ∧ Reach (f q) q := by
  classical
  obtain ⟨A,H,T⟩ := lower_test hreg w I l
  let B := insert (o) (insert q (insert b (F ∪ A)))
  have K : F ⊆ B := fun _ i => by simp [B,i]
  have Q : q ∈ B := by simp [B]
  have Y : b ∈ B := by simp [B]
  have s := M.1.trans M.hi
  obtain ⟨f,G⟩ := M.2.respond B (by
    intro z m
    simp only [B,Finset.mem_insert,Finset.mem_union] at m
    rcases m with rfl|rfl|rfl|m|m
    exacts [M.lo.trans s,s,M.hi,L _ m,(H _ m).trans_lt s])
  have P : PosCopy a (o) B f := ⟨G.mono,G.fix,G.bound,G.keep⟩
  have r : f b = q := G.pin 1 (by decide) Y
  have V : Reach (f q) q := by
    have W : Reach (f q) (f b) := G.keep _ _ _ R (fun _ _ => ⟨Q,Y⟩)
    rwa [r] at W
  exact ⟨f,P.restrict K,G.pin 0 (by decide) (by simp [triple,cons,B]),r,
    T _ _ _ M.2 B f G (fun _ h => by simp [B,h]) Q V,
    (G.mono _ Q _ Y M.1).trans_eq r,V⟩

include hreg in
theorem motion_cofinal (I : InputRigid (o) q) (R : Reach q b)
    (M : Motion (o) a q b) : ReachCofinal q q := by
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder q
  intro d l
  obtain ⟨f,_,_,_,k,t,V⟩ := motion_response_above hreg I w R M l ∅ (by simp)
  exact ⟨_,k,t,V⟩

include hreg in
theorem motion_low_high (I : InputRigid (o) q) (R : Reach q b)
    (M : Motion (o) a q b) (l : d < q) (L : ∀ z ∈ F, z < a) :
    ∃ r < q, ∃ f, PosCopy a (o) (insert r F) f ∧ f b = q ∧ d < f r := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder q
  obtain ⟨v,g,k,V⟩ := motion_cofinal hreg I R M d l
  have nz := (botElem_le hreg _).trans_lt g
  by_contra! J
  refine I p v ⟨k,unfold_E.mpr ⟨trip_shape nz k.le w.lt,?_⟩⟩
  intro A low
  have m (z) (h : z ∈ A) := w.le_of_lt (low _ h)
  let B := insert d (A.filter (· < q))
  have P : B.Nonempty := Finset.insert_nonempty _ _
  let r := B.max' P
  have t : r < q := (Finset.mem_insert.mp (B.max'_mem P)).elim
    (fun e => e.trans_lt l) (fun h => (Finset.mem_filter.mp h).2)
  let U := insert r (A ∪ F)
  have Y : A ⊆ U := fun _ h => by simp [U,h]
  have Z : insert r F ⊆ U := Finset.insert_subset_insert r Finset.subset_union_right
  have X : r ∈ U := Finset.mem_insert_self _ _
  obtain ⟨f,H,O,E',u,h,_⟩ := motion_response_above hreg I w R M k U (by
    intro z m'
    simp only [U,Finset.mem_insert,Finset.mem_union] at m'
    rcases m' with rfl|m'|m'
    exacts [t.trans (M.1.trans M.hi),(m _ m').trans_lt (M.1.trans M.hi),L _ m'])
  have j := J r t f (H.restrict Z) E'
  have D (z) (e : z ∈ A) (s : z < q) : f z < v := by
    have a : z ≤ r := B.le_max' _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨e,s⟩))
    exact a.eq_or_lt.elim (fun d => (congrArg f d).trans_lt (j.trans_lt g))
      (fun d => (H.mono _ (Y e) _ X d).trans (j.trans_lt g))
  have T : OrderOn A (Function.update f q v) := by
    intro z i y j b
    rw [Function.update_of_ne (b.trans_le (m _ j)).ne]
    rcases (m _ j).eq_or_lt with rfl|s
    · rw [Function.update_self]
      exact D _ i b
    rw [Function.update_of_ne s.ne]
    exact H.mono _ (Y i) _ (Y j) b
  refine ⟨Function.update f q v,T,fun z _ t => (no_bottom hreg z t).elim,?_,?_,?_⟩
  · intro i j m
    interval_cases i
    · exact (Function.update_of_ne M.lo.ne _ _).trans O
    · exact Function.update_self ..
    exact (lt_irrefl p (low _ m)).elim
  · intro z l
    change Function.update f q v z < p
    rcases (m _ l).eq_or_lt with rfl|d
    · rw [Function.update_self]
      exact k.trans w.lt
    rw [Function.update_of_ne d.ne]
    exact (D _ l d).trans (k.trans w.lt)
  intro n x y e b'
  have R' : Reach (Function.update f q v q) (f q) := by
    rw [Function.update_self]
    exact V.lower u.le h.le
  apply (top_iff T m b' R').mp
  rw [Function.update_idem,Function.update_eq_self]
  exact (H.restrict Y).keep _ _ _ e b'

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.motion_low_high
