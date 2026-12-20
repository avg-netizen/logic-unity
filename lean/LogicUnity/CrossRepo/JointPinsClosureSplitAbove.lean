import LogicUnity.CrossRepo.JointPinsClosureSplitCopy

/-!
# Restoring a lower prefix by keeping just its first anchor

Once the original row fixes through the boundary, its high
suffix can be put after that single anchor. The image of this
shorter row still has the same first anchor. Applying the
smaller instance of restoration to its response then fixes
the whole required prefix.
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

theorem FixThrough.suffix (T : FixThrough d n x y) (e : E n x y) (j : s ≤ n)
    (g : d < x s) :
    E (n-s+1) (cons d (fun i => x (s+i))) (cons d (fun i => y (s+i))) := by
  refine unfold_E.mpr ⟨anchor_shape e.shape j le_rfl g,?_⟩
  intro G low
  have h : s+(n-s) = n := by omega
  simp only [cons,h] at low
  obtain ⟨r,H,K⟩ := T G low
  refine ⟨r,H.mono,fun _ m l => K _ m l.le,?_,?_,H.keep⟩
  · rintro (_|i) l m
    · exact K _ m le_rfl
    exact H.pin (s+i) (by omega) m
  simpa only [cons,h] using H.bound

theorem SplitCopy.above (P : SplitCopy (o) d b t a F f)
    (B : SplitCut (o) d b t) (e : E n x y) (m : On F n x y)
    (T : FixThrough d n x y) (k : b < x n) (L0 : x 0 ≤ b)
    (D : ∀ i < n, x i ≤ b → x i = y i)
    (I : ∀ c < a, SplitRestore (o) d b t c) :
    E n (restoreThrough b f ∘ x) (restoreThrough b f ∘ y) := by
  classical
  haveI : NoMaxOrder Ω := hreg.noMaxOrder
  obtain ⟨p,w⟩ := exists_covBy_of_noMaxOrder b
  obtain ⟨s,j,lo,hi⟩ := first_high e (le_of_not_gt (w.2 k))
  have h : s+(n-s) = n := by omega
  have J := T.suffix e j (B.low.trans (w.lt.trans_le (hi _ le_rfl j)))
  have W : E (n-s+1) (cons d (fun i => f (x (s+i)))) (cons d (fun i => f (y (s+i)))) := by
    have A := P.copy.keep _ _ _ J (by
      rintro (_|i) l
      · exact ⟨P.start,P.start⟩
      exact m _ (show s+i ≤ n by omega))
    refine A.congr ?_ ?_ <;> rintro (_|i) l
    exacts [P.fixed,rfl,P.fixed,rfl]
  have O := restore_order P.copy.mono P.cut P.raised
  refine unfold_E.mpr ⟨image_shape e.shape O m,?_⟩
  intro G low
  have l := k.trans_le (e.shape.le _ le_rfl)
  have x' : restoreThrough b f (x n) = f (x n) := if_neg k.not_ge
  have y' : restoreThrough b f (y n) = f (y n) := if_neg l.not_ge
  have V := P.raised.trans_lt (P.copy.mono _ P.cut _ (m _ le_rfl).2 l)
  obtain ⟨A,L,M⟩ := B.strong.2 _ B.low.le le_rfl
  let Z := insert (o) (insert d (insert b (G ∪ A)))
  have R : G ⊆ Z := fun _ j => by simp [Z,j]
  have D' : d ∈ Z := by simp [Z]
  have Z' : ∀ z ∈ Z, z < f (y n) := by
    intro z m'
    simp only [Z,Finset.mem_insert,Finset.mem_union] at m'
    rcases m' with rfl|rfl|rfl|m'|m'
    exacts [(botElem_le hreg _).trans_lt V,B.low.trans V,V,(low _ m').trans_eq y',
      (L _ m').trans_lt V]
  obtain ⟨g,H⟩ := W.respond Z (by simpa only [cons,h] using Z')
  have Q : PosCopy (f (x n)) d Z g := by
    refine ⟨H.mono,H.fix,?_,H.keep⟩
    simpa only [cons,h] using H.bound
  have fd : g d = d := H.pin 0 (Nat.zero_le _) D'
  have fb := M _ (fun _ i => by simp [Z,i]) _ _ _ Q fd.ge
  have X := P.copy.bound _ (m _ le_rfl).1
  have C' : SplitCopy (o) d b t (f (x n)) Z g :=
    ⟨Q,D',by simp [Z],by simp [Z],fd,fb,
      fun _ j => (Z' _ j).le.trans (P.dst _ (m _ le_rfl).2),
      fun _ j => (Q.bound _ j).le.trans (P.dst _ (m _ le_rfl).1)⟩
  have K := (I _ X _ _ C').restrict R
  refine ⟨restoreThrough b g,K.mono,?_,?_,?_,K.keep⟩
  · intro z i u
    change z < restoreThrough b f (x 0) at u
    rw [show restoreThrough b f (x 0) = x 0 from if_pos L0] at u
    exact if_pos (u.le.trans L0)
  · intro i k n'
    have k' := k.lt_of_ne fun l => (low _ n').ne (congrArg (restoreThrough b f ∘ y) l)
    change restoreThrough b f (y i) ∈ G at n'
    change restoreThrough b g (restoreThrough b f (y i)) = restoreThrough b f (x i)
    rcases lt_or_ge i s with r|r
    · have b' := w.le_of_lt (lo _ r)
      have v := D _ k' b'
      rw [← v,show restoreThrough b f (x i) = x i from if_pos b']
      exact if_pos b'
    have a' := w.lt.trans_le (hi _ r k)
    have b' := a'.trans_le (e.shape.le _ k)
    rw [show restoreThrough b f (y i) = f (y i) from if_neg b'.not_ge] at n' ⊢
    rw [show restoreThrough b f (x i) = f (x i) from if_neg a'.not_ge]
    have V' := P.raised.trans_lt (P.copy.mono _ P.cut _ (m _ k).2 b')
    rw [show restoreThrough b g (f (y i)) = g (f (y i)) from if_neg V'.not_ge]
    have t : s+(i-s) = i := by omega
    have p := H.pin (i-s+1) (by omega) (by simpa only [cons,t] using R n')
    simpa only [cons,t] using p
  change ∀ z ∈ G, restoreThrough b g z < restoreThrough b f (x n)
  rw [x']
  exact K.bound

end LogicUnity.CrossRepo.JointPinsClosure

#print axioms LogicUnity.CrossRepo.JointPinsClosure.FixThrough.suffix
#print axioms LogicUnity.CrossRepo.JointPinsClosure.SplitCopy.above
