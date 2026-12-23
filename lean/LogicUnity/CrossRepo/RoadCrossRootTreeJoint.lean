import LogicUnity.CrossRepo.RoadCrossRootTreeOrd
import LogicUnity.CrossRepo.RoadCrossRootMixJoint

/-!
# CROSS-ROOT: the joint translator with the recursive class

`treeC` names every tape over a described tree. `nameZ` is the joint translator with this clause.
`treeE` is a row whose base, position and letter are rows over mixed words.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Some')
variable {P U : Pat} {x : O} {fuel : ℕ} {a : CutAddr}

def TreeIn (P : Pat) : Prop := ∃ U, P = stem ++ U ∧ TreeBase U

def treeC (fuel : ℕ) (P : Pat) : Option CutAddr :=
  if P = stem ++ P.drop 3 then (treeG fuel (P.drop 3)).bind (nameC fuel) else none

theorem treeC_sound (h : treeC fuel P = some a) : ∃ x, HasRankRaw P x ∧ denotesE epsStep a x := by
  unfold treeC at h
  split at h
  next c =>
    obtain ⟨D,hD,h⟩ := Option.bind_eq_some_iff.mp h
    have r := treeG_sound hD
    refine ⟨D.rank,?_,nameC_sound r.ok h⟩
    rw [c]
    exact r.block.rank
  next => cases h

theorem treeC_settles (h : TreeIn P) : Some' fun fuel => treeC fuel P := by
  obtain ⟨U,rfl,h⟩ := h
  obtain ⟨D,r,N,f⟩ := h.found
  obtain ⟨M,b⟩ := nameC_total r.ok
  refine ⟨max N M,fun fuel hf => ?_⟩
  have d : (stem ++ U).drop 3 = U := rfl
  dsimp only
  rw [treeC,d,if_pos rfl,f fuel (by omega)]
  exact b fuel (by omega)

theorem GenIn.tree (h : GenIn P) : TreeIn P := by
  obtain ⟨U,e,h⟩ := h
  exact ⟨U,e,h.tree⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
namespace LogicUnity.CrossRepo.RoadCrossRoot.Joint
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates RawMacroLeaves
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product
open RawFrozenSuffixCopy RawIsolatedProduct
open LogicUnity.CrossRepo.RoadCrossRoot.Calc LogicUnity.CrossRepo.RoadCrossRoot.Walk
open Alexander313.Carlson (coreBound)
open scoped Ordinal
private abbrev O := Ordinal.{0}
open Trial Compose Compose.Tm OmegaLinedSeeds PointerCover.Stack Mixed.Normal
variable {P Q U D : Pat} {x y : O} {i j : CutAddr} {K K' : Pat → Prop}

open Calc.Gen (GenIn fastC fastC_sound genC genC_sound genC_settles Syn Wrd GenBase)
open Calc.Gen (TreeIn treeC treeC_sound treeC_settles)

def allZ : Clause := fun n P => (mixAll n P).orElse fun _ => treeC n P

theorem allZ_sound : SoundOn Low allZ := by
  intro P n i l h
  rcases orElse_split h with h|h
  · exact mixAll_sound l h
  · exact treeC_sound h

def WideZ (P : Pat) : Prop := WideM P ∨ TreeIn P

theorem allZ_settles : SettlesOn (fun P => Valid P ∧ Low P ∧ WideZ P) allZ := by
  rintro P ⟨v,l,h|h⟩
  · obtain ⟨N,a⟩ := mixAll_settles ⟨v,l,h⟩
    exact ⟨N,fun n hn => orElse_some' (a n hn)⟩
  · obtain ⟨N,a⟩ := treeC_settles h
    exact ⟨N,fun n hn => orElse_some (a n hn)⟩

def nameZ : ℕ → Pat → Option CutAddr := nameJ allZ

theorem nameZ_sound {f : ℕ} (l : Low P) (h : nameZ f P = some i) :
    Valid P ∧ ∃ x, HasRankRaw P x ∧ denotesE epsStep i x :=
  nameJ_sound low_closed allZ_sound l h

/-- **It names every target in the closure of the recursive class.** -/
theorem nameZ_total (h : JointInput WideZ P) (t : Target P x) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ i, nameZ fuel P = some i ∧ denotesE epsStep i x := by
  have low : Low P := ⟨x,t.2⟩
  obtain ⟨N,a⟩ := nameJ_halts low_closed allZ_sound allZ_settles (low_leaves h low) low
  refine ⟨N,fun n hn => ?_⟩
  obtain ⟨i,e⟩ := Option.isSome_iff_exists.mp (a n hn)
  obtain ⟨_,y,r,d⟩ := nameZ_sound low e
  exact ⟨i,e,hasRankRaw_unique t.2.1 r ▸ d⟩

/-- **The rest:** a valid ranked tape outside the closure has a prime part outside `WideZ` that
reaches a transient call. -/
theorem translator_restZ (v : Valid P) (r : Ranked P) (h : ¬ JointInput WideZ P) :
    ∃ Q, Part P Q ∧ Prime Q ∧ ¬ WideZ Q ∧ ∃ R, Reaches Q R ∧ Raw.case R = .M := by
  by_contra c
  refine h (joint_of_primes v r fun Q p q => ?_)
  by_contra k
  refine c ⟨Q,p,q,k,?_⟩
  by_contra m
  exact k (.inl (.inl (.inl (.inr (.inl fun R hR e => m ⟨R,hR,e⟩)))))

end LogicUnity.CrossRepo.RoadCrossRoot.Joint
