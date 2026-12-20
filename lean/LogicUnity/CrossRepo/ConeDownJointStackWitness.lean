import LogicUnity.CrossRepo.ConeDownJointStackExact
import LogicUnity.CrossRepo.DotBuchholzReferenceEffective

/-!
# From a Carlson–Buchholz term to a first expansion of the original BO tape

The validated operation returns the raw call index and its literal result.
It makes the requested rank available strictly below the child. In the
other direction every live nonempty address has one cut as its rank,
bounded by an explicit level depending on its first call alone.
-/

namespace LogicUnity.CrossRepo.ConeDownJointStack
open Ordinal
open O6Gain2 (E ep plus pow big)
open ConeBuchholzNCardinal
open ConeDownUniformLower (mem_fsN_exists psiN_mono)
open scoped Ordinal Cardinal
private abbrev O := Ordinal.{0}
variable {N i j k : ℕ} {a b u v x y : O}
open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open DotBuchholzReference (level index)
open DotConeCompactRank (height fundamentalTree Bheight)
open DotConeOwnerComposition
open ConeDownCrossLevelBridge (pendingK evalM evalM_zero_level evalM_pendingK_mono)
open ConeDownOpusObstruction (Down L H)
open BOCalibrationEndpoint (fundamentalGain)
open DotBuchholzReferenceSource (Term)
open DotBuchholzReference (Cut CutLt readCut readCut_some checkCut stageBound stageBound_spec)
open BOStageMatchedRanks RawLiteralReach RawCallOrder RawRankCutCertificates
open RawBLPWellFormed RawStableFrontier

def firstCall (t : Term) : Option (ℕ × Pat) := do
  let a ← readCut t
  let m := stageBound a.val + 1
  let p ← rawStep Named.bo m
  return (m,p)

theorem first_step (m : ℕ) :
    rawStep Named.bo m = LogicUnity.TrackA.Raw.E Named.bo (m+1) := by
  simp [rawStep,Named.named_cases.1]

theorem rejected (t : Term) (h : checkCut t = false) : firstCall t = none := by
  simp [firstCall,readCut,h]

theorem stage_lt (a : Cut) : index a < fundamentalGain (stageBound a.val+1) :=
  lt_trans ((Ordinal.typein_lt_typein CutLt).2 (stageBound_spec a))
    (comparison_succ _)

theorem expand (a : Cut) :
    ∃ p, firstCall a.val = some (stageBound a.val+1,p) ∧
      rawStep Named.bo (stageBound a.val+1) = some p ∧
      HasRankRaw p (fundamentalGain (stageBound a.val+1)) ∧
      index a < fundamentalGain (stageBound a.val+1) := by
  obtain ⟨p,q,e,_,r,_⟩ := positive_child_ranks (stageBound a.val+1)
  rw [←first_step] at e
  refine ⟨p,?_,e,r,stage_lt a⟩
  simp [firstCall,readCut_some a.val a.property,e]

theorem walk_iff {p q : Pat} :
    (∃ path, walk rawStep p path = some q) ↔ Reaches p q := by
  constructor
  · rintro ⟨path,h⟩
    induction path generalizing p with
    | nil =>
      have e : p=q := Option.some.inj h
      exact e ▸ Reaches.refl p
    | cons i path ih =>
      cases e : rawStep p i with
      | none => simp [walk,e] at h
      | some p' =>
        apply (Reaches.call ⟨i,e⟩).trans
        exact ih (by simpa [walk,e] using h)
  · intro h
    induction h with
    | refl => exact ⟨[],rfl⟩
    | tail _ e ih =>
      obtain ⟨i,h⟩ := e
      obtain ⟨path,w⟩ := ih
      exact ⟨i::path,by simp [walk,h,w]⟩

theorem sound_walk {path : List ℕ} {q : Pat}
    (h : walk rawStep Named.bo path = some q) : Valid q ∧ Stable q := by
  have general {p : Pat} (r : Reaches p q) (v : Valid p) (s : Stable p) :
      Valid q ∧ Stable q := by
    induction r with
    | refl => exact ⟨v,s⟩
    | tail _ e ih =>
      obtain ⟨m,call⟩ := e
      exact ih (raw_call_valid v call) (raw_stable v s ⟨m,call⟩)
  exact general (walk_iff.mp ⟨path,h⟩) (valid_iff_syntax.mpr (by decide))
    (stable_of_local (by decide))

theorem strictly_below_first (a : Cut) :
    ∃ p path q, firstCall a.val = some (stageBound a.val+1,p) ∧
      path ≠ [] ∧ walk rawStep p path = some q ∧
      walk rawStep Named.bo ((stageBound a.val+1)::path) = some q ∧
      Valid q ∧ Stable q ∧ HasRankRaw q (index a) := by
  obtain ⟨p,h,e,r,b⟩ := expand a
  obtain ⟨q,k,t⟩ := realize_of_le_rank r b.le
  obtain ⟨path,w⟩ := walk_iff.mpr k
  have s : walk rawStep Named.bo ((stageBound a.val+1)::path) = some q := by
    simp [walk,e,w]
  refine ⟨p,path,q,h,?_,w,s,(sound_walk s).1,(sound_walk s).2,t⟩
  rintro rfl
  have eq : p=q := Option.some.inj w
  subst q
  exact b.ne (hasRankRaw_unique t r)

theorem child_bound (m : ℕ) : fundamentalGain m < L (2^(m+1)+1) := by
  rw [DotConeCompactRank.fundamentalGain_exact m]
  exact (DotConeCompactRank.mass_normal.strictMono
    (ConeUpBuchholzBound.fundamentalTree_height_lt_index_level m)).trans_eq
    (ConeDownOpusObstruction.mass_L _)

theorem walk_name {m : ℕ} {path : List ℕ} {q : Pat}
    (h : walk rawStep Named.bo (m::path) = some q) :
    ∃! a : Cut, HasRankRaw q (index a) ∧ CutLt a (level (2^(m+1)+1)) := by
  obtain ⟨p,_,e,_,r,_⟩ := positive_child_ranks m
  have w : walk rawStep p path = some q := by simpa [walk,first_step,e] using h
  obtain ⟨x,b,t⟩ := rank_below_reaches r (walk_iff.mp ⟨path,w⟩)
  have l := b.trans_lt (child_bound m)
  obtain ⟨a,eq⟩ := Ordinal.typein_surj CutLt (l.trans (ConeDownOpusObstruction.L_lt_O _))
  change index a = x at eq
  subst x
  refine ⟨a,⟨t,(Ordinal.typein_lt_typein CutLt).mp l⟩,?_⟩
  exact fun b hb => Ordinal.typein_injective CutLt (hasRankRaw_unique hb.1 t)


end LogicUnity.CrossRepo.ConeDownJointStack

#print axioms LogicUnity.CrossRepo.ConeDownJointStack.rejected
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.stage_lt
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.expand
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.walk_iff
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.sound_walk
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.strictly_below_first
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.child_bound
#print axioms LogicUnity.CrossRepo.ConeDownJointStack.walk_name

