import LogicUnity.CrossRepo.BOPathProjectionSourceOrder
import LogicUnity.CrossRepo.RawAffineProjection

/-!
# A decreasing rank below ε₀ between failed pointer projections
-/

namespace LogicUnity.CrossRepo.BOPath.Projection
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {xs ys zs : List ℕ}

open RawNodeProjection RawPointerAccessible RawNumericLeaves
open JointPinsFullDemandReduction (allRankSup)
open Above.Words (pure_bound cap cap_lt)
variable {s t : O}
open RawAffineProjection (shadowRow shadow_valid shadow_pure shadow_length shadow_limit
  shadow_affine_M shadowFits shadowFits_iff)
open RawMinimalBadSpine (CutMove)
open RawAffineTransient (Affine)
local notation "π" => RawAffineProjection.shadow

theorem pure_free (v : Valid P) (p : Pure P) : NoDel P := by
  intro Q e c
  obtain ⟨w,k⟩ := Above.Words.descendants v p e
  have l : 2<Q.length := by
    by_contra! h
    have t := le_antisymm h w.base_len
    simp [Raw.case,t] at c
  have d := terminal_other w l (by rw [c];decide)
  rw [show skeleton Q=Q from k,c] at d
  contradiction

theorem pure_ready (v : Valid P) (p : Pure P) : Root P :=
  ⟨v,pure_stable v p,pure_free v p,pure_ranked _ v p⟩

noncomputable def pointerRank (P : Pat) := value (π P)

theorem pointer_value (v : Valid P) : HasRankRaw (π P) (pointerRank P) :=
  value_rank (pure_ranked _ (shadow_valid v) (shadow_pure v))

theorem pointer_bound (v : Valid P) : pointerRank P<ε₀ :=
  (pure_bound (shadow_valid v) (shadow_pure v) (pointer_value v)).trans_lt (cap_lt _)

theorem cut_strict (v : Valid P) (u : Valid Q) (e : CutMove (π Q) (π P)) :
    pointerRank Q<pointerRank P := by
  obtain ⟨R,⟨i,w⟩,b,y⟩ := e
  have t := pure_ready (shadow_valid v) (shadow_pure v)
  have k := t.child w
  obtain ⟨x,r⟩ := k.ranked
  have a := (t.strict_iff w (pointer_value v) r).mpr (pure_no_M t.valid (shadow_pure v))
  have h := prefix_charge k.valid k.stable k.free r (pointer_value u) b y
  exact (le_self_add.trans h).trans_lt a

def Failed (P : Pat) := Raw.case P=.M ∧ ∃ Q,M P=some Q ∧ shadowFits P Q=false

theorem Failed.moves (v : Valid P) (s : Stable P) (h : Failed P) : ¬Affine P := by
  obtain ⟨c,Q,k,t⟩ := h
  have r : rawStep P 0=some Q := by simp [rawStep,c,k]
  intro f
  have e := (shadowFits_iff v (raw_call_valid v r).base_len).mpr
    (shadow_affine_M v s c f ⟨0,r⟩)
  simp [e] at t

theorem pointer_drop (v : Valid P) (w : rawStep P i=some Q) (f : ¬Failed P) :
    pointerRank Q<pointerRank P := by
  have u := raw_call_valid v w
  cases c : Raw.case P with
  | zero => simp [rawStep,c] at w
  | limit =>
    exact cut_strict v u ⟨_,⟨_,shadow_limit v c w⟩,List.prefix_rfl,by simpa using u.base_len⟩
  | M =>
    have k := (show i=0 ∧ M P=some Q by simpa [rawStep,c] using w).2
    apply cut_strict v u
    apply (shadowFits_iff v u.base_len).mp
    cases e : shadowFits P Q
    · exact (f ⟨c,Q,k,e⟩).elim
    · rfl
  | del | successor =>
    have h := (show i=0 ∧ P.dropLast=Q by simpa [rawStep,c] using w).2
    have b : π Q <+: π P := (show Q <+: P from h ▸ List.dropLast_prefix P).map shadowRow
    have z := pure_ready (shadow_valid v) (shadow_pure v)
    have l : (π Q).length < (π P).length := by
      rw [shadow_length,shadow_length,←h,List.length_dropLast]
      have := v.base_len
      omega
    exact Order.add_one_le_iff.mp (prefix_gap z.valid z.stable z.free (pointer_value v)
      (pointer_value u) b (shadow_valid u).base_len l)

end LogicUnity.CrossRepo.BOPath.Projection

#print axioms LogicUnity.CrossRepo.BOPath.Projection.pure_free
#print axioms LogicUnity.CrossRepo.BOPath.Projection.pure_ready
#print axioms LogicUnity.CrossRepo.BOPath.Projection.pointer_value
#print axioms LogicUnity.CrossRepo.BOPath.Projection.pointer_bound
#print axioms LogicUnity.CrossRepo.BOPath.Projection.cut_strict
#print axioms LogicUnity.CrossRepo.BOPath.Projection.Failed.moves
#print axioms LogicUnity.CrossRepo.BOPath.Projection.pointer_drop
