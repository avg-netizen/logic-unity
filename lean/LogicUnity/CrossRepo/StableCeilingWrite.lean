import LogicUnity.CrossRepo.StableCeilingWitness

namespace LogicUnity.CrossRepo.StableCeiling

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open RawNumericLeaves RawStablePrefixAccess RawPersistentPrefix
open RawCompletionConfluence RawNormalizationReduction
open BOPath.Projection
open JointPinsFullDemandReduction (allRankSup)
open scoped Ordinal
open Relation
private abbrev O := Ordinal.{0}

variable {P Q R U V D : Pat} {i j m n k : ℕ} {x y a b : O}
variable {w : ℕ → Pat} {f : ℕ → O}

open RawCompletionPrefix RawCompletionNormal RawStableSweep RawStableCopy RawOrderedCopy
open RawAffineTransient RawCompletionLocality RawTransientClosure
open LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two (index_map)
variable {Z B X : Pat} {t s r : Row × ℕ} {p d h : ℕ}

open RawReplicaCompletion
variable {u v w z c l b q : ℕ} {S T : Row} {Y C A : Pat}

/-!
# A shifted partial application at an insertion inside its read interval

The old names undergo two shifts in the output. One shift occurs
in the source prefix and the other in its later image. A newly
inserted band in the prefix is copied to the new band in the image.
-/

def Writes (t : Row × ℕ) (x y : ℕ) : Prop := apEntry t.1 t.2 x = some y

theorem Writes.strict (g : Writes t u v) (k : Writes t w z) (tag : RowAt n t)
    (lt : u < w) : v < z :=
  apEntry_strict tag.increasing tag.step_pos tag.step_fits lt g k

theorem Writes.lt_iff (g : Writes t u v) (k : Writes t w z) (tag : RowAt n t) :
    v < z ↔ u < w := by
  refine ⟨fun l => ?_,g.strict k tag⟩
  rcases lt_trichotomy u w with small|eq|large
  · exact small
  · subst w
    exact (l.ne (Option.some.inj (Eq.trans (Eq.symm g) k))).elim
  exact ((k.strict g tag large).not_ge l.le).elim

theorem Writes.domain (g : Writes t u v) : u ≤ cutHi t := by
  by_contra! lt
  unfold Writes apEntry at g
  unfold cutHi at lt
  rw [if_pos lt] at g
  contradiction

theorem Writes.high (tag : RowAt n t) (a : cutLo t ≤ u) (b : u ≤ cutHi t) :
    Writes t u (n+u-cutLo t) := by
  unfold Writes
  rw [entry_affine tag.increasing tag.step_fits a b,tag.own]
  rfl

theorem Writes.at_cut (tag : RowAt n t) : Writes t (cutLo t) n := by
  simpa using high tag le_rfl (cuts tag).1.le

theorem Writes.before_cut (g : Writes t u v) (tag : RowAt n t)
    (pre : u < cutLo t) (after : cutLo t < p) (d : ℕ) :
    Writes (mapRow (sh p d) t) u (sh p d v) := by
  let f := sh p d
  have size := tag.step_fits
  have inc : StrictMono f := shift_mono .. 
  have mem : f u ∈ t.1.map f ↔ u ∈ t.1 := by simp [inc.injective.eq_iff]
  have zz : f 0 = 0 := if_pos (by omega)
  have head : (t.1.map f).headD 0 = f (t.1.headD 0) := by
    rw [head_getD,head_getD,mapped_getD _ _ zz]
  have dome := g.domain
  unfold cutLo at pre
  unfold cutHi at dome
  have q : apEntry (t.1.map f) t.2 (f u) = some (f v) := by
    unfold Writes apEntry at g
    unfold apEntry
    rw [fromEnd_map _ _ (by omega) (by omega),head,fromEnd_map _ _ (by omega) size]
    simp only [inc.lt_iff_lt,mem,index_map _ inc.injective,if_neg (not_lt.mpr dome),
      if_pos pre,mapped_getD _ _ zz] at g ⊢
    split_ifs at g ⊢ <;> simp_all only [Option.some.injEq]
  rw [show f u=u from if_pos (by change u < cutLo t at pre;omega)] at q
  exact q

theorem Writes.inside (g : Writes t u v) (tag : RowAt n t) (low : cutLo t < p)
    (high : p ≤ cutHi t) (d : ℕ) :
    Writes (mapRow (sh p d) t) (sh p d u) (sh p d (sh (n+p-cutLo t) d v)) := by
  have fit := cuts tag
  rcases lt_or_ge u (cutLo t) with small|large
  · have h := g.strict (at_cut tag) tag small
    rw [show sh p d u = u from if_pos (by omega),
      show sh (n+p-cutLo t) d v = v from if_pos (by omega)]
    exact g.before_cut tag small low d
  have dome := g.domain
  have e : v = n+u-cutLo t := Option.some.inj ((Eq.symm g).trans (Writes.high tag large dome))
  have tag' := rowAt_shift (c:=p) (d:=d) tag (by omega)
  obtain ⟨a,b⟩ := shifted_cuts tag p d
  have l : cutLo (mapRow (sh p d) t) ≤ sh p d u := a.trans_le ((shift_mono _ _).monotone large)
  have h : sh p d u ≤ cutHi (mapRow (sh p d) t) :=
    ((shift_mono _ _).monotone dome).trans_eq b.symm
  have eq : sh p d (sh (n+p-cutLo t) d v) = n+d+sh p d u-cutLo (mapRow (sh p d) t) := by
    rw [a,e]
    unfold sh
    split_ifs <;> omega
  rw [eq]
  exact Writes.high tag' l h

theorem Writes.early (g : Writes t u v) (tag : RowAt n t) (low : cutLo t < p)
    (high : p ≤ cutHi t) (before : u < p) (d : ℕ) :
    Writes (mapRow (sh p d) t) u (sh p d v) := by
  have h := g.strict (Writes.high tag low.le high) tag before
  have e := g.inside tag low high d
  rwa [show sh p d u=u from if_pos before,
    show sh (n+p-cutLo t) d v=v from if_pos h] at e

theorem Writes.fresh (tag : RowAt n t) (low : cutLo t < p) (high : p ≤ cutHi t)
    (start : p ≤ u) (bound : u < p+d) :
    Writes (mapRow (sh p d) t) u (sh p d (n+u-cutLo t)) := by
  have fit := cuts tag
  have tag' := rowAt_shift (c:=p) (d:=d) tag (by omega)
  obtain ⟨a,b⟩ := shifted_cuts tag p d
  rw [sh,if_pos low] at a
  rw [sh,if_neg (by omega)] at b
  have e := Writes.high (u:=u) tag' (by omega) (by omega)
  rw [a] at e
  rw [show sh p d (n+u-cutLo t) = n+u-cutLo t+d from if_neg (by omega),
    show n+u-cutLo t+d=n+d+u-cutLo t by omega]
  exact e

end LogicUnity.CrossRepo.StableCeiling

#print axioms LogicUnity.CrossRepo.StableCeiling.Writes.inside
#print axioms LogicUnity.CrossRepo.StableCeiling.Writes.early
#print axioms LogicUnity.CrossRepo.StableCeiling.Writes.fresh

