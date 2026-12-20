import LogicUnity.CrossRepo.StableCeilingCrossing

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

/-!
# Moving an M call past an insertion outside its read interval

If a cut p is before or after the entire copied interval [A,B),
then shifting all names at and above p conjugates the whole partial
application. The shifted copy starts at the new final address.
-/

def Outside (p : ℕ) (t : Row × ℕ) : Prop := p ≤ cutLo t ∨ cutHi t < p

theorem ap_entry_shift (u : RowAt n t) (before : p ≤ n) (side : Outside p t) (d x : ℕ) :
    apEntry (t.1.map (sh p d)) t.2 (sh p d x)=(apEntry t.1 t.2 x).map (sh p d) := by
  let f := sh p d
  have up (y : ℕ) (hi : p ≤ y) : f y=y+d := if_neg (by omega)
  have sz := u.step_fits
  have inc : StrictMono f := shift_mono p d
  have bd := cuts u
  have mem : f x ∈ t.1.map f ↔ x∈t.1 := by simp [inc.injective.eq_iff]
  have head : (t.1.map f).headD 0=f (t.1.headD 0) := by
    rw [head_getD,head_getD,map_getD _ _ (by omega)]
  unfold Outside cutLo cutHi at side
  unfold cutLo cutHi at bd
  change apEntry (t.1.map f) t.2 (f x)=(apEntry t.1 t.2 x).map f
  unfold apEntry
  rw [fromEnd_map _ _ (by omega) (by omega),head,fromEnd_map _ _ (by omega) sz,
    fromEnd_map _ _ (by omega) (by omega)]
  simp only [inc.lt_iff_lt,mem,index_map _ inc.injective]
  split_ifs <;> try rfl
  · have l : t.1.idxOf x<t.1.length-(t.2+2) := by
      have e := List.idxOf_lt_length_of_mem (show x∈t.1 by assumption)
      have q : x<fromEnd t.1 (t.2+2) := by assumption
      rw [fromEnd,List.getD_eq_getElem _ _ (by omega)] at q
      by_contra! le
      rcases le.eq_or_lt with eq|lt
      · simp only [eq,List.getElem_idxOf] at q;omega
      have w := List.pairwise_iff_getElem.mp u.increasing _ _ (by omega) e lt
      rw [List.getElem_idxOf] at w
      omega
    rw [map_getD _ _ (by omega)];rfl
  · rw [u.own,up n before,Option.map_some,up (n+x-fromEnd t.1 (t.2+2)) (by omega)]
    simp only [f,sh,Option.some.injEq]
    split_ifs <;> omega

theorem opt_shift {α β : Type} (f : α→α) (g : β→β)
    (q r : α→Option β) (xs : List α) (e : ∀ x,r (f x)=(q x).map g) :
    optMap r (xs.map f)=(optMap q xs).map (List.map g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,optMap,e,ih]
    cases q x <;> cases optMap q xs <;> rfl

theorem shifted_cuts (u : RowAt n t) (p d : ℕ) :
    cutLo (mapRow (sh p d) t) = sh p d (cutLo t) ∧
    cutHi (mapRow (sh p d) t) = sh p d (cutHi t) := by
  have sz := u.step_fits
  simp only [cutLo,cutHi,mapRow]
  exact ⟨fromEnd_map _ _ (by omega) sz,fromEnd_map _ _ (by omega) (by omega)⟩

theorem remap_shift (u : RowAt n t) (lo : 0 < cutLo t) (before : p ≤ n) (side : Outside p t)
    (d : ℕ) (s : Row × ℕ) : remap (mapRow (sh p d) t) (mapRow (sh p d) s) =
      (remap t s).map (mapRow (sh p d)) := by
  let f := sh p d
  have a : 0 < fromEnd t.1 (t.2+2) := lo
  have b : 0 < fromEnd (t.1.map f) (t.2+2) := by
    rw [fromEnd_map f _ (by omega) u.step_fits]
    exact lt_of_le_of_lt (Nat.zero_le _) (shift_mono _ _ a)
  have eq : ap (s.1.map f) (t.1.map f) t.2=(ap s.1 t.1 t.2).map (List.map f) := by
    have size := u.step_fits
    unfold ap
    rw [if_neg (by rw [List.length_map]; omega),if_neg (by omega)]
    exact opt_shift f f _ _ s.1 (ap_entry_shift u before side d)
  change (ap (s.1.map f) (t.1.map f) t.2).map (fun r => (r,s.2)) = _
  rw [eq,remap]
  cases ap s.1 t.1 t.2 <;> rfl

theorem span_copy (v : Valid (Z++[t])) (len : 2 ≤ Z.length) (lo : 0 < cutLo t) :
    copied (Z++[t]) = (optMap (remap t) (spanRows Z t)).map (Z++·) := by
  have u := rowAt_last v
  have bd := cuts u
  have fit := u.step_fits
  obtain ⟨a,b⟩ := t
  rw [copied_concat (by omega)]
  change (if a.length < b+2 ∨ cutLo (a,b)<1 then none else
    (optMap (remap (a,b)) (spanRows (Z++[(a,b)]) (a,b))).map ((Z++[(a,b)]).dropLast++·)) = _
  rw [if_neg (by change b+2≤a.length at fit;omega),span_snoc lo bd.1 bd.2,List.dropLast_concat]

theorem span_positive (cp : copied (Z++[t]) = some B) : 0 < cutLo t := by
  unfold copied at cp
  rw [List.getLast?_concat] at cp
  split at cp
  · contradiction
  · change copiedWith _ t.1 t.2 = _ at cp
    unfold copiedWith at cp
    split at cp
    · contradiction
    · rename_i h
      unfold cutLo
      omega

end LogicUnity.CrossRepo.StableCeiling

#print axioms LogicUnity.CrossRepo.StableCeiling.ap_entry_shift
#print axioms LogicUnity.CrossRepo.StableCeiling.remap_shift
#print axioms LogicUnity.CrossRepo.StableCeiling.span_copy
#print axioms LogicUnity.CrossRepo.StableCeiling.span_positive

