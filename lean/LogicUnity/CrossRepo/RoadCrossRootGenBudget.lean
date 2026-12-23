import LogicUnity.CrossRepo.RoadCrossRootGenSyn

/-!
# CROSS-ROOT: a larger leaf budget keeps every reading

* `firstOk_mono`, `dloop_mono`, `digitsOf_mono`, `pathLeaf_mono`: the readers of path leaves
  return the same result with every larger budget.
* `expo_mono`, `leafG_mono`, `smallG_mono`: so do the leaf readers of the general closings.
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
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (pathLeaf readName expo cutAt selfAlt nextAlt pureAlt)
variable {f f' b b' k m n : ℕ} {U : Pat}

theorem firstOk_mono {p : ℕ → Bool} {r : ℕ} : ∀ {f f' m : ℕ}, f ≤ f' → firstOk p f m = some r →
    firstOk p f' m = some r
  | 0, _, _, _, h => by cases h
  | f+1, f', m, l, h => by
    obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f' ≠ 0)
    rw [firstOk] at h ⊢
    split_ifs at h ⊢
    · exact h
    · exact firstOk_mono (by omega) h

theorem dstep_mono {lt : List Step → Bool} {s : DState} {r} (l : b ≤ b')
    (h : dstep lt b s = some r) : dstep lt b' s = some r := by
  unfold dstep at h ⊢
  split at h
  next c => rw [if_pos c]; exact h
  next c =>
    rw [if_neg c]
    split at h
    next m e => exact h
    next e =>
      split at h
      next c => rw [if_pos c]; exact h
      next c =>
        rw [if_neg c]
        split at h
        next c =>
          rw [if_pos c]
          obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
          rw [firstOk_mono l hj]; rfl
        next c =>
          rw [if_neg c]
          obtain ⟨j,hj,rfl⟩ := Option.map_eq_some_iff.mp h
          rw [firstOk_mono l hj]; rfl

theorem dloop_mono {lt : List Step → Bool} {r} (l : b ≤ b') : ∀ {f f' : ℕ} {s : DState},
    f ≤ f' → dloop lt b f s = some r → dloop lt b' f' s = some r
  | 0, _, _, _, h => by cases h
  | f+1, f', s, m, h => by
    obtain ⟨g,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : f' ≠ 0)
    rw [dloop] at h ⊢
    obtain ⟨t,ht,h⟩ := Option.bind_eq_some_iff.mp h
    rw [dstep_mono l ht,Option.bind_some]
    cases t with
    | inl t => exact dloop_mono l (by omega) h
    | inr t => exact h

theorem pathLeaf_mono {A : Tm} (l : n ≤ m) (h : pathLeaf epsStep n U = some A) :
    pathLeaf epsStep m U = some A := by
  unfold Tm.pathLeaf at h ⊢
  split at h
  next c =>
    rw [if_pos c]
    obtain ⟨i,hi,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ms,hm,rfl⟩ := Option.map_eq_some_iff.mp hi
    rw [endpointE,navT_mono l hm,Option.map_some,Option.bind_some]
    unfold Tm.readName at h ⊢
    obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp h
    have q : digitsOf epsStep _ m _ = some r := dloop_mono l l hr
    rw [q]; exact h
  next => cases h

/-! ## The parser -/

theorem isOr {ι : Type} {a a' : Option ι} {b b' : Unit → Option ι}
    (h : (a.orElse b).isSome = true) (p : a.isSome = true → a'.isSome = true)
    (q : (b ()).isSome = true → (b' ()).isSome = true) : (a'.orElse b').isSome = true := by
  cases a with
  | some x =>
    obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp (p rfl)
    rw [hy]; rfl
  | none =>
    cases a' with
    | some y => rfl
    | none => exact q h

theorem isIf {ι : Type} {c : Prop} [Decidable c] {a a' : Option ι}
    (h : (if c then a else none).isSome = true) (p : a.isSome = true → a'.isSome = true) :
    (if c then a' else none).isSome = true := by
  split_ifs at h ⊢
  · exact p h
  · exact h

/-- Whatever `r` reads, `r'` reads with the same result. -/
def Below (r r' : Pat → Option Tm) : Prop := ∀ U A, r U = some A → r' U = some A

theorem below_map {ι : Type} {r r' : Pat → Option Tm} (h : Below r r') (q : Tm → ι)
    (e : ((r U).map q).isSome = true) : ((r' U).map q).isSome = true := by
  rw [Option.isSome_map] at e ⊢
  obtain ⟨A,hA⟩ := Option.isSome_iff_exists.mp e
  rw [h _ _ hA]; rfl

theorem below_bind {ι : Type} {r r' : Pat → Option Tm} (h : Below r r')
    {q q' : Tm → Option ι} (t : ∀ A, (q A).isSome = true → (q' A).isSome = true)
    (e : ((r U).bind q).isSome = true) : ((r' U).bind q').isSome = true := by
  obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp e
  obtain ⟨A,hA,hx⟩ := Option.bind_eq_some_iff.mp hx
  rw [h _ _ hA,Option.bind_some]
  exact t A (by rw [hx]; rfl)

theorem cutAt_below {r r' : Pat → Option Tm} (h : Below r r') (i : ℕ)
    (e : (cutAt r U i).isSome = true) : (cutAt r' U i).isSome = true := by
  unfold Tm.cutAt at e ⊢
  exact isIf e fun e => isOr e
    (fun e => isOr e (fun e => isIf e (below_bind h fun A => below_map h _))
      (fun e => isIf e (below_bind h fun A => below_map h _)))
    (fun e => isIf e (below_bind h fun A => below_bind h fun _ e => e))

theorem firstSome_below {α : Type} {p q : ℕ → Option α}
    (h : ∀ i, (p i).isSome = true → (q i).isSome = true) :
    ∀ n, (firstSome p n).isSome = true → (firstSome q n).isSome = true
  | 0, e => e
  | n+1, e => isOr (b:=fun _ => p n) (b':=fun _ => q n) e (firstSome_below h n) (h n)

theorem expo_mono (l : n ≤ m) : ∀ k, Below (expo (pathLeaf epsStep n) k)
    (expo (pathLeaf epsStep m) k)
  | 0, _, _, h => by cases h
  | k+1, U, A, h => by
    have ih := expo_mono l k
    have s : (expo (pathLeaf epsStep m) (k+1) U).isSome = true := by
      have e : (expo (pathLeaf epsStep n) (k+1) U).isSome = true := by rw [h]; rfl
      unfold Tm.expo at e ⊢
      by_cases c1 : U = []
      · rw [if_pos c1]; rfl
      rw [if_neg c1] at e ⊢
      by_cases c2 : U = rootZero
      · rw [if_pos c2]; rfl
      rw [if_neg c2] at e ⊢
      exact isOr e (fun e => isOr e (fun e => isOr e (fun e => isOr e id
        (fun e => isIf e (below_map ih _))) (fun e => isIf e (below_map ih _)))
        (firstSome_below (fun i => cutAt_below ih i) _))
        (fun e => by
          obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp e
          show (pathLeaf epsStep m U).isSome = true
          rw [pathLeaf_mono l hB]; rfl)
    obtain ⟨B,hB⟩ := Option.isSome_iff_exists.mp s
    have rA := Tm.expo_reads (fun h => Tm.pathLeaf_sound epsilon_jump n h) _ h
    have rB := Tm.expo_reads (fun h => Tm.pathLeaf_sound epsilon_jump m h) _ hB
    rw [hB,Tm.val_inj rB.1 rA.1 (rB.unique rA.2)]

theorem smallG_mono {t : NONote} (l : n ≤ m) (h : smallG n U = some t) : smallG m U = some t := by
  obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp h
  rw [smallG,expo_mono l _ _ _ hA]; exact h

theorem leafG_mono {D : Desc} (l : n ≤ m) (h : leafG n U = some D) : leafG m U = some D := by
  unfold leafG at h ⊢
  cases e : describe (epsStep 5) (stem ++ U) with
  | some w => rw [e] at h; exact h
  | none =>
    rw [e] at h
    obtain ⟨A,hA,h⟩ := Option.bind_eq_some_iff.mp (show (Tm.expo
      (pathLeaf epsStep n) (U.length+1) U).bind _ = some D from h)
    show (Tm.expo (pathLeaf epsStep m) (U.length+1) U).bind _ = some D
    rw [expo_mono l _ _ _ hA]; exact h

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
