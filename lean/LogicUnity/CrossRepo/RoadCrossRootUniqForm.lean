import LogicUnity.CrossRepo.RoadCrossRootUniqShort
/-!
# The short canonical form on the recursive class

`canonS` reads a tape with `descT` and writes `tapeS`. It decides equality of ranks as `canonF` does, and its
value is shortest among the tapes of trees with long leaves.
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
variable {P Q P' Q' : Pat}

/-- **The short canonical tape of a tape of the class.** -/
def canonS (P : Pat) : Option Pat :=
  if P = stem ++ P.drop 3 then (descT (P.drop 3)).map fun D => stem ++ tapeS D else none

theorem canonS_some : canonS P = some Q ↔
    ∃ s : Tr, ∃ D, P = stem ++ s.rows ∧ s.desc = some D ∧ Q = stem ++ tapeS D := by
  unfold canonS
  constructor
  · intro h
    split at h
    swap
    · cases h
    next c =>
    obtain ⟨D,hD,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨s,e,hs⟩ := (descT_iff _ _).mp hD
    exact ⟨s,D,e ▸ c,hs,rfl⟩
  · rintro ⟨s,D,rfl,h,rfl⟩
    have d : (stem ++ s.rows).drop 3 = s.rows := rfl
    rw [d,if_pos rfl,(descT_iff _ _).mpr ⟨s,rfl,h⟩]; rfl

/-- **It answers exactly on the class.** -/
theorem canonS_class (P : Pat) : (canonS P).isSome = true ↔ TreeIn P := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨Q,h⟩
    obtain ⟨s,D,e,h,_⟩ := canonS_some.mp h
    exact ⟨_,e,s,rfl,by rw [h]; rfl⟩
  · rintro ⟨U,rfl,s,rfl,h⟩
    obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,canonS_some.mpr ⟨s,D,rfl,h,rfl⟩⟩

/-- The value is in the class and has the rank of the argument. -/
theorem canonS_sound (h : canonS P = some Q) : TreeIn Q ∧ ∃ x, HasRankRaw P x ∧ HasRankRaw Q x := by
  obtain ⟨s,D,rfl,hs,rfl⟩ := canonS_some.mp h
  have r := s.reads hs
  obtain ⟨b,rb,_⟩ := tapeS_least r.ok (s.att hs)
  exact ⟨⟨_,rfl,b⟩,D.rank,r.block.rank,rb.block.rank⟩

/-- **Equal ranks exactly for equal values.** -/
theorem canonS_iff (h : canonS P = some Q) (h' : canonS P' = some Q') {x y : O} (hx : HasRankRaw P x)
    (hy : HasRankRaw P' y) : x = y ↔ Q = Q' := by
  constructor
  · rintro rfl
    obtain ⟨s,D,rfl,hs,rfl⟩ := canonS_some.mp h
    obtain ⟨s',D',rfl,hs',rfl⟩ := canonS_some.mp h'
    have r := s.reads hs
    have r' := s'.reads hs'
    rw [desc_rank r.ok r'.ok ((hasRankRaw_unique r.block.rank hx).trans (hasRankRaw_unique hy r'.block.rank))]
  · rintro rfl
    obtain ⟨_,z,a,b⟩ := canonS_sound h
    obtain ⟨_,z',a',b'⟩ := canonS_sound h'
    rw [hasRankRaw_unique hx a,hasRankRaw_unique b b',hasRankRaw_unique a' hy]

theorem canonS_idem (h : canonS P = some Q) : canonS Q = some Q := by
  obtain ⟨s,D,rfl,hs,rfl⟩ := canonS_some.mp h
  exact canonS_some.mpr ⟨tS D,D,rfl,tS_desc (s.reads hs).ok (s.att hs),rfl⟩

/-- **Least length**: no tree with long leaves whose tape has the rank of `P` has fewer rows. -/
theorem canonS_least (h : canonS P = some Q) {t : Tr} (ht : t.desc.isSome = true) (l : t.Long) {x : O}
    (hx : HasRankRaw P x) (hy : HasRankRaw (stem ++ t.rows) x) : Q.length ≤ (stem ++ t.rows).length := by
  obtain ⟨s,D,rfl,hs,rfl⟩ := canonS_some.mp h
  obtain ⟨E,hE⟩ := Option.isSome_iff_exists.mp ht
  have r := s.reads hs
  have r' := t.reads hE
  obtain rfl := desc_rank r'.ok r.ok ((hasRankRaw_unique r'.block.rank hy).trans (hasRankRaw_unique hx r.block.rank))
  have := (tapeS_least r.ok (s.att hs)).2.2.2.2 t l hE
  rw [List.length_append,List.length_append]; omega

/-! ## The condition on leaves -/

/-- No literal leaf or cut is shorter than the cost of what it says. -/
structure LongLits : Prop where
  leaf : ∀ n U D, leafG n U = some D → cD D ≤ U.length
  src : ∀ p : Src, p.lv4.isSome = true → cE (form p.term) ≤ (Src.im4 epsStep p).length
  cut : ∀ n X f, smallG n X = some f → nN f.1 ≤ X.length

mutual
theorem Tr.long_of (h : LongLits) : ∀ t : Tr, t.Long
  | .leaf U n => by rw [Tr.Long]; exact h.leaf n U
  | .src p => by rw [Tr.Long]; exact h.src p
  | .stub U => by rw [Tr.Long]; exact Tr.long_of h U
  | .row _ U s w => by rw [Tr.Long]; exact ⟨Tr.long_of h U,Sp.long_of h s,Wd.long_of h w⟩
  | .big _ U X s w => by rw [Tr.Long]; exact ⟨Tr.long_of h U,Tr.long_of h X,Sp.long_of h s,Wd.long_of h w⟩
theorem Sp.long_of (h : LongLits) : ∀ s : Sp, s.Long
  | .eps => by rw [Sp.Long]; trivial
  | .ins _ p q => by rw [Sp.Long]; exact ⟨Tr.long_of h p,Tr.long_of h q⟩
theorem Wd.long_of (h : LongLits) : ∀ w : Wd, w.Long
  | .one s => by rw [Wd.Long]; exact Sp.long_of h s
  | .put s X => by rw [Wd.Long]; exact ⟨Sp.long_of h s,Tr.long_of h X⟩
  | .sm s X n => by rw [Wd.Long]; exact ⟨Sp.long_of h s,h.cut n X⟩
  | .cat a b => by rw [Wd.Long]; exact ⟨Wd.long_of h a,Wd.long_of h b⟩
  | .cap s a => by rw [Wd.Long]; exact ⟨Sp.long_of h s,Wd.long_of h a⟩
  | .inn s a => by rw [Wd.Long]; exact ⟨Sp.long_of h s,Wd.long_of h a⟩
  | .ptr s a b => by rw [Wd.Long]; exact ⟨Sp.long_of h s,Wd.long_of h a,Wd.long_of h b⟩
  | .ovr s a X n => by rw [Wd.Long]; exact ⟨Sp.long_of h s,Wd.long_of h a,h.cut n X⟩
  | .nst s a b c => by rw [Wd.Long]; exact ⟨Sp.long_of h s,Wd.long_of h a,Wd.long_of h b,Wd.long_of h c⟩
  | .hi s w _ => by rw [Wd.Long]; exact ⟨Sp.long_of h s,Wd.long_of h w⟩
  | .mk s w _ _ => by rw [Wd.Long]; exact ⟨Sp.long_of h s,Wd.long_of h w⟩
end

/-- **On the whole class, if the leaves are long**: the value is a shortest tape of the class of its rank. -/
theorem canonS_all (H : LongLits) (h : canonS P = some Q) (h' : TreeIn P') {x : O} (hx : HasRankRaw P x)
    (hy : HasRankRaw P' x) : Q.length ≤ P'.length := by
  obtain ⟨U,rfl,t,rfl,ht⟩ := h'
  exact canonS_least h ht (Tr.long_of H t) hx hy

/-! ## The first suggestion is not least -/

/-- **The form that starts at `blkW w` is not shortest**: for the smallest move with an infinite sum it has
38 rows, and a tape of the class with the same rank has 20. -/
theorem start_not_least : ∃ U : Pat, TreeBase U ∧ TreeBase (blkW smallE) ∧ Reads U (pureD smallE) ∧
    Reads (blkW smallE) (pureD smallE) ∧ U.length = 20 ∧ (blkW smallE).length = 38 := by
  have g := small_good
  have f : Held smallE := ⟨⟨trivial,trivial,trivial⟩,fun h => by cases h⟩
  obtain ⟨b,r,_,l,_⟩ := tapeS_least (pureD_ok g) (D:=pureD smallE) ⟨f,trivial⟩
  exact ⟨tapeS (pureD smallE),b,(tapeW_long g f).1,r,blkW_reads g,l.trans small_cost.1,small_cost.2.1⟩

/-- For an empty sum the tape of a source can be the shorter leaf. -/
def srcX : Src := .mv (.mv (.mv .seed .seed) .seed) .seed

theorem src_short : (Src.im4 epsStep srcX).length = 95 ∧ (blkW (form srcX.term)).length = 117 ∧
    cE (form srcX.term) = 95 := by decide +kernel

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
