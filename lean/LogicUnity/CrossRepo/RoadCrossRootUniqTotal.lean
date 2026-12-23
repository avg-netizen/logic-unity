import LogicUnity.CrossRepo.RoadCrossRootUniqImage
import LogicUnity.CrossRepo.RoadCrossRootLeafRun

/-!
# CROSS-ROOT: a canonical form on the recursive class without a budget

`canonF : Pat → Option Pat` reads the tape with `descT` (`LeafRun`) and writes `tapeW`. It answers exactly on
the class (`canonF_class`), the value is in the class and has the same rank (`canonF_sound`), equal ranks and
equal values are the same (`canonF_iff`), and it is idempotent (`canonF_idem`). `tapeW` is not of least length:
`tapeW_long`, `seed_short`.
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
variable {P Q P' Q' U : Pat} {D : Desc} {x y : O} {w : Expr} {n : ℕ}

/-- **The canonical tape of a tape of the class.** -/
def canonF (P : Pat) : Option Pat :=
  if P = stem ++ P.drop 3 then (descT (P.drop 3)).map fun D => stem ++ tapeW D else none

theorem canonF_some : canonF P = some Q ↔
    ∃ s : Tr, ∃ D, P = stem ++ s.rows ∧ s.desc = some D ∧ Q = stem ++ tapeW D := by
  unfold canonF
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
theorem canonF_class (P : Pat) : (canonF P).isSome = true ↔ TreeIn P := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨Q,h⟩
    obtain ⟨s,D,e,h,_⟩ := canonF_some.mp h
    exact ⟨_,e,s,rfl,by rw [h]; rfl⟩
  · rintro ⟨U,rfl,s,rfl,h⟩
    obtain ⟨D,h⟩ := Option.isSome_iff_exists.mp h
    exact ⟨_,canonF_some.mpr ⟨s,D,rfl,h,rfl⟩⟩

/-- **The value is in the class, valid, and has the rank of the argument.** -/
theorem canonF_sound (h : canonF P = some Q) :
    TreeIn Q ∧ Valid Q ∧ ∃ x, HasRankRaw P x ∧ HasRankRaw Q x := by
  obtain ⟨s,D,rfl,hs,rfl⟩ := canonF_some.mp h
  have r := s.reads hs
  have t := tapeW_reads r.ok
  exact ⟨⟨_,rfl,(canonT s hs).2.2⟩,t.block.root.valid,D.rank,r.block.rank,t.block.rank⟩

theorem canonF_rank (h : canonF P = some Q) : HasRankRaw P x ↔ HasRankRaw Q x := by
  obtain ⟨_,_,z,a,b⟩ := canonF_sound h
  exact ⟨fun k => hasRankRaw_unique a k ▸ b,fun k => hasRankRaw_unique b k ▸ a⟩

/-- **Equal ranks exactly for equal values.** -/
theorem canonF_iff (h : canonF P = some Q) (h' : canonF P' = some Q') (hx : HasRankRaw P x)
    (hy : HasRankRaw P' y) : x = y ↔ Q = Q' := by
  constructor
  · rintro rfl
    obtain ⟨s,D,rfl,hs,rfl⟩ := canonF_some.mp h
    obtain ⟨t,E,rfl,ht,rfl⟩ := canonF_some.mp h'
    have a := s.reads hs
    have b := t.reads ht
    rw [Desc.unique a.ok b.ok ((hasRankRaw_unique a.block.rank hx).trans
      (hasRankRaw_unique hy b.block.rank))]
  · rintro rfl
    exact hasRankRaw_unique ((canonF_rank h).mp hx) ((canonF_rank h').mp hy)

/-- **The value is its own value.** -/
theorem canonF_idem (h : canonF P = some Q) : canonF Q = some Q := by
  obtain ⟨s,D,rfl,hs,rfl⟩ := canonF_some.mp h
  obtain ⟨a,b,_⟩ := canonT s hs
  exact canonF_some.mpr ⟨treeW D,D,by rw [b],a,rfl⟩

/-- It is the common value of `canonW` at all large budgets. -/
theorem canonF_canonW (h : canonF P = some Q) : ∃ N, ∀ n, N ≤ n → canonW n P = some Q := by
  obtain ⟨R,N,_,f⟩ := canonW_settles ((canonF_class P).mp (by rw [h]; rfl))
  obtain ⟨_,x,a,b,_⟩ := canonW_sound (f N le_rfl)
  obtain ⟨_,_,y,a',b'⟩ := canonF_sound h
  refine ⟨N,fun n hn => (f n hn).trans (congrArg some ?_)⟩
  obtain ⟨D,_,r,_,rfl⟩ := canonW_some (f N le_rfl)
  obtain ⟨s,E,rfl,k,rfl⟩ := canonF_some.mp h
  rw [show (stem ++ s.rows).drop 3 = s.rows from rfl] at r
  rw [(s.reads k).unique r]

/-! ## `tapeW` is not of least length -/

/-- A description that is one expression has a tape in the class with five rows less. -/
theorem tapeW_long (h : GoodE w) (f : Held w) : TreeBase (blkW w) ∧ Reads (blkW w) (pureD w) ∧
    (tapeW (pureD w)).length = (blkW w).length + 5 := by
  refine ⟨⟨treeE w,treeE_rows w,by rw [treeE_desc w h f]; rfl⟩,blkW_reads h,?_⟩
  change (blkWS epsStep (Product.advance atomRows) [(some w,0)]).length = _
  rw [blkWS,blkWS,show cutW (0:NONote).1 = [] from rfl]
  simp [Product.placed,product,relabel,Above.liftAt,epsStep,Product.advance,closeAt,atomRows]

/-- **The canonical tape is not a shortest tape of the class with its rank**: 10 rows after the stem against 5. -/
theorem seed_short : ∃ P Q x, TreeIn P ∧ canonF P = some Q ∧ HasRankRaw P x ∧ HasRankRaw Q x ∧
    P.length = 8 ∧ Q.length = 13 := by
  have g : GoodE .seed := ⟨trivial,trivial,trivial⟩
  obtain ⟨t,r,l⟩ := tapeW_long g trivial
  have c : canonF (stem ++ blkW .seed) = some (stem ++ tapeW (pureD .seed)) :=
    canonF_some.mpr ⟨treeE .seed,_,by rw [treeE_rows],treeE_desc _ g trivial,rfl⟩
  exact ⟨_,_,_,⟨_,rfl,t⟩,c,r.block.rank,(tapeW_reads r.ok).block.rank,rfl,by
    rw [List.length_append,l]; rfl⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
