import LogicUnity.CrossRepo.RoadCrossRootLeafRun
import LogicUnity.CrossRepo.RoadCrossRootUniqImage
import LogicUnity.CrossRepo.RoadCrossRootWqoEx

/-!
# CROSS-ROOT: a decidable covering relation on the tapes of the recursive class

`Tr.le` (`WqoSyn`) compares trees, and two trees of one tape may be incomparable. Here a tape is
compared through the canonical tree `treeW D` of its description `D` (`UniqTree`), which `descT`
(`LeafRun`) computes from the tape without a budget.

* `cov U V : Bool`. `cov_trees`: the value is the same for all trees of the two tapes.
* `cov_refl_iff`, `cov_trans`, `cov_wqo`, `cov_rank`: a quasi-order and a well-quasi-order on the
  class, monotone for the ranks. `cov_equiv`: covering in both directions is equality of ranks.
* `covT`: `cov` together with the embedding of the lists of rows: a well-partial-order on the tapes
  themselves (`covT_antisymm`).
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
variable {D E : Desc} {U V W : Pat} {x y : O}

theorem desc_reads {s : Tr} (h : s.desc = some D) : descT s.rows = some D :=
  (descT_iff s.rows D).mpr ⟨s,rfl,h⟩

theorem canon_desc (h : descT U = some D) : (treeW D).desc = some D := by
  obtain ⟨s,_,h⟩ := (descT_iff U D).mp h
  exact (canonT s h).1

/-- **The covering of tapes**: the canonical trees of the two descriptions embed. -/
def cov (U V : Pat) : Bool := match descT U, descT V with
  | some D, some E => (treeW D).le (treeW E)
  | _, _ => false

theorem cov_eq (h : descT U = some D) (k : descT V = some E) : cov U V = (treeW D).le (treeW E) := by
  unfold cov; simp only [h,k]

theorem cov_some (h : cov U V = true) : ∃ D E, descT U = some D ∧ descT V = some E ∧
    (treeW D).le (treeW E) = true := by
  unfold cov at h
  split at h
  next D E a b => exact ⟨D,E,a,b,h⟩
  next => cases h

/-- **No choice of trees**: for all described trees of the two tapes the value is that of their
descriptions. -/
theorem cov_trees {s t : Tr} (hs : s.desc = some D) (ht : t.desc = some E) :
    cov s.rows t.rows = (treeW D).le (treeW E) := cov_eq (desc_reads hs) (desc_reads ht)

theorem cov_class (h : cov U V = true) : TreeBase U ∧ TreeBase V := by
  obtain ⟨D,E,a,b,_⟩ := cov_some h
  exact ⟨(descT_class U).mp (by rw [a]; rfl),(descT_class V).mp (by rw [b]; rfl)⟩

theorem cov_refl_iff (U : Pat) : cov U U = true ↔ TreeBase U := by
  refine ⟨fun h => (cov_class h).1,fun h => ?_⟩
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp ((descT_class U).mpr h)
  rw [cov_eq hD hD]
  exact Tr.le_refl _

theorem cov_trans (h : cov U V = true) (k : cov V W = true) : cov U W = true := by
  obtain ⟨D,E,a,b,l⟩ := cov_some h
  obtain ⟨E',F,b',c,m⟩ := cov_some k
  obtain rfl := Option.some.inj (b.symm.trans b')
  rw [cov_eq a c]
  exact Tr.le_trans _ l m

/-- **A well-quasi-order on the class.** -/
theorem cov_wqo (f : ℕ → Pat) (h : ∀ n, TreeBase (f n)) : ∃ i j, i < j ∧ cov (f i) (f j) = true := by
  choose D hD using fun n => Option.isSome_iff_exists.mp ((descT_class (f n)).mpr (h n))
  obtain ⟨i,j,l,q⟩ := Tr.le_wqo fun n => treeW (D n)
  exact ⟨i,j,l,by rw [cov_eq (hD i) (hD j)]; exact q⟩

/-- **Monotone for the ranks.** -/
theorem cov_rank (h : cov U V = true) (a : HasRankRaw (stem ++ U) x) (b : HasRankRaw (stem ++ V) y) :
    x ≤ y := by
  obtain ⟨D,E,hD,hE,l⟩ := cov_some h
  rw [hasRankRaw_unique a (descT_sound hD).block.rank,hasRankRaw_unique b (descT_sound hE).block.rank]
  exact Tr.le_rank _ l (canon_desc hD) (canon_desc hE)

/-- Covering in both directions is equality of the ranks: `cov` is a partial order on the ranks of
the class. -/
theorem cov_equiv (hU : TreeBase U) (hV : TreeBase V) (a : HasRankRaw (stem ++ U) x)
    (b : HasRankRaw (stem ++ V) y) : (cov U V = true ∧ cov V U = true) ↔ x = y := by
  refine ⟨fun h => le_antisymm (cov_rank h.1 a b) (cov_rank h.2 b a),fun e => ?_⟩
  obtain ⟨D,hD⟩ := Option.isSome_iff_exists.mp ((descT_class U).mpr hU)
  obtain ⟨E,hE⟩ := Option.isSome_iff_exists.mp ((descT_class V).mpr hV)
  have q := descT_sound hD
  have r := descT_sound hE
  obtain rfl : D = E := Desc.unique q.ok r.ok (by
    rw [← hasRankRaw_unique a q.block.rank,e,hasRankRaw_unique b r.block.rank])
  rw [cov_eq hD hE,cov_eq hE hD]
  exact ⟨Tr.le_refl _,Tr.le_refl _⟩

/-- Covering is an embedding of trees between two tapes of the same ranks. -/
theorem cov_tapes (h : cov U V = true) : ∃ D E, descT U = some D ∧ descT V = some E ∧
    TapeLe (tapeW D) (tapeW E) := by
  obtain ⟨D,E,a,b,l⟩ := cov_some h
  exact ⟨D,E,a,b,treeW D,treeW E,treeW_rows D,treeW_rows E,by rw [canon_desc a]; rfl,
    by rw [canon_desc b]; rfl,l⟩

/-! ## With the rows of the tapes -/

/-- Embedding of lists: a subsequence, up to `r`. -/
def subL {α : Type} (r : α → α → Bool) : List α → List α → Bool
  | [], _ => true
  | _::_, [] => false
  | a::l, b::m => (r a b && subL r l m) || subL r (a::l) m

theorem subL_iff {α : Type} {r : α → α → Bool} : ∀ {l m : List α}, subL r l m = true ↔
    List.SublistForall₂ (fun a b => r a b = true) l m
  | [], m => ⟨fun _ => .nil,fun _ => by rw [subL]⟩
  | _::_, [] => ⟨fun h => by simp [subL] at h,fun h => by cases h⟩
  | a::l, b::m => by
    rw [subL,Bool.or_eq_true,Bool.and_eq_true,subL_iff (l:=l) (m:=m),subL_iff (l:=a::l) (m:=m)]
    constructor
    · rintro (⟨h,k⟩|h)
      · exact .cons h k
      · exact .cons_right h
    · intro h
      cases h with
      | cons h k => exact .inl ⟨h,k⟩
      | cons_right h => exact .inr h

def rowLe (a b : Row × ℕ) : Bool := subL (fun m n => decide (m ≤ n)) a.1 b.1 && decide (a.2 ≤ b.2)

/-- The rows of one tape embed in those of the other. -/
def rowsLe (U V : Pat) : Bool := subL rowLe U V

/-- **The covering with the rows.** -/
def covT (U V : Pat) : Bool := cov U V && rowsLe U V

theorem Tr.le_pre (f : ℕ → Pat) (h : ∀ n, TreeBase (f n)) :
    ∃ g : ℕ ↪o ℕ, ∀ m n, m ≤ n → cov (f (g m)) (f (g n)) = true := by
  choose D hD using fun n => Option.isSome_iff_exists.mp ((descT_class (f n)).mpr (h n))
  have w : WellQuasiOrdered fun s t : Tr => s.le t = true := Tr.le_wqo
  haveI : IsPreorder Tr fun s t => s.le t = true := inferInstance
  obtain ⟨g,hg⟩ := w.exists_monotone_subseq fun n => treeW (D n)
  exact ⟨g,fun m n l => by rw [cov_eq (hD _) (hD _)]; exact hg m n l⟩

instance subL_pre {α : Type} (r : α → α → Bool) [IsPreorder α fun a b => r a b = true] :
    IsPreorder (List α) fun l m => subL r l m = true where
  refl l := subL_iff.mpr (refl_of _ l)
  trans _ _ _ h k := subL_iff.mpr (trans_of _ (subL_iff.mp h) (subL_iff.mp k))

theorem subL_wqo {α : Type} {r : α → α → Bool} [IsPreorder α fun a b => r a b = true]
    (w : WellQuasiOrdered fun a b => r a b = true) : WellQuasiOrdered fun l m => subL r l m = true := by
  have h := Set.PartiallyWellOrderedOn.partiallyWellOrderedOn_sublistForall₂ (fun a b => r a b = true)
    (s:=Set.univ) (Set.partiallyWellOrderedOn_univ_iff.mpr w)
  intro f
  obtain ⟨i,j,l,q⟩ := h fun n => ⟨f n,fun _ _ => Set.mem_univ _⟩
  exact ⟨i,j,l,subL_iff.mpr q⟩

instance natB_pre : IsPreorder ℕ fun m n => (decide (m ≤ n)) = true where
  refl _ := by simp
  trans _ _ _ h k := by simp only [decide_eq_true_eq] at *; omega

theorem natB_wqo : WellQuasiOrdered fun m n : ℕ => (decide (m ≤ n)) = true := by
  intro f
  obtain ⟨i,j,l,q⟩ := wellQuasiOrdered_le f
  exact ⟨i,j,l,decide_eq_true q⟩

instance rowLe_pre : IsPreorder (Row × ℕ) fun a b => rowLe a b = true where
  refl a := by
    rw [rowLe,Bool.and_eq_true]
    exact ⟨refl_of (fun l m => subL (fun m n => decide (m ≤ n)) l m = true) a.1,by simp⟩
  trans a b c h k := by
    rw [rowLe,Bool.and_eq_true] at *
    exact ⟨trans_of (fun l m => subL (fun m n => decide (m ≤ n)) l m = true) h.1 k.1,
      trans_of (fun m n => (decide (m ≤ n)) = true) h.2 k.2⟩

theorem rowLe_wqo : WellQuasiOrdered fun a b : Row × ℕ => rowLe a b = true := by
  intro f
  obtain ⟨g,hg⟩ := (subL_wqo natB_wqo).exists_monotone_subseq fun n => (f n).1
  obtain ⟨i,j,l,q⟩ := natB_wqo fun n => (f (g n)).2
  exact ⟨g i,g j,g.strictMono l,Bool.and_eq_true_iff.mpr ⟨hg i j l.le,q⟩⟩

theorem covT_iff : covT U V = true ↔ cov U V = true ∧ rowsLe U V = true := Bool.and_eq_true_iff

theorem covT_refl_iff (U : Pat) : covT U U = true ↔ TreeBase U := by
  rw [covT_iff,cov_refl_iff]
  exact ⟨fun h => h.1,fun h => ⟨h,refl_of (fun l m => subL rowLe l m = true) U⟩⟩

theorem covT_trans (h : covT U V = true) (k : covT V W = true) : covT U W = true := by
  rw [covT_iff] at *
  exact ⟨cov_trans h.1 k.1,trans_of (fun l m => subL rowLe l m = true) h.2 k.2⟩

theorem covT_rank (h : covT U V = true) (a : HasRankRaw (stem ++ U) x) (b : HasRankRaw (stem ++ V) y) :
    x ≤ y := cov_rank (covT_iff.mp h).1 a b

theorem covT_wqo (f : ℕ → Pat) (h : ∀ n, TreeBase (f n)) : ∃ i j, i < j ∧ covT (f i) (f j) = true := by
  obtain ⟨g,hg⟩ := Tr.le_pre f h
  obtain ⟨i,j,l,q⟩ := (subL_wqo rowLe_wqo) fun n => f (g n)
  exact ⟨g i,g j,g.strictMono l,covT_iff.mpr ⟨hg i j l.le,q⟩⟩

theorem subL_length {α : Type} {r : α → α → Bool} : ∀ {l m : List α}, subL r l m = true →
    l.length ≤ m.length
  | [], _, _ => Nat.zero_le _
  | _::_, [], h => by simp [subL] at h
  | a::l, b::m, h => by
    rw [subL,Bool.or_eq_true,Bool.and_eq_true] at h
    rcases h with ⟨_,h⟩|h
    · exact Nat.succ_le_succ (subL_length h)
    · exact (subL_length h).trans (Nat.le_succ _)

theorem subL_antisymm {α : Type} {r : α → α → Bool} (a : ∀ x y, r x y = true → r y x = true → x = y) :
    ∀ {l m : List α}, subL r l m = true → subL r m l = true → l = m
  | [], [], _, _ => rfl
  | _::_, [], h, _ => by simp [subL] at h
  | [], _::_, _, h => by simp [subL] at h
  | x::l, y::m, h, k => by
    have p := subL_length h
    have q := subL_length k
    rw [subL,Bool.or_eq_true,Bool.and_eq_true] at h k
    rcases h with ⟨h,h'⟩|h
    · rcases k with ⟨k,k'⟩|k
      · rw [a x y h k,subL_antisymm a h' k']
      · have := subL_length k; simp only [List.length_cons] at *; omega
    · have := subL_length h; simp only [List.length_cons] at *; omega

/-- **A partial order on the tapes of the class.** -/
theorem covT_antisymm (h : covT U V = true) (k : covT V U = true) : U = V := by
  refine subL_antisymm (fun a b p q => ?_) (covT_iff.mp h).2 (covT_iff.mp k).2
  rw [rowLe,Bool.and_eq_true] at p q
  refine Prod.ext (subL_antisymm (fun m n s t => ?_) p.1 q.1) ?_
  · simp only [decide_eq_true_eq] at s t; omega
  · have s := p.2; have t := q.2; simp only [decide_eq_true_eq] at s t; omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
