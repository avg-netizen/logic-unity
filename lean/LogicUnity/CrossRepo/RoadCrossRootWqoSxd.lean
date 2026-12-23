import LogicUnity.CrossRepo.RoadCrossRootWqoAsk
import LogicUnity.CrossRepo.RoadCrossRootFastAll
/-!
# CROSS-ROOT: products of small blocks and letters, with a table by position

`sxF` tries every cut of a placed block again at every cut. `sxL S X` is the list of its answers for the ends of `X`, one for each
position, from the last position to the first; each entry uses the entries behind it.
* **`sxL_spec`**: the entries are those of `sx`, for every test `S`. `sxD_eq`: `sxD S X = sx S X`.
* **`letE_eq`**: `letE g = letG g`: the readings of placed blocks with one such list for each block.
* `pcs X`: the pieces on which `S` is used; `sx_congr`, `clM_congr`, `letG_congr`: only these answers matter. `pcs_in`: they stand in `X`.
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
variable {U V X Y Z T : Pat} {i j n m t : ℕ} {c d : Cnf} {f : NONote} {S S' : Pat → Option NONote} {g : Rdr}

/-! ## Ends of a block -/

/-- The rows from `i` on, as a block. -/
def endP (X : Pat) (i : ℕ) : Pat := unlift i (X.drop i)
/-- The start, or a cut. -/
def CutPos (X : Pat) (i : ℕ) : Prop := i = 0 ∨ BCut X i
instance (X : Pat) (i : ℕ) : Decidable (CutPos X i) := inferInstanceAs (Decidable (_ ∨ _))

theorem endP_len (X : Pat) (i : ℕ) : (endP X i).length = X.length-i := by rw [endP,unlift,List.length_map,List.length_drop]
theorem endP_zero (X : Pat) : endP X 0 = X := by
  rw [endP,List.drop_zero,unlift]
  conv_rhs => rw [← List.map_id X]
  refine List.map_congr_left fun r _ => ?_
  have e : (fun x : ℕ => if x < 4 then x else x-0) = id := by funext x; simp
  rw [e]; simp [mapRow]

theorem mem_endP {r : Row × ℕ} (h : r ∈ (endP X i).drop m) : ∃ r' ∈ X.drop (i+m), r = mapRow (fun x => if x < 4 then x else x-i) r' := by
  rw [endP,unlift,← List.map_drop,List.drop_drop] at h
  obtain ⟨r',a,b⟩ := List.mem_map.mp h
  exact ⟨r',a,b.symm⟩

theorem CutPos.low (h : CutPos X i) : ∀ r ∈ X.drop i, ∀ x ∈ r.1, x ≤ 3 ∨ 4+i ≤ x := by
  rcases h with rfl|h
  · intro _ _ x _; omega
  · exact h.2

/-- A cut of an end is a cut. -/
theorem CutPos.cut (h : CutPos X i) (h' : BCut (endP X i) m) : BCut X (i+m) := by
  have l := h'.1
  rw [endP_len] at l
  refine ⟨by omega,fun r hr x hx => ?_⟩
  have hr' : r ∈ X.drop i := by rw [← List.drop_drop] at hr; exact List.mem_of_mem_drop hr
  have a := h.low r hr' x hx
  have b := h'.2 (mapRow (fun x => if x < 4 then x else x-i) r) (by
    rw [endP,unlift,← List.map_drop,List.drop_drop]; exact List.mem_map_of_mem hr) (if x < 4 then x else x-i)
    (List.mem_map_of_mem (f:=fun x => if x < 4 then x else x-i) hx)
  split_ifs at b <;> omega

theorem CutPos.end_end (h : CutPos X i) (h' : BCut (endP X i) m) : endP (endP X i) m = endP X (i+m) := by
  have q := (h.cut h').2
  unfold endP
  unfold unlift
  rw [← List.map_drop,List.drop_drop,List.map_map]
  refine List.map_congr_left fun r hr => ?_
  simp only [Function.comp_apply,mapRow,List.map_map]
  refine Prod.ext (List.map_congr_left fun x hx => ?_) rfl
  have := q r hr x hx
  simp only [Function.comp_apply]
  split_ifs <;> omega

/-! ## The recursion of `sx` -/

theorem sxF_fuel : ∀ (n n' : ℕ) (Z : Pat), Z.length < n → Z.length < n' → sxF S n Z = sxF S n' Z
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | _+1, 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | n+1, n'+1, Z, h, h' => by
    rw [sxF,sxF]
    congr 1
    funext _
    refine findSome_eq fun i _ => ?_
    split
    next q =>
      congr 1
      funext f
      have := q.1
      rw [sxF_fuel n n' _ (by rw [unlift,List.length_map,List.length_drop]; omega) (by rw [unlift,List.length_map,List.length_drop]; omega)]
    next => rfl

/-- One entry of the table: `v m` is the answer for the end after `m` rows. -/
def sxB (S : Pat → Option NONote) (Z : Pat) (v : ℕ → Option NONote) : Option NONote :=
  (nzS S Z).orElse fun _ => (List.range Z.length).findSome? fun m => if BCut Z m then (nzS S (Z.take m)).bind fun f => (v m).map fun h => f+h else none

theorem sxB_congr {v v' : ℕ → Option NONote} (h : ∀ m, BCut Z m → v m = v' m) : sxB S Z v = sxB S Z v' := by
  unfold sxB
  congr 1
  funext _
  refine findSome_eq fun m _ => ?_
  split
  next q => rw [h m q]
  next => rfl

theorem sx_body (Z : Pat) : sx S Z = sxB S Z fun m => sx S (endP Z m) := by
  unfold sx
  rw [sxF]
  unfold sxB
  congr 1
  funext _
  refine findSome_eq fun m _ => ?_
  split
  next q =>
    have := q.1
    have l := endP_len Z m
    congr 1
    funext f
    rw [show unlift m (Z.drop m) = endP Z m from rfl,sxF_fuel Z.length ((endP Z m).length+1) _ (by omega) (by omega)]
  next => rfl

/-! ## The table by position -/

/-- The answers for the last `t` positions of `X`; positions that are no cuts get no answer. -/
def sxL (S : Pat → Option NONote) (X : Pat) : ℕ → List (Option NONote)
  | 0 => []
  | t+1 =>
    let vs := sxL S X t
    let i := X.length-(t+1)
    (if CutPos X i then sxB S (endP X i) fun m => vs.getD (m-1) none else none) :: vs

theorem sxL_spec : ∀ t, t ≤ X.length → ∀ i, X.length ≤ i+t → i < X.length → CutPos X i → (sxL S X t).getD (i+t-X.length) none = sx S (endP X i)
  | 0, _, i, h, h', _ => by omega
  | t+1, l, i, h, h', p => by
    rw [sxL]
    rcases Nat.lt_or_ge (X.length) (i+(t+1)) with q|q
    · rw [show i+(t+1)-X.length = (i+t-X.length)+1 by omega,List.getD_cons_succ]
      exact sxL_spec t (by omega) i (by omega) h' p
    · obtain rfl : i = X.length-(t+1) := by omega
      rw [show X.length-(t+1)+(t+1)-X.length = 0 by omega,List.getD_cons_zero,if_pos p,sx_body]
      refine sxB_congr fun m hm => ?_
      have a := hm.1
      rw [endP_len] at a
      rw [p.end_end hm,← sxL_spec t (by omega) (X.length-(t+1)+m) (by omega) (by omega) (.inr (p.cut hm))]
      congr 1; omega

/-- The exponent of a product of small blocks, with the table. -/
def sxD (S : Pat → Option NONote) (X : Pat) : Option NONote := if X = [] then nzS S [] else (sxL S X X.length).getD 0 none
/-- **The table gives the answers of `sx`**, for every test `S`. -/
theorem sxD_eq (S : Pat → Option NONote) (X : Pat) : sxD S X = sx S X := by
  unfold sxD
  split
  next h => subst h; rw [sx_body]; cases h : nzS S [] <;> simp [sxB,h]
  next h =>
    have p := List.length_pos_iff.mpr h
    have := sxL_spec (S:=S) X.length le_rfl 0 (by omega) p (.inl rfl)
    rwa [endP_zero,Nat.zero_add,Nat.sub_self] at this

/-! ## The readings of a placed block -/

/-- `clM` with a given exponent `v` of `X`. -/
def clE (v : Unit → Option NONote) (X : Pat) (c : Cnf) : Option Cnf :=
  if c.isEmpty = true ∨ X = [] then none else
  if X = capsP X.length then some ((fun c => cnfMulPow c nOne)^[X.length] c) else (v ()).map (cnfMulPow c)

theorem clE_eq {v : Unit → Option NONote} (h : X ≠ [] → v () = sx S X) : clE v X c = clM S X c := by
  unfold clE clM
  split
  · rfl
  next q => rw [h (not_or.mp q).2]

/-- `digG` with one table for the block. -/
def digE (g : Rdr) (X : Pat) : Option Cnf :=
  let vs : Thunk (List (Option NONote)) := Thunk.mk fun _ => sxL g.sm X X.length
  (clE (fun _ => vs.get.getD 0 none) X [(none,0)]).orElse fun _ => (List.range (X.length+1)).findSome? fun i =>
    ((g.tp (X.take i)).bind asExpr).bind fun w => if i = X.length then some [(some w,0)] else
      if BCut X i then clE (fun _ => vs.get.getD i none) (endP X i) [(some w,0)] else none

def letE (g : Rdr) : Lam := ⟨digE g,fun X c => clE (fun _ => sxD g.sm X) X c⟩

theorem digE_eq (g : Rdr) (X : Pat) : digE g X = digG g X := by
  have key : ∀ i, i < X.length → CutPos X i → (sxL g.sm X X.length).getD i none = sx g.sm (endP X i) := fun i l p => by
    have := sxL_spec (S:=g.sm) X.length le_rfl i (by omega) l p
    rwa [Nat.add_sub_cancel] at this
  unfold digE digG
  dsimp only
  rw [clE_eq (S:=g.sm) fun h => by
    have := key 0 (List.length_pos_iff.mpr h) (.inl rfl)
    rw [endP_zero] at this; exact this]
  congr 1
  funext _
  refine findSome_eq fun i _ => ?_
  congr 1
  funext w
  split
  · rfl
  split
  next q => exact clE_eq fun _ => key i q.1.2 (.inr q)
  next => rfl

/-- **One table for each placed block**, with the same readings. -/
theorem letE_eq (g : Rdr) : letE g = letG g := by
  unfold letE letG
  congr 1
  · exact funext (digE_eq g)
  · funext X c; exact clE_eq fun _ => sxD_eq _ _

/-! ## The pieces on which the test is used -/

/-- The pieces of a block between its cuts. -/
def pcs (X : Pat) : List Pat := if X = capsP X.length then [] else
  ((List.range X.length).filter fun i => decide (CutPos X i)).flatMap fun i =>
    let Z := endP X i
    Z :: ((List.range Z.length).filter fun m => decide (BCut Z m)).map fun m => Z.take m

theorem pcs_end (h : X ≠ capsP X.length) (l : i < X.length) (p : CutPos X i) : endP X i ∈ pcs X ∧ ∀ m, BCut (endP X i) m → (endP X i).take m ∈ pcs X := by
  unfold pcs
  rw [if_neg h]
  have m0 : i ∈ (List.range X.length).filter fun i => decide (CutPos X i) := List.mem_filter.mpr ⟨List.mem_range.mpr l,decide_eq_true p⟩
  exact ⟨List.mem_flatMap.mpr ⟨i,m0,List.mem_cons_self⟩,fun m q => List.mem_flatMap.mpr ⟨i,m0,List.mem_cons_of_mem _
    (List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨List.mem_range.mpr q.1.2,decide_eq_true q⟩,rfl⟩)⟩⟩

theorem sxB_congrS {v : ℕ → Option NONote} (h : S Z = S' Z) (h' : ∀ m, BCut Z m → S (Z.take m) = S' (Z.take m)) : sxB S Z v = sxB S' Z v := by
  unfold sxB nzS
  rw [h]
  congr 1
  funext _
  refine findSome_eq fun m _ => ?_
  split
  next q => rw [h' m q]
  next => rfl

theorem sx_congr (h : X ≠ capsP X.length) (a : ∀ Z ∈ pcs X, S Z = S' Z) : ∀ (n i : ℕ), X.length ≤ i+n → i < X.length → CutPos X i →
    sx S (endP X i) = sx S' (endP X i)
  | 0, i, l, l', _ => by omega
  | n+1, i, l, l', p => by
    obtain ⟨q,q'⟩ := pcs_end h l' p
    rw [sx_body,sx_body (S:=S'),sxB_congrS (a _ q) fun m hm => a _ (q' m hm)]
    refine sxB_congr fun m hm => ?_
    have := hm.1
    rw [endP_len] at this
    rw [p.end_end hm]
    exact sx_congr h a n (i+m) (by omega) (by omega) (.inr (p.cut hm))

theorem clM_congr (a : ∀ Z ∈ pcs X, S Z = S' Z) : clM S X c = clM S' X c := by
  unfold clM
  split
  · rfl
  next q =>
  split
  · rfl
  next h =>
    have := sx_congr h a X.length 0 (by omega) (List.length_pos_iff.mpr (not_or.mp q).2) (.inl rfl)
    rw [endP_zero] at this
    rw [this]

theorem caps_dig (h : X = capsP X.length) (ne : X ≠ []) : ∃ y, clM S X [(none,0)] = some y :=
  ⟨_,by rw [clM,if_neg (not_or.mpr ⟨by simp,ne⟩),if_pos h]⟩

/-- Only the answers on the pieces matter for a placed block. -/
theorem letG_congr {t : Pat → Option Desc} (a : ∀ Z ∈ pcs X, S Z = S' Z) : (letG ⟨S,t⟩).dig X = (letG ⟨S',t⟩).dig X ∧ (letG ⟨S,t⟩).cls X = (letG ⟨S',t⟩).cls X := by
  refine ⟨?_,funext fun c => clM_congr a⟩
  change digG _ X = digG _ X
  unfold digG
  dsimp only
  rw [clM_congr a]
  by_cases h : X = capsP X.length
  · by_cases ne : X = []
    · subst ne; rfl
    · obtain ⟨y,e⟩ := caps_dig (S:=S') h ne; rw [e]; rfl
  · congr 1
    funext _
    refine findSome_eq fun i _ => ?_
    congr 1
    funext w
    split
    · rfl
    split
    next q =>
      have := sx_congr h a X.length i (by omega) q.1.2 (.inr q)
      change clM S (endP X i) _ = clM S' (endP X i) _
      unfold clM
      rw [this]
    next => rfl

/-- The pieces stand in every tape in which the block stands. -/
theorem pcs_in (h : InU U X) (m : Z ∈ pcs X) : InU U Z := by
  unfold pcs at m
  split at m
  · exact absurd m List.not_mem_nil
  obtain ⟨i,hi,m⟩ := List.mem_flatMap.mp m
  obtain ⟨li,p⟩ := List.mem_filter.mp hi
  have li := List.mem_range.mp li
  have p := of_decide_eq_true p
  have e : InU U (endP X i) := h.sub0 (A:=i) (by rw [endP_len]; omega) (by
    have q : relabel 0 i (endP X i) = X.drop i := by
      have w := product_relabel (X.take i) (endP X i)
      have l : (X.take i).length = i := by rw [List.length_take]; omega
      unfold Product.product at w
      rw [l] at w
      rw [← List.append_cancel_left w,endP,lift_unlift p.low]
    rw [q,endP_len,List.take_of_length_le (by rw [List.length_drop])])
  rcases List.mem_cons.mp m with rfl|m
  · exact e
  · obtain ⟨k,_,rfl⟩ := List.mem_map.mp m; exact e.take k

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
