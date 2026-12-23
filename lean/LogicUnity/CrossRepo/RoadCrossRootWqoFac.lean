import LogicUnity.CrossRepo.RoadCrossRootWqoCanon

/-!
# CROSS-ROOT: the factors of a placed block

A canonical word joins neighbouring placed blocks to one product. `fac X` cuts the rows `X` into the smallest factors, from the rows alone.
* `fac_prod`: the product of the factors is `X`.
* **`fac_product`**: `fac (product X Y) = fac X ++ fac Y`. So the letters and closings that were joined can be seen again.
* `Co.facs_canon`: the factors of all placed blocks of a word do not change under the rewritings.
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
variable {U V X Y : Pat} {i j n : ℕ}

/-- The rows from `i` on use only entries up to `3` and entries from their own part. -/
def BCut (X : Pat) (i : ℕ) : Prop := (0 < i ∧ i < X.length) ∧ ∀ r ∈ X.drop i, ∀ x ∈ r.1, x ≤ 3 ∨ 4+i ≤ x

instance (X : Pat) (i : ℕ) : Decidable (BCut X i) := inferInstanceAs (Decidable (_ ∧ _))

/-- Undo a lift by `i`. -/
def unlift (i : ℕ) (X : Pat) : Pat := X.map (mapRow fun x => if x < 4 then x else x-i)

theorem unlift_lift (i : ℕ) (Y : Pat) : unlift i (liftAt 4 i Y) = Y := by
  have e : (fun x => if x < 4 then x else x-i) ∘ sh 4 i = id := by
    funext x; simp only [Function.comp_apply,sh,id]; split_ifs <;> omega
  unfold unlift liftAt
  rw [List.map_map]
  conv_rhs => rw [← List.map_id Y]
  refine List.map_congr_left fun r _ => ?_
  simp only [Function.comp_apply,mapRow,List.map_map,e,List.map_id,id]

theorem lift_unlift (h : ∀ r ∈ X, ∀ x ∈ r.1, x ≤ 3 ∨ 4+i ≤ x) : liftAt 4 i (unlift i X) = X := by
  unfold unlift liftAt
  rw [List.map_map]
  conv_rhs => rw [← List.map_id X]
  refine List.map_congr_left fun r m => ?_
  simp only [Function.comp_apply,mapRow,List.map_map,id]
  refine Prod.ext ?_ rfl
  dsimp only
  conv_rhs => rw [← List.map_id r.1]
  refine List.map_congr_left fun x q => ?_
  have := h r m x q
  simp only [Function.comp_apply,sh,id]
  split_ifs <;> omega

theorem cut_prod (h : BCut X i) : product (X.take i) (unlift i (X.drop i)) = X := by
  unfold Product.product
  rw [List.length_take,Nat.min_eq_left h.1.2.le,lift_unlift h.2,List.take_append_drop]

theorem prod_len (X Y : Pat) : (product X Y).length = X.length+Y.length := by
  unfold Product.product; rw [List.length_append,Above.lift_len]

/-- The first cut from `m` on. -/
def firstCut (X : Pat) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f+1, m => if BCut X m then some m else firstCut X f (m+1)

theorem firstCut_some : ∀ {f m i : ℕ}, firstCut X f m = some i → BCut X i ∧ ∀ y, m ≤ y → y < i → ¬ BCut X y
  | 0, _, _, h => by cases h
  | f+1, m, i, h => by
    rw [firstCut] at h
    split_ifs at h with q
    · obtain rfl := Option.some.inj h
      exact ⟨q,fun y a b => by omega⟩
    · obtain ⟨a,b⟩ := firstCut_some h
      refine ⟨a,fun y p r => ?_⟩
      rcases Nat.eq_or_lt_of_le p with rfl|p
      · exact q
      · exact b y p r

theorem firstCut_none : ∀ {f m : ℕ}, X.length ≤ f+m → firstCut X f m = none → ∀ y, m ≤ y → ¬ BCut X y
  | 0, m, l, _, y, p => fun h => by have := h.1.2; omega
  | f+1, m, l, h, y, p => by
    rw [firstCut] at h
    split_ifs at h with q
    rcases Nat.eq_or_lt_of_le p with rfl|p
    · exact q
    · exact firstCut_none (by omega) h y p

def bcutOf (X : Pat) : Option ℕ := firstCut X X.length 0

theorem bcutOf_some : bcutOf X = some i ↔ BCut X i ∧ ∀ y < i, ¬ BCut X y := by
  constructor
  · intro h
    obtain ⟨a,b⟩ := firstCut_some h
    exact ⟨a,fun y l => b y (Nat.zero_le _) l⟩
  · rintro ⟨a,b⟩
    cases q : bcutOf X with
    | none => exact absurd a (firstCut_none (by omega) q i (Nat.zero_le _))
    | some z =>
      obtain ⟨a',b'⟩ := firstCut_some q
      rcases Nat.lt_trichotomy z i with l|l|l
      · exact absurd a' (b z l)
      · rw [l]
      · exact absurd a (b' i (Nat.zero_le _) l)

theorem bcutOf_none : bcutOf X = none ↔ ∀ y, ¬ BCut X y := by
  constructor
  · exact fun h y => firstCut_none (by omega) h y (Nat.zero_le _)
  · intro h
    cases q : bcutOf X with
    | none => rfl
    | some z => exact absurd (bcutOf_some.mp q).1 (h z)

def facF : ℕ → Pat → List Pat
  | 0, _ => []
  | n+1, X => match bcutOf X with
    | none => if X = [] then [] else [X]
    | some i => X.take i::facF n (unlift i (X.drop i))

/-- **The factors of a block.** -/
def fac (X : Pat) : List Pat := facF X.length X

theorem unlift_len (i : ℕ) (X : Pat) : (unlift i X).length = X.length := by simp [unlift]

theorem facF_fuel : ∀ (n m : ℕ) (X : Pat), X.length ≤ n → X.length ≤ m → facF n X = facF m X
  | 0, 0, _, _, _ => rfl
  | 0, m+1, X, h, _ => by
    obtain rfl : X = [] := List.length_eq_zero_iff.mp (by omega)
    have : bcutOf [] = none := rfl
    rw [facF,facF,this]; rfl
  | n+1, 0, X, _, h => by
    obtain rfl : X = [] := List.length_eq_zero_iff.mp (by omega)
    have : bcutOf [] = none := rfl
    rw [facF,facF,this]; rfl
  | n+1, m+1, X, h, h' => by
    rw [facF,facF]
    cases q : bcutOf X with
    | none => rfl
    | some i =>
      have c := (bcutOf_some.mp q).1.1
      dsimp only
      rw [facF_fuel n m (unlift i (X.drop i)) (by rw [unlift_len,List.length_drop]; omega) (by rw [unlift_len,List.length_drop]; omega)]

theorem fac_eq (X : Pat) : fac X = match bcutOf X with
    | none => if X = [] then [] else [X]
    | some i => X.take i::fac (unlift i (X.drop i)) := by
  rw [fac,facF_fuel X.length (X.length+1) X le_rfl (Nat.le_succ _),facF]
  cases q : bcutOf X with
  | none => rfl
  | some i =>
    have c := (bcutOf_some.mp q).1.1
    dsimp only
    rw [facF_fuel X.length _ (unlift i (X.drop i)) (by rw [unlift_len,List.length_drop]; omega) le_rfl]
    rfl

theorem fac_nil : fac [] = [] := rfl

/-- A block without a cut is its own factor. -/
theorem fac_one (h : ∀ y, ¬ BCut X y) (ne : X ≠ []) : fac X = [X] := by
  rw [fac_eq,bcutOf_none.mpr h]; exact if_neg ne

theorem product_nil (Y : Pat) : product [] Y = Y := by
  unfold Product.product liftAt
  rw [List.nil_append,List.length_nil]
  conv_rhs => rw [← List.map_id Y]
  refine List.map_congr_left fun r _ => ?_
  have e : sh 4 0 = id := by funext x; simp [sh]
  simp only [mapRow,e,List.map_id,id]

theorem product_nil_right (X : Pat) : product X [] = X := by simp [Product.product,liftAt]

/-- Cuts of a product inside the first factor. -/
theorem cut_left (h : i < X.length) : BCut (product X Y) i ↔ BCut X i := by
  have d : (product X Y).drop i = X.drop i ++ liftAt 4 X.length Y := by
    unfold Product.product; rw [List.drop_append_of_le_length h.le]
  constructor
  · rintro ⟨a,b⟩
    refine ⟨⟨a.1,h⟩,fun r m => b r ?_⟩
    rw [d]; exact List.mem_append_left _ m
  · rintro ⟨a,b⟩
    refine ⟨⟨a.1,by rw [prod_len]; omega⟩,fun r m x q => ?_⟩
    rw [d] at m
    rcases List.mem_append.mp m with m|m
    · exact b r m x q
    · obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
      obtain ⟨y,_,rfl⟩ := List.mem_map.mp q
      simp only [sh]; split_ifs <;> omega

theorem cut_end (hX : X ≠ []) (hY : Y ≠ []) : BCut (product X Y) X.length := by
  have a := List.length_pos_iff.mpr hX
  have b := List.length_pos_iff.mpr hY
  refine ⟨⟨a,by rw [prod_len]; omega⟩,fun r m x q => ?_⟩
  unfold Product.product at m
  rw [List.drop_left] at m
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp q
  simp only [sh]; split_ifs <;> omega

/-- **The factors of a product.** -/
theorem fac_product (X Y : Pat) : fac (product X Y) = fac X ++ fac Y := by
  by_cases hX : X = []
  · rw [hX,product_nil]; rfl
  by_cases hY : Y = []
  · rw [hY,product_nil_right,fac_nil,List.append_nil]
  cases q : bcutOf X with
  | none =>
    have no := bcutOf_none.mp q
    have c : bcutOf (product X Y) = some X.length :=
      bcutOf_some.mpr ⟨cut_end hX hY,fun y l h => no y ((cut_left l).mp h)⟩
    rw [fac_eq,c,fac_one no hX]
    unfold Product.product
    dsimp only
    rw [List.take_left,List.drop_left,unlift_lift]
    rfl
  | some i =>
    obtain ⟨a,b⟩ := bcutOf_some.mp q
    have l := a.1.2
    have c : bcutOf (product X Y) = some i :=
      bcutOf_some.mpr ⟨(cut_left l).mpr a,fun y g h => b y g ((cut_left (g.trans l)).mp h)⟩
    have rest : unlift i ((product X Y).drop i) = product (unlift i (X.drop i)) Y := by
      unfold Product.product
      rw [List.drop_append_of_le_length l.le,unlift_len,List.length_drop]
      unfold unlift liftAt
      rw [List.map_append,List.map_map]
      congr 1
      refine List.map_congr_left fun r _ => ?_
      simp only [Function.comp_apply,mapRow,List.map_map]
      congr 1
      refine List.map_congr_left fun x _ => ?_
      simp only [Function.comp_apply,sh]
      split_ifs <;> omega
    rw [fac_eq,c,fac_eq X,q]
    dsimp only
    rw [rest,fac_product (unlift i (X.drop i)) Y]
    have : (product X Y).take i = X.take i := by
      unfold Product.product; rw [List.take_append_of_le_length l.le]
    rw [this]; rfl
termination_by X.length
decreasing_by rw [unlift_len,List.length_drop]; have := a.1; omega

/-- **The product of the factors is the block.** -/
theorem fac_prod (X : Pat) : (fac X).foldr product [] = X := by
  rw [fac_eq]
  cases q : bcutOf X with
  | none =>
    dsimp only
    split_ifs with h
    · exact h.symm
    · exact product_nil_right X
  | some i =>
    have a := (bcutOf_some.mp q).1
    dsimp only
    rw [List.foldr_cons,fac_prod (unlift i (X.drop i)),cut_prod a]
termination_by X.length
decreasing_by rw [unlift_len,List.length_drop]; have := a.1; omega

theorem fac_len (X : Pat) : ((fac X).map List.length).sum = X.length := by
  rw [fac_eq]
  cases q : bcutOf X with
  | none =>
    dsimp only
    split_ifs with h
    · rw [h]; rfl
    · simp
  | some i =>
    have a := (bcutOf_some.mp q).1
    have := a.1
    dsimp only
    rw [List.map_cons,List.sum_cons,fac_len (unlift i (X.drop i)),unlift_len,List.length_take,List.length_drop]
    omega
termination_by X.length
decreasing_by rw [unlift_len,List.length_drop]; have := a.1; omega

namespace Co

/-- The factors of all placed blocks, from left to right. -/
def facs : Co → List Pat
  | .st _ => []
  | .cat a b => a.facs ++ b.facs
  | .ov a X => a.facs ++ fac X
  | .mk a _ _ => a.facs

/-- **The rewritings keep the factors.** -/
theorem Rw.facs {a b : Co} (h : Rw a b) : a.facs = b.facs := by
  induction h with
  | refl => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ i k => exact i.trans k
  | cat _ _ i k => rw [Co.facs,Co.facs,i,k]
  | ov X _ i => rw [Co.facs,Co.facs,i]
  | mk x v _ i => exact i
  | assoc a b c => simp only [Co.facs,List.append_assoc]
  | ovov a X Y => simp only [Co.facs,fac_product,List.append_assoc]
  | mkmk a x u v => rfl

theorem facs_canon (a : Co) : a.canon.facs = a.facs := a.canon_rw.facs.symm

end Co

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
