import LogicUnity.CrossRepo.RoadCrossRootUniqCalls

/-!
# CROSS-ROOT: two calls that save more than one, and the bound at the ranks `ε_f`

`L = 6 + wN eC f` is the least number of rows of the recursive class at `ε_f`, `f < ω^ω` or a limit (`Att`).

* `tapeS_flat`, **`class_flat`**: the shortest tape of the class is flat, so the bounds speak of tapes that exist.
* **`calls_floor`**: a tape of rank `ε_f` that leads by any number of calls to a flat tape of the class has at least `L-1` or `(L+6)/2` or `(L+16)/3` rows;
  `calls_third`: at least `(L+16)/3`, if `L ≥ 14`. **`call_floor`**: by one call, at least `L` or `(L+6)/2`.
* **`two_calls`**, **`two_save`**: at `f = ω^(ω^(ω^(ω^ω))+q) + ω^(ω^(ω^ω)+ω^(ω^q)·2)` the class needs `23+3q` rows and a tape with `22+q` rows leads to the
  shortest one by two calls. **`two_beat_one`**: for `q ≥ 16` every valid tape one call away that is stable without its last row has more rows, and no such tape any number of calls away has less than `13+q`.
  So the factor 3 is right, and three or more calls give at most a constant more there.
* **`one_exact`**: at `ε_(2m-1)` the least number of rows one call away is exactly `2m+5`; the class needs `4m+4`.
* `tower_gap_both`, `low_save_both`, `tapes_both`: earlier statements with a tape of the class at the same rank written out.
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
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
open RawBLPWellFormed RawAffineTransient RawOrderedCopy
open LogicUnity.Lanes.AstraA8.Five (stable_M short_case)
open LogicUnity.CrossRepo.RawStableSweep (M_stabilizes)

open private copied_extends from LogicUnity.Lanes.AstraA2.Prefix
variable {Q : Pat}

/-! ## The shortest tapes of the class are flat -/

/-- All rows of a word are limit rows over rows from 3 on. -/
def Lims (X : Pat) : Prop := ∀ x ∈ X, ∃ s n, 3 ≤ s ∧ 4 ≤ n ∧ x = limRow s n

theorem Lims.app {X Y : Pat} (a : Lims X) (b : Lims Y) : Lims (X++Y) := fun x m => (List.mem_append.mp m).elim (a x) (b x)

theorem Lims.rel {X : Pat} (h : Lims X) (p d : ℕ) : Lims (relabel p d X) := by
  intro x m
  obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
  obtain ⟨s,n,a,b,rfl⟩ := h y my
  rw [limRow_jump b]
  exact ⟨_,_,by unfold jump sh; split_ifs <;> omega,by omega,rfl⟩

theorem Lims.cop {X : Pat} (h : Lims X) : ∀ k, Lims (RawTransientClosure.copies 4 X k)
  | 0 => fun _ m => by cases m
  | k+1 => by
    rw [RawTransientClosure.copies]
    refine (h.cop k).app fun x m => ?_
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
    obtain ⟨s,n,a,b,rfl⟩ := h y my
    rw [limRow_shift le_rfl]
    refine ⟨sh 4 (X.length*k) s,sh 4 (X.length*k) n,?_,?_,?_⟩
    · unfold sh; split_ifs <;> omega
    · unfold sh; split_ifs <;> omega
    · simp only [limRow,Prod.mk.injEq,List.cons.injEq,and_true,true_and]; unfold sh; split_ifs <;> omega

theorem cut_lims : ∀ g : ONote, Lims (cutW g)
  | .zero => fun _ m => by cases m
  | .oadd e m r => by
    have a : Lims atomRows := fun x m => ⟨3,4,le_rfl,le_rfl,List.mem_singleton.mp m⟩
    rw [cutW,product_place]
    exact ((a.app ((cut_lims e).rel _ _)).cop _).app ((cut_lims r).rel _ _)

/-- The rows after the first two in a flat tape. -/
def FlatRow (x : Row × ℕ) : Prop := (∃ s i, 5 ≤ s ∧ x = limRow s i) ∨ ∃ j, x = BOGainMultiplication.stub j

theorem rowsD_flat (g : ONote) {j : ℕ} (hj : 5 ≤ j) : ∀ x ∈ rowsD g j, FlatRow x := by
  intro x m
  unfold rowsD at m
  split at m
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl
    · exact .inr ⟨_,rfl⟩
    · exact .inl ⟨_,_,hj,rfl⟩
    · exact .inl ⟨_,_,by omega,rfl⟩
  · rw [Product.placed] at m
    rcases List.mem_append.mp m with m|m
    · have ep : epsStep j = [BOGainMultiplication.stub j,limRow j (j+1)] := by
        simp [epsStep,BOGainMultiplication.stub,nodeRow,limRow,show j ≠ 0 by omega]
      rw [ep] at m
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact .inr ⟨_,rfl⟩
      · exact .inl ⟨_,_,hj,rfl⟩
    · obtain ⟨y,my,rfl⟩ := List.mem_map.mp m
      obtain ⟨s,n,a,b,rfl⟩ := cut_lims g y my
      rw [limRow_jump b]
      have : (epsStep j).length = 2 := rfl
      refine .inl ⟨_,_,?_,rfl⟩
      rw [this]; unfold jump sh; split_ifs <;> omega

theorem rowsDs_flat : ∀ (c : List ONote) (U : Pat), 1 ≤ U.length → (∀ x ∈ U.drop 2, FlatRow x) → 2 ≤ U.length → ∀ x ∈ (rowsDs U c).drop 2, FlatRow x
  | [], _, _, h, _ => h
  | g::c, U, l, h, l2 => by
    refine rowsDs_flat c _ (by simp; omega) ?_ (by simp; omega)
    intro x m
    rw [List.drop_append_of_le_length l2] at m
    rcases List.mem_append.mp m with m|m
    · exact h x m
    · exact rowsD_flat g (by rw [slot_eq]; omega) x m

/-- **The shortest tape of the class at `ε_f` is flat.** -/
theorem tapeS_flat {f : NONote} (h : Att (.low f)) : FlatTape (stem++tapeS (.low f)) := by
  obtain ⟨o,_⟩ := tapeS_good h
  refine flat_of o.toL.valid ((List.prefix_append_right_inj _).mp (tape_first h)) ?_
  rw [tapeS_rows h]
  refine rowsDs_flat _ _ (by decide) ?_ (by decide)
  intro x m
  rw [show (Product.advance atomRows).drop 2 = [limRow 5 6] by decide] at m
  exact .inl ⟨5,6,le_rfl,List.mem_singleton.mp m⟩

/-- Calls with one result keep a limit rank. -/
theorem calls_rank {P Q : Pat} {x : O} (hx : ∀ y, x ≠ y+1) (h : Relation.ReflTransGen Unary P Q) (r : HasRankRaw P x) : HasRankRaw Q x := by
  induction h with
  | refl => exact r
  | tail _ u ih =>
    rcases u with ⟨c,rfl⟩|⟨c,m⟩|⟨c,rfl⟩
    · cases ih with
      | del _ h => exact h
      | zero e | succ e _ | lim _ _ e _ _ | trans e _ _ => rw [c] at e; cases e
    · cases ih with
      | trans _ e h => rw [m] at e; cases e; exact h
      | zero e | succ e _ | lim _ _ e _ _ | del e _ => rw [c] at e; cases e
    · cases ih with
      | succ _ h => exact absurd rfl (hx _)
      | zero e | del e _ | lim _ _ e _ _ | trans e _ _ => rw [c] at e; cases e

theorem eps_not_succ (a : O) : ∀ y, ε_ a ≠ y+1 := by
  intro y e
  have l : Order.IsSuccLimit (ε_ a) := by
    rw [← omega0_opow_epsilon a]
    exact isSuccLimit_opow_left isSuccLimit_omega0 (epsilon_pos a).ne'
  exact l.2 y (by rw [e]; exact Order.covBy_add_one y)

/-- A stable tape stays stable without its last row. -/
theorem stable_drop {P : Pat} (v : Valid P) (s : Stable P) : Stable P.dropLast := stable_prefix v s (List.dropLast_prefix P)

/-- **Every number of calls.** `P` has rank `ε_f`, is stable without its last row, and leads by calls with one result to a flat tape of the class; `L = 6 + wN eC f` is the least number of rows of
the class at this rank. Then `P` has at least `L-1`, or `(L+6)/2`, or `(L+16)/3` rows. -/
theorem calls_floor {f : NONote} (h : Att (.low f)) {P Q : Pat} (v : Valid P) (s : Stable P.dropLast) (r : HasRankRaw P (ε_ f.repr))
    (c : Relation.ReflTransGen Unary P Q) (t : TreeIn Q) (q : FlatTape Q) :
    6+wN eC f.1 ≤ P.length+1 ∨ 6+wN eC f.1+6 ≤ 2*P.length ∨ 6+wN eC f.1+16 ≤ 3*P.length := by
  have l := (tapeS_good h).2.2.2 Q t (calls_rank (eps_not_succ _) c r)
  rcases calls_bound q v s c with k|k|k <;> omega

/-- The same in one line: a third. -/
theorem calls_third {f : NONote} (h : Att (.low f)) (big : 8 ≤ wN eC f.1) {P Q : Pat} (v : Valid P) (s : Stable P.dropLast) (r : HasRankRaw P (ε_ f.repr))
    (c : Relation.ReflTransGen Unary P Q) (t : TreeIn Q) (q : FlatTape Q) : 6+wN eC f.1+16 ≤ 3*P.length := by
  rcases calls_floor h v s r c t q with k|k|k <;> omega

/-- **One call**: at least `L` or `(L+6)/2` rows. -/
theorem call_floor {f : NONote} (h : Att (.low f)) {P Q : Pat} (v : Valid P) (s : Stable P.dropLast) (r : HasRankRaw P (ε_ f.repr))
    (c : Unary P Q) (t : TreeIn Q) (q : FlatTape Q) : 6+wN eC f.1 ≤ P.length ∨ 6+wN eC f.1+6 ≤ 2*P.length := by
  have l := (tapeS_good h).2.2.2 Q t (calls_rank (eps_not_succ _) (.single c) r)
  rcases call_bound q v s c with k|k <;> omega

/-! ## Two calls that save more than one -/

theorem sibs_rel {s a p d : ℕ} (ha : 4 ≤ a) (k : ℕ) : relabel p d (sibs s a k) = sibs (jump p d s) (a+d) k := by
  unfold relabel sibs
  rw [List.map_map]
  apply List.map_congr_left
  intro i _
  simp only [Function.comp_apply]
  rw [limRow_jump (by omega)]
  congr 1; omega

theorem cutW_fin (q : ℕ) : cutW (finE q) = sibs 3 4 q := by
  cases q with
  | zero => rfl
  | succ k =>
    have a : layer 1 atomRows (cutW .zero) = [limRow 3 4] := by decide
    rw [finE,cutW,a,cutW,product_place,copies_sibs (by decide) le_rfl]
    simp [relabel]

theorem cutW_one (e r : ONote) : cutW (.oadd e 1 r) = (limRow 3 4::relabel 1 1 (cutW e))++relabel 0 (1+nN e) (cutW r) := by
  have a : RawTransientClosure.copies 4 (layer 1 atomRows (cutW e)) 1 = limRow 3 4::relabel 1 1 (cutW e) := by
    have i : ∀ a, sh a 0 = id := fun a => by funext x; simp [sh]
    have m0 : mapRow id = id := by funext r; simp [mapRow]
    rw [RawTransientClosure.copies,RawTransientClosure.copies,Nat.mul_zero,i,m0,List.map_id,List.nil_append]; rfl
  rw [cutW,product_place,show ((1:ℕ+):ℕ) = 1 from rfl,a]
  congr 2
  rw [List.length_cons,relabel_len,nN_cut]; omega

/-- `ω^(ω^(ω^ω))+q`, `ω^(ω^q)·2` and `ω^(ω^ω)+ω^(ω^q)·2`. -/
def twA (q : ℕ) : ONote := .oadd (towE 4) 1 (finE q)
def twC (q : ℕ) : ONote := .oadd (.oadd (finE q) 1 .zero) 2 .zero
def twB (q : ℕ) : ONote := .oadd (towE 3) 1 (twC q)

theorem cut_twA (q : ℕ) : cutW (twA q) = [limRow 3 4,limRow 4 5,limRow 5 6,limRow 6 7,limRow 7 8]++sibs 3 9 q := by
  have n : nN (towE 4) = 4 := towE_len 3
  rw [twA,cutW_one,cutW_fin,towE_rows 3,n,sibs_rel le_rfl]
  rw [show relabel 1 1 (limRow 3 4::chainRun 4 3) = [limRow 4 5,limRow 5 6,limRow 6 7,limRow 7 8] by decide]
  rfl

theorem cut_twC (q : ℕ) : cutW (twC q) = limRow 3 4::limRow 4 5::sibs 5 6 q++limRow 3 (q+6)::limRow (q+6) (q+7)::sibs (q+7) (q+8) q := by
  have a : cutW (.oadd (finE q) 1 .zero) = limRow 3 4::sibs 4 5 q := by
    rw [cutW_one,cutW_fin,sibs_rel le_rfl]
    simp [relabel,cutW]; rfl
  have b : layer 1 atomRows (cutW (.oadd (finE q) 1 .zero)) = limRow 3 4::limRow 4 5::sibs 5 6 q := by
    rw [a,layer]
    change limRow 3 4::(mapRow (jump 1 1) (limRow 3 4)::relabel 1 1 (sibs 4 5 q)) = _
    rw [sibs_rel (by decide)]; rfl
  rw [twC,cutW,b,cutW,product_place]
  have l : (limRow 3 4::limRow 4 5::sibs 5 6 q).length = q+2 := by simp [sibs_len]
  have i : ∀ a, sh a 0 = id := fun a => by funext x; simp [sh]
  have im : (limRow 3 4::limRow 4 5::sibs 5 6 q).map (mapRow (sh 4 (q+2))) = limRow 3 (q+6)::limRow (q+6) (q+7)::sibs (q+7) (q+8) q := by
    simp only [List.map_cons,limRow_shift le_rfl]
    congr 1
    · simp only [limRow,sh,List.cons.injEq,Prod.mk.injEq,and_true,true_and]
      refine ⟨?_,?_,?_⟩ <;> split_ifs <;> omega
    congr 1
    · simp only [limRow,sh,List.cons.injEq,Prod.mk.injEq,and_true,true_and]
      refine ⟨?_,?_,?_⟩ <;> split_ifs <;> omega
    · unfold sibs
      rw [List.map_map]
      apply List.map_congr_left
      intro j _
      simp only [Function.comp_apply,limRow_shift le_rfl]
      simp only [limRow,sh,List.cons.injEq,Prod.mk.injEq,and_true,true_and]
      refine ⟨?_,?_,?_⟩ <;> split_ifs <;> omega
  change RawTransientClosure.copies 4 _ 2++_ = _
  have m0 : mapRow id = id := by funext r; simp [mapRow]
  rw [RawTransientClosure.copies,RawTransientClosure.copies,RawTransientClosure.copies,l]
  simp only [Nat.mul_zero,i,m0,List.map_id,List.nil_append,Nat.mul_one,im,relabel,List.map_nil,List.append_nil]

theorem cut_twB (q : ℕ) : cutW (twB q) = [limRow 3 4,limRow 4 5,limRow 5 6,limRow 6 7]++(limRow 3 8::limRow 8 9::sibs 9 10 q++
    limRow 3 (q+10)::limRow (q+10) (q+11)::sibs (q+11) (q+12) q) := by
  have n : nN (towE 3) = 3 := towE_len 2
  rw [twB,cutW_one,cut_twC,towE_rows 2,n]
  rw [show relabel 1 1 (limRow 3 4::chainRun 4 2) = [limRow 4 5,limRow 5 6,limRow 6 7] by decide]
  have ap : ∀ X Y : Pat, relabel 0 (1+3) (X++Y) = relabel 0 (1+3) X++relabel 0 (1+3) Y := fun X Y => List.map_append
  have co : ∀ (x : Row × ℕ) (Y : Pat), relabel 0 (1+3) (x::Y) = mapRow (jump 0 (1+3)) x::relabel 0 (1+3) Y := fun _ _ => rfl
  have j3 : jump 0 (1+3) 3 = 3 := by decide
  have j4 : ∀ x, 4 ≤ x → jump 0 (1+3) x = x+4 := fun x hx => by rw [raised _ _ hx]
  simp only [ap,co,List.cons_append]
  rw [sibs_rel (by omega),sibs_rel (by omega),limRow_jump (by omega),limRow_jump (by omega),limRow_jump (by omega),limRow_jump (by omega),j3,
    j4 4 (by omega),j4 5 (by omega),j4 (q+6) (by omega),j4 (q+7) (by omega)]

/-- The rows 1 to 13. -/
def twH : Pat := stem++[limRow 3 4,([3,4,5,6],1),limRow 5 6,([3,4,7,8],1),limRow 7 8,limRow 7 9,limRow 9 10,limRow 10 11,limRow 11 12,limRow 12 13]

/-- `f = ω^(ω^(ω^(ω^ω))+q) + ω^(ω^(ω^ω)+ω^(ω^q)·2)`. -/
def twE (q : ℕ) : ONote := .oadd (twA q) 1 (.oadd (twB q) 1 .zero)

theorem finE_nf : ∀ n, (finE n).NF
  | 0 => .zero
  | _+1 => @ONote.NF.oadd_zero _ _ .zero

theorem tow3 : (towE 3).repr = (ω:O)^(ω:O) := by
  change (towF 3).repr = _
  rw [towF_succ,towF_succ,towF_succ,towF_zero,opow_zero,opow_one]

theorem twC_repr (q : ℕ) : (twC q).repr = (ω:O)^((ω:O)^(q:O))*2 := by simp [twC,ONote.repr,finE_repr]

theorem twC_lt (q : ℕ) : (twC q).repr < (ω:O)^((ω:O)^(ω:O)) := by
  have lt : (ω:O)^(q:O) < (ω:O)^(ω:O) := (opow_lt_opow_iff_right one_lt_omega0).mpr (natCast_lt_omega0 q)
  have two : (2:O) < ω := by exact_mod_cast natCast_lt_omega0 2
  rw [twC_repr]
  calc (ω:O)^((ω:O)^(q:O))*2 < (ω:O)^((ω:O)^(q:O))*ω := mul_lt_mul_of_pos_left two (opow_pos _ omega0_pos)
    _ = (ω:O)^(Order.succ ((ω:O)^(q:O))) := (opow_succ _ _).symm
    _ ≤ _ := opow_le_opow_right omega0_pos (Order.succ_le_of_lt lt)

theorem twE_nf (q : ℕ) : (twE q).NF := by
  have t4 : (towE 4).repr = (ω:O)^((ω:O)^(ω:O)) := by
    change (towF 4).repr = _
    rw [towF_succ,← tow3]; rfl
  haveI a : (twA q).NF := by
    refine ONote.NF.oadd (towE_nf 4) 1 (ONote.NF.below_of_lt' ?_ (finE_nf q))
    rw [finE_repr]
    exact (natCast_lt_omega0 q).trans_le (left_le_opow _ (by rw [t4]; exact opow_pos _ omega0_pos))
  haveI b1 : (ONote.oadd (finE q) 1 .zero).NF := @ONote.NF.oadd_zero _ _ (finE_nf q)
  haveI c : (twC q).NF := @ONote.NF.oadd_zero _ _ b1
  haveI b : (twB q).NF := ONote.NF.oadd (towE_nf 3) 1 (ONote.NF.below_of_lt' (by rw [tow3]; exact twC_lt q) c)
  refine ONote.NF.oadd a 1 (ONote.NF.below_of_lt' ?_ (@ONote.NF.oadd_zero _ _ b))
  have r1 : (twB q).repr < (twA q).repr := by
    have x : (twB q).repr = (ω:O)^((ω:O)^(ω:O))+(twC q).repr := by
      change (ω:O)^(towE 3).repr*((1:ℕ+):ℕ)+(twC q).repr = _
      rw [tow3]; simp
    have y : (ω:O)^((ω:O)^((ω:O)^(ω:O))) ≤ (twA q).repr := by
      change _ ≤ (ω:O)^(towE 4).repr*((1:ℕ+):ℕ)+(finE q).repr
      rw [t4]; simp
    refine lt_of_lt_of_le ?_ y
    have big : (ω:O)^((ω:O)^(ω:O)) < (ω:O)^((ω:O)^((ω:O)^(ω:O))) := by
      refine (opow_lt_opow_iff_right one_lt_omega0).mpr ((opow_lt_opow_iff_right one_lt_omega0).mpr ?_)
      calc (ω:O) = (ω:O)^(1:O) := (opow_one _).symm
        _ < _ := (opow_lt_opow_iff_right one_lt_omega0).mpr one_lt_omega0
    rw [x]
    exact isPrincipal_add_omega0_opow _ big ((twC_lt q).trans big)
  have e : (ONote.oadd (twB q) 1 .zero).repr = (ω:O)^(twB q).repr := by simp [ONote.repr]
  rw [e]
  exact (opow_lt_opow_iff_right one_lt_omega0).mpr r1

def twF (q : ℕ) : NONote := ⟨twE q,twE_nf q⟩

theorem twF_att (q : ℕ) : Att (.low (twF q)) := by
  refine .inr ?_
  have e : (twF q).repr = (ω:O)^(twA q).repr+(ω:O)^(twB q).repr := by
    change (twE q).repr = _
    simp [twE,ONote.repr]
  rw [e]
  refine isSuccLimit_add _ (isSuccLimit_opow_left isSuccLimit_omega0 ?_)
  change (ω:O)^(towE 3).repr*((1:ℕ+):ℕ)+(twC q).repr ≠ 0
  rw [tow3]
  have : (0:O) < (ω:O)^((ω:O)^(ω:O)) := opow_pos _ omega0_pos
  simp

/-- The rows of the second digit before the part that is copied. -/
def twK (q : ℕ) : Pat := [limRow (14+q) (15+q),limRow (14+q) (16+q),limRow (16+q) (17+q),limRow (17+q) (18+q),limRow (18+q) (19+q)]

/-- The shortest tape of the class at this rank. -/
theorem tw_rows (q : ℕ) : stem++tapeS (.low (twF q)) = twH++sibs 7 14 q++BOGainMultiplication.stub (14+q)::twK q++
    [limRow (14+q) (20+q),limRow (20+q) (21+q)]++sibs (21+q) (22+q) q++limRow (14+q) (22+2*q)::limRow (22+2*q) (23+2*q)::sibs (23+2*q) (24+2*q) q := by
  have hA : twA q ≠ omegaNote.1 := by
    intro e
    injection e with e
    revert e; decide
  have hB : twB q ≠ omegaNote.1 := by
    intro e
    injection e with e
    revert e; decide
  have ex : expoL (twF q).1 = [twA q,twB q] := rfl
  rw [tapeS_rows (twF_att q),ex,rowsDs,rowsDs,rowsDs]
  have s7 : slot (Product.advance atomRows) = 7 := by decide
  have r1 : rowsD (twA q) 7 = [BOGainMultiplication.stub 7,limRow 7 8,limRow 7 9,limRow 9 10,limRow 10 11,limRow 11 12,limRow 12 13]++sibs 7 14 q := by
    rw [rowsD,if_neg hA,Product.placed,cut_twA]
    change epsStep 7++relabel 4 5 _ = _
    rw [show relabel 4 5 ([limRow 3 4,limRow 4 5,limRow 5 6,limRow 6 7,limRow 7 8]++sibs 3 9 q) =
      relabel 4 5 [limRow 3 4,limRow 4 5,limRow 5 6,limRow 6 7,limRow 7 8]++relabel 4 5 (sibs 3 9 q) from List.map_append,sibs_rel (by decide)]
    rfl
  rw [s7,r1]
  have sJ : slot (Product.advance atomRows++([BOGainMultiplication.stub 7,limRow 7 8,limRow 7 9,limRow 9 10,limRow 10 11,limRow 11 12,limRow 12 13]++sibs 7 14 q)) = 14+q := by
    rw [slot_eq]
    simp only [List.length_append,sibs_len,List.length_cons,List.length_nil]
    rw [show (Product.advance atomRows).length = 3 by decide]; omega
  rw [sJ]
  have r2 : rowsD (twB q) (14+q) = BOGainMultiplication.stub (14+q)::twK q++
      ([limRow (14+q) (20+q),limRow (20+q) (21+q)]++sibs (21+q) (22+q) q++limRow (14+q) (22+2*q)::limRow (22+2*q) (23+2*q)::sibs (23+2*q) (24+2*q) q) := by
    rw [rowsD,if_neg hB,Product.placed,cut_twB]
    have ep : epsStep (14+q) = [BOGainMultiplication.stub (14+q),limRow (14+q) (15+q)] := by
      simp [epsStep,BOGainMultiplication.stub,nodeRow,limRow]; omega
    rw [ep]
    change _++relabel (14+q-3) (14+q-4+2) _ = _
    have ap : ∀ X Y : Pat, relabel (14+q-3) (14+q-4+2) (X++Y) = relabel (14+q-3) (14+q-4+2) X++relabel (14+q-3) (14+q-4+2) Y := fun X Y => List.map_append
    have co : ∀ (x : Row × ℕ) (Y : Pat), relabel (14+q-3) (14+q-4+2) (x::Y) = mapRow (jump (14+q-3) (14+q-4+2)) x::relabel (14+q-3) (14+q-4+2) Y := fun _ _ => rfl
    have ni : relabel (14+q-3) (14+q-4+2) [] = [] := rfl
    have j3 : jump (14+q-3) (14+q-4+2) 3 = 14+q := by unfold jump; rw [if_pos rfl]; omega
    have j4 : ∀ x, 4 ≤ x → jump (14+q-3) (14+q-4+2) x = x+(12+q) := fun x hx => by rw [raised _ _ hx]; omega
    simp only [ap,co,ni,List.cons_append,twK]
    rw [sibs_rel (by omega),sibs_rel (by omega)]
    simp only [limRow_jump (show 4 ≤ 4 by omega),limRow_jump (show 4 ≤ 5 by omega),limRow_jump (show 4 ≤ 6 by omega),limRow_jump (show 4 ≤ 7 by omega),
      limRow_jump (show 4 ≤ 8 by omega),limRow_jump (show 4 ≤ 9 by omega),limRow_jump (show 4 ≤ q+10 by omega),limRow_jump (show 4 ≤ q+11 by omega),j3,
      j4 4 (by omega),j4 5 (by omega),j4 6 (by omega),j4 8 (by omega),j4 9 (by omega),j4 (q+10) (by omega),j4 (q+11) (by omega)]
    simp only [List.nil_append]
    have x1 : 4+(12+q) = 16+q := by omega
    have x2 : 5+(12+q) = 17+q := by omega
    have x3 : 6+(12+q) = 18+q := by omega
    have x4 : 8+(12+q) = 20+q := by omega
    have x5 : 9+(12+q) = 21+q := by omega
    have x6 : q+10+(12+q) = 22+2*q := by omega
    have x7 : q+11+(12+q) = 23+2*q := by omega
    have y1 : 4+(14+q-4+2) = 16+q := by omega
    have y2 : 5+(14+q-4+2) = 17+q := by omega
    have y3 : 6+(14+q-4+2) = 18+q := by omega
    have y4 : 7+(14+q-4+2) = 19+q := by omega
    have y5 : 8+(14+q-4+2) = 20+q := by omega
    have y6 : 9+(14+q-4+2) = 21+q := by omega
    have y7 : 10+(14+q-4+2) = 22+q := by omega
    have y8 : q+10+(14+q-4+2) = 22+2*q := by omega
    have y9 : q+11+(14+q-4+2) = 23+2*q := by omega
    have y0 : q+12+(14+q-4+2) = 24+2*q := by omega
    simp only [x1,x2,x3,x4,x5,x6,x7,y1,y2,y3,y4,y5,y6,y7,y8,y9,y0]
  rw [r2]
  have hH : twH = stem++Product.advance atomRows++[BOGainMultiplication.stub 7,limRow 7 8,limRow 7 9,limRow 9 10,limRow 10 11,limRow 11 12,limRow 12 13] := by decide
  rw [hH]
  simp only [List.append_assoc,List.cons_append,List.nil_append]

/-- The short tape: `22+q` rows. -/
def twP (q : ℕ) : Pat := twH++(sibs 7 14 q++[BOGainMultiplication.stub (14+q)])++(twK q++[limRow (14+q) (20+q),limRow (20+q) (21+q)])++
  [([3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q],5)]

/-- The tape after one call: `22+2q` rows. -/
def twM (q : ℕ) : Pat := (twH++sibs 7 14 q++BOGainMultiplication.stub (14+q)::twK q)++
  (limRow (14+q) (20+q)::limRow (20+q) (21+q)::sibs (21+q) (22+q) q)++[nodeCopy (19+q) (20+q) (21+2*q)]

theorem tw_len (q : ℕ) : (twP q).length = 22+q ∧ (twM q).length = 22+2*q := by
  have h : twH.length = 13 := by decide
  constructor
  · simp only [twP,twK,List.length_append,sibs_len,h,List.length_cons,List.length_nil]; omega
  · simp only [twM,twK,List.length_append,sibs_len,h,List.length_cons,List.length_nil]; omega

theorem mem_sibs {s a k : ℕ} {r : Row × ℕ} (m : r ∈ sibs s a k) : ∃ i, i < k ∧ r = limRow s (a+i) := by
  obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
  exact ⟨i,List.mem_range.mp mi,rfl⟩

/-- The second call. -/
theorem tw_second (q : ℕ) (v : Valid (stem++tapeS (.low (twF q)))) : Valid (twH++sibs 7 14 q++BOGainMultiplication.stub (14+q)::twK q++
      (limRow (14+q) (20+q)::limRow (20+q) (21+q)::sibs (21+q) (22+q) q)) ∧ copied (twM q) = some (stem++tapeS (.low (twF q))) := by
  obtain ⟨H,hH⟩ : ∃ H, H = twH++sibs 7 14 q++BOGainMultiplication.stub (14+q)::twK q := ⟨_,rfl⟩
  obtain ⟨B,hB⟩ : ∃ B, B = limRow (14+q) (20+q)::limRow (20+q) (21+q)::sibs (21+q) (22+q) q := ⟨_,rfl⟩
  have lH : H.length = 19+q := by
    rw [hH]; simp only [twK,List.length_append,sibs_len,List.length_cons,List.length_nil,show twH.length = 13 by decide]; omega
  have lB : B.length = q+2 := by rw [hB]; simp [sibs_len]
  have im : B.map (mapRow (moveAt (19+q) (20+q) (20+q) (q+2))) = limRow (14+q) (22+2*q)::limRow (22+2*q) (23+2*q)::sibs (23+2*q) (24+2*q) q := by
    rw [hB,List.map_cons,List.map_cons]
    congr 1
    · simp only [limRow,mapRow,moveAt,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> split_ifs <;> omega
    congr 1
    · simp only [limRow,mapRow,moveAt,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> split_ifs <;> omega
    · unfold sibs
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply,limRow,mapRow,moveAt,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> split_ifs <;> omega
  have t : stem++tapeS (.low (twF q)) = H++B++B.map (mapRow (moveAt (19+q) (20+q) (20+q) (q+2))) := by
    rw [tw_rows,im,hH,hB]; simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [t] at v
  have w : Valid (H++B) := valid_head v (by simp only [List.length_append]; omega)
  refine ⟨by rw [← hH,← hB]; exact w,?_⟩
  have c := node_copy (H:=H) (B:=B) (s:=19+q) w (by omega) (by omega) (by omega) (by
    intro r m x hx
    rw [hB] at m
    rw [lH]
    rcases List.mem_cons.mp m with rfl|m
    · simp only [limRow,List.mem_cons,List.not_mem_nil,or_false] at hx; omega
    rcases List.mem_cons.mp m with rfl|m
    · simp only [limRow,List.mem_cons,List.not_mem_nil,or_false] at hx; omega
    obtain ⟨i,_,rfl⟩ := mem_sibs m
    simp only [limRow,List.mem_cons,List.not_mem_nil,or_false] at hx; omega)
  rw [lB,show H.length+1 = 20+q by omega,show (H++B).length = 21+2*q by rw [List.length_append]; omega] at c
  rw [t,← c,twM,hH,hB]

/-- The first call. -/
theorem tw_first (q : ℕ) (v : Valid (twM q)) : Valid (twP q) ∧ copied (twP q) = some (twM q) := by
  obtain ⟨B,hB⟩ : ∃ B, B = sibs 7 14 q++[BOGainMultiplication.stub (14+q)] := ⟨_,rfl⟩
  obtain ⟨K,hK⟩ : ∃ K : Pat, K = twK q++[limRow (14+q) (20+q),limRow (20+q) (21+q)] := ⟨_,rfl⟩
  have lH : twH.length = 13 := by decide
  have lB : B.length = q+1 := by rw [hB]; simp [sibs_len]
  have lK : K.length = 7 := by rw [hK]; rfl
  let φ : ℕ → ℕ := fun x => if x < 3 then x else if x = 3 then 19+q else if x = 4 then 20+q else if x < 14 then 21+q else x+(8+q)
  have im : B.map (mapRow φ) = sibs (21+q) (22+q) q++[nodeCopy (19+q) (20+q) (21+2*q)] := by
    rw [hB,List.map_append]
    congr 1
    · unfold sibs
      rw [List.map_map]
      apply List.map_congr_left
      intro i _
      simp only [Function.comp_apply,limRow,mapRow,φ,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> split_ifs <;> omega
    · simp only [BOGainMultiplication.stub,nodeCopy,mapRow,φ,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true]
      refine ⟨?_,?_,?_,?_⟩ <;> split_ifs <;> omega
  have t : twM q = twH++B++K++B.map (mapRow φ) := by
    rw [im,hB,hK,twM]; simp only [List.append_assoc,List.cons_append,List.nil_append]
  have w : Valid (twH++B++K) := valid_head (t ▸ v) (by simp only [List.length_append]; omega)
  have lW : (twH++B++K).length = 21+q := by simp only [List.length_append]; omega
  have at' : RowAt ((twH++B++K).length+1) (([3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q],5) : Row × ℕ) := by
    rw [lW]
    refine ⟨?_,show 3 ≤ 10 by decide,?_,?_,.inr (.inr ⟨show 4 < 10 by decide,show 10 % 2 = 0 by decide,.inl (show 2*5 = 10 by decide)⟩)⟩
    · simp [Increasing,List.pairwise_cons]; omega
    · change 22+q = _; omega
    · change 23+q = _; omega
  have e : twP q = twH++B++K++[([3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q],5)] := by rw [twP,hB,hK]
  refine ⟨by rw [e]; exact RawBLPWellFormed.valid_snoc w at',?_⟩
  rw [e,t]
  refine copy_at (by omega) (by omega) (show 7 ≤ 10 by decide) (by rw [lH]; rfl) (by rw [List.length_append,lH,lB]; change 15+q = _; omega) ?_
  have c1 : fromEnd [3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q] (5+1) = 15+q := rfl
  have c2 : fromEnd [3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q] (5+2) = 14 := rfl
  have c3 : fromEnd [3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q] 2 = 22+q := rfl
  have key : ∀ x, x ≤ 15+q → (x < 5 ∨ x = 7 ∨ 14 ≤ x) → apEntry [3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q] 5 x = some (φ x) := by
    intro x hx o
    unfold apEntry
    rw [c1,c2,c3,if_neg (by omega)]
    simp only [List.headD_cons,φ]
    by_cases h3 : x < 3
    · rw [if_pos h3,if_pos h3]
    rw [if_neg h3,if_neg h3]
    by_cases h13 : x < 14
    · rw [if_pos h13]
      rcases (show x = 3 ∨ x = 4 ∨ x = 7 by omega) with rfl|rfl|rfl
      · rw [if_pos (by simp)]; rfl
      · rw [if_pos (by simp)]; rfl
      · rw [if_pos (by simp)]; rfl
    · rw [if_neg h13,if_neg (by omega),if_neg (by omega),if_neg h13]; congr 1; omega
  intro r m x hx
  rw [hB] at m
  rcases List.mem_append.mp m with m|m
  · obtain ⟨i,hi,rfl⟩ := mem_sibs m
    simp only [limRow,List.mem_cons,List.not_mem_nil,or_false] at hx
    exact key x (by omega) (by omega)
  · obtain rfl := List.mem_singleton.mp m
    simp only [BOGainMultiplication.stub,List.mem_cons,List.not_mem_nil,or_false] at hx
    exact key x (by omega) (by omega)

/-- **Two calls that both copy many rows.** At `f = ω^(ω^(ω^(ω^ω))+q) + ω^(ω^(ω^ω)+ω^(ω^q)·2)` the class needs `23+3q` rows; a tape with
`22+q` rows leads by a call to one with `22+2q` rows and by a second call to the shortest tape of the class. -/
theorem two_calls (q : ℕ) : 6+wN eC (twF q).1 = 23+3*q ∧ (twP q).length = 22+q ∧ Unary (twP q) (twM q) ∧ (twM q).length = 22+2*q ∧
    Unary (twM q) (stem++tapeS (.low (twF q))) ∧ OrdZ (twP q) ∧ Stable (twP q) ∧ HasRankRaw (twP q) (ε_ (twF q).repr) ∧ Valid (twP q) ∧
    Stable (twM q) ∧ HasRankRaw (twM q) (ε_ (twF q).repr) ∧ Valid (twM q) := by
  obtain ⟨o,b,l,_⟩ := tapeS_good (twF_att q)
  have L : 6+wN eC (twF q).1 = 23+3*q := by
    rw [← l,tw_rows]
    simp only [twK,List.length_append,sibs_len,List.length_cons,List.length_nil,show twH.length = 13 by decide]; omega
  have r := b.rank
  have st := b.root.stable
  change Stable (stem++tapeS (.low (twF q))) at st
  have vQ : Valid (stem++tapeS (.low (twF q))) := o.toL.valid
  obtain ⟨w2,c2⟩ := tw_second q vQ
  obtain ⟨Z,hZ⟩ : ∃ Z, Z = twH++sibs 7 14 q++BOGainMultiplication.stub (14+q)::twK q++
    (limRow (14+q) (20+q)::limRow (20+q) (21+q)::sibs (21+q) (22+q) q) := ⟨_,rfl⟩
  have lZ : Z.length = 21+2*q := by
    rw [hZ]; simp only [twK,List.length_append,sibs_len,List.length_cons,List.length_nil,show twH.length = 13 by decide]; omega
  have eM : twM q = Z++[nodeCopy (19+q) (20+q) (21+2*q)] := by rw [hZ,twM]
  rw [← hZ] at w2
  have pre : ∃ W, stem++tapeS (.low (twF q)) = Z++W := by
    have p := copied_extends c2
    rw [eM,List.dropLast_concat] at p
    obtain ⟨W,hW⟩ := p; exact ⟨W,hW.symm⟩
  obtain ⟨W,hW⟩ := pre
  rw [hW] at o r st
  have cW := c2
  rw [hW,eM] at cW
  have at2 : RowAt (Z.length+1) (nodeCopy (19+q) (20+q) (21+2*q)) := by
    rw [lZ]
    refine ⟨?_,show 3 ≤ 4 by decide,rfl,rfl,.inr (.inl ⟨rfl,rfl⟩)⟩
    simp [nodeCopy,Increasing,List.pairwise_cons]; omega
  obtain ⟨oM,sM,rM,vM⟩ := call_back o st r w2 at2 (show 3 ≤ 19+q by omega) (by simp [suitable,nodeCopy]) cW
  have uM : Unary (twM q) (stem++tapeS (.low (twF q))) := .inr (.inl ⟨by
    rw [eM]; exact high_case w2 (show 3 ≤ 19+q by omega) (by rw [cW]; exact Option.some_ne_none _),stable_M vQ (by rw [hW]; exact st) c2⟩)
  rw [← eM] at oM sM rM vM
  obtain ⟨vP,c1⟩ := tw_first q vM
  obtain ⟨Y,hY⟩ : ∃ Y, Y = twH++(sibs 7 14 q++[BOGainMultiplication.stub (14+q)])++(twK q++[limRow (14+q) (20+q),limRow (20+q) (21+q)]) := ⟨_,rfl⟩
  have eP : twP q = Y++[([3,4,7,14,15+q,19+q,20+q,21+q,22+q,23+q],5)] := by rw [hY,twP]
  have pY : Y <+: twM q := by
    have p := copied_extends c1
    rwa [eP,List.dropLast_concat] at p
  have vY : Valid Y := RawBLPWellFormed.Valid.prefix vM (List.prefix_of_prefix_length_le vM.starts pY (by
    rw [hY]; simp only [List.length_append,show twH.length = 13 by decide]; simp [base]; omega)) pY
  have uP : Unary (twP q) (twM q) := .inr (.inl ⟨by
    rw [eP]; exact high_case vY (show 3 ≤ 3 by decide) (by rw [← eP,c1]; exact Option.some_ne_none _),stable_M vM sM c1⟩)
  have sY : Stable Y := stable_prefix vM sM pY
  refine ⟨L,(tw_len q).1,uP,(tw_len q).2,uM,.back oM vP uP,?_,.trans ?_ ?_ rM,vP,sM,rM,vM⟩
  · rw [eP]; exact stable_append_unsuitable sY (by simp [suitable])
  · rw [eP]; exact high_case vY (show 3 ≤ 3 by decide) (by rw [← eP,c1]; exact Option.some_ne_none _)
  · exact stable_M vM sM c1

/-- **Two calls beat one.** The joint class saves `2q+1` rows at this rank. -/
theorem two_save (q : ℕ) : Saves (twF q) (2*q+1) := by
  obtain ⟨L,l,_,_,_,o,s,r,_⟩ := two_calls q
  refine .of (twF_att q) (by omega) o s r ?_
  rw [l,(tapeS_good (twF_att q)).2.2.1,L]; omega

/-- **Really more than one call.** For `q ≥ 16` every valid tape, stable without its last row, that is one call away from a flat tape of the class of this rank has more rows than `twP q`, which
is two calls away from the shortest one; and no such tape that leads there by any number of calls has less than `13+q` rows. -/
theorem two_beat_one {q : ℕ} {P Q : Pat} (v : Valid P) (s : Stable P.dropLast) (r : HasRankRaw P (ε_ (twF q).repr)) (t : TreeIn Q) (f : FlatTape Q) :
    (16 ≤ q → Unary P Q → (twP q).length < P.length) ∧ (Relation.ReflTransGen Unary P Q → (twP q).length ≤ P.length+9) := by
  have L := (two_calls q).1
  have l := (two_calls q).2.1
  refine ⟨fun hq u => ?_,fun c => ?_⟩
  · rcases call_floor (twF_att q) v s r u t f with k|k <;> omega
  · have := calls_third (twF_att q) (by omega) v s r c t f
    omega

/-- The shortest tape of the class at `ε_f`: in the class, flat, of the least length `6 + wN eC f`. So the bounds above speak of tapes that exist. -/
theorem class_flat {f : NONote} (h : Att (.low f)) : ∃ Q, TreeIn Q ∧ FlatTape Q ∧ HasRankRaw Q (ε_ f.repr) ∧ Q.length = 6+wN eC f.1 ∧
    ∀ Q', TreeIn Q' → HasRankRaw Q' (ε_ f.repr) → Q.length ≤ Q'.length := by
  obtain ⟨_,b,e,low⟩ := tapeS_good h
  have d' := tS_desc (D:=.low f) (by simp [Desc.Ok]) h
  exact ⟨_,⟨_,rfl,tS (.low f),rfl,by rw [d']; rfl⟩,tapeS_flat h,b.rank,e,fun Q' t r => e ▸ low Q' t r⟩

/-! ## The earlier statements, with a tape of the class at the same rank -/

/-- **No bound**, both classes occupied: `tower_gap` with the two tapes written out. -/
theorem tower_gap_both (n : ℕ) : ∃ (f : NONote) (P Q : Pat), OrdZ P ∧ Stable P ∧ HasRankRaw P (ε_ f.repr) ∧ ¬ TreeIn P ∧ TreeIn Q ∧ HasRankRaw Q (ε_ f.repr) ∧
    P.length+n ≤ Q.length ∧ ∀ Q', TreeIn Q' → HasRankRaw Q' (ε_ f.repr) → Q.length ≤ Q'.length := by
  obtain ⟨f,d,hd,⟨P,o,s,r,no,l⟩,⟨Q,t,rq,lq⟩,low⟩ := tower_gap n
  exact ⟨f,P,Q,o,s,r,no,t,rq,by omega,fun Q' a b => lq ▸ low Q' a b⟩

/-- **Below `ω^ω`**, `low_save` with the two tapes written out. -/
theorem low_save_both {f : NONote} (l : f.repr < (ω:O)^(ω:O)) (h1 : f.repr ≠ ω) (h2 : f.repr ≠ (ω:O)^(2:O)) : ∃ P Q : Pat,
    OrdZ P ∧ Stable P ∧ HasRankRaw P (ε_ f.repr) ∧ TreeIn Q ∧ HasRankRaw Q (ε_ f.repr) ∧ P.length < Q.length ∧
    ∀ Q', TreeIn Q' → HasRankRaw Q' (ε_ f.repr) → Q.length ≤ Q'.length := by
  obtain ⟨d,hd,⟨P,o,s,r,_,lp⟩,⟨Q,t,rq,lq⟩,low⟩ := low_save l h1 h2
  exact ⟨P,Q,o,s,r,t,rq,by omega,fun Q' a b => lq ▸ low Q' a b⟩

/-- **The tapes with 8 and 10 rows**: the class has tapes of the same ranks, with 9 and 11 rows and not less. -/
theorem tapes_both : (∃ Q, TreeIn Q ∧ HasRankRaw Q (ε_ ((ω:O)^(ω:O))) ∧ Q.length = 9 ∧ ∀ Q', TreeIn Q' → HasRankRaw Q' (ε_ ((ω:O)^(ω:O))) → 9 ≤ Q'.length) ∧
    ∃ Q, TreeIn Q ∧ HasRankRaw Q (ε_ ((ω:O)^((ω:O)^(ω:O)))) ∧ Q.length = 11 ∧ ∀ Q', TreeIn Q' → HasRankRaw Q' (ε_ ((ω:O)^((ω:O)^(ω:O)))) → 11 ≤ Q'.length := by
  constructor
  · obtain ⟨Q,t,_,r,l,_⟩ := class_flat (towF_att 1)
    rw [show towF (1+2) = towF 3 from rfl,show (towF 3).repr = (ω:O)^(ω:O) from tow3] at r
    exact ⟨Q,t,r,l.trans (by decide),tape8_joint.2.2.2.2.2.2⟩
  · obtain ⟨Q,t,_,r,l,_⟩ := class_flat (towF_att 2)
    rw [show towF (2+2) = towF 4 from rfl,show (towF 4).repr = (ω:O)^((ω:O)^(ω:O)) by rw [towF_succ]; exact congrArg _ tow3] at r
    exact ⟨Q,t,r,l.trans (by decide),tape10_joint.2.2.2.2.2.2⟩

/-! ## One call: the exact number at the ranks `ε_1, ε_3, ε_5, …` -/

theorem eps_rows (k : ℕ) : tapeS (.low (NONote.ofNat k)) = [limRow 3 4]++RawTransientClosure.copies 5 (epsStep 5) (k+1) := by
  have l : (NONote.ofNat k).repr < (ω:O)^(ω:O) := by rw [show (NONote.ofNat k).repr = (k:O) from nat_repr _]; exact nat_low _
  have ex : expoL (NONote.ofNat k).1 = List.replicate k .zero := by
    cases k with
    | zero => rfl
    | succ k => change List.replicate _ _++[] = _; rw [List.append_nil]; rfl
  have z : ONote.zero ≠ omegaNote.1 := by intro e; cases e
  have r7 : rowsD .zero 7 = epsStep 7 := by rw [rowsD,if_neg z]; decide
  rw [tapeS_rows (.inl l),ex,rowsDs_rep _ _ (by decide),show slot (Product.advance atomRows) = 7 by decide,r7,Nat.add_comm k 1,
    copies_add 5 (epsStep 5) 1 k,copies_sh]
  have a : (epsStep 5).map (mapRow (sh 5 ((epsStep 5).length*1))) = epsStep 7 := by decide
  rw [a,show 5+(epsStep 5).length*1 = 7 by decide,show RawTransientClosure.copies 5 (epsStep 5) 1 = epsStep 5 by decide,← List.append_assoc]
  congr 1

/-- **Exact, one call.** At `ε_(2m-1)`, `m > 0`, the class needs `4m+4` rows. Some tape with `2m+5` rows is one call away from the shortest one, and every tape one
call away from a flat tape of the class of this rank has at least `2m+5` rows. -/
theorem one_exact {m : ℕ} (hm : 0 < m) : (∃ P Q : Pat, OrdZ P ∧ Valid P ∧ Stable P ∧ HasRankRaw P (ε_ ((2*m-1 : ℕ):O)) ∧ P.length = 2*m+5 ∧ Unary P Q ∧
      TreeIn Q ∧ FlatTape Q ∧ Q.length = 4*m+4) ∧
    ∀ P Q : Pat, Valid P → Stable P.dropLast → HasRankRaw P (ε_ ((2*m-1 : ℕ):O)) → Unary P Q → TreeIn Q → FlatTape Q → 2*m+5 ≤ P.length := by
  obtain ⟨k,hk⟩ : ∃ k, 2*m-1 = k := ⟨_,rfl⟩
  have rp : (NONote.ofNat k).repr = ((k:ℕ):O) := nat_repr _
  have l : (NONote.ofNat k).repr < (ω:O)^(ω:O) := by rw [rp]; exact nat_low _
  have h : Att (.low (NONote.ofNat k)) := .inl l
  obtain ⟨o,b,e,_⟩ := tapeS_good h
  have d' := tS_desc (D:=.low (NONote.ofNat k)) (by simp [Desc.Ok]) h
  have t : TreeIn (stem++tapeS (.low (NONote.ofNat k))) := ⟨_,rfl,tS _,rfl,by rw [d']; rfl⟩
  have fl := tapeS_flat h
  have lB : (RawTransientClosure.copies 5 (epsStep 5) m).length = 2*m := by rw [RawTransientClosure.copies_len]; rfl
  have T : stem++tapeS (.low (NONote.ofNat k)) = (stem++[limRow 3 4])++RawTransientClosure.copies 5 (epsStep 5) m++
      liftAt ((stem++[limRow 3 4]).length+1) (RawTransientClosure.copies 5 (epsStep 5) m).length (RawTransientClosure.copies 5 (epsStep 5) m) := by
    rw [eps_rows,show k+1 = m+m by omega,copies_add 5 (epsStep 5) m m,lB]
    simp only [List.append_assoc]; rfl
  have L : 6+wN eC (NONote.ofNat k).1 = 4*m+4 := by
    rw [← e,T]
    simp only [liftAt,List.length_append,List.length_map,lB]
    rw [show stem.length = 3 by decide]; simp; omega
  rw [hk,← rp]
  constructor
  · have r := b.rank
    have s : Stable (stem++tapeS (.low (NONote.ofNat k))) := b.root.stable
    have v : Valid (stem++tapeS (.low (NONote.ofNat k))) := o.toL.valid
    rw [← L,← e]
    rw [T] at r s v o t fl ⊢
    have vP := valid_head v (by simp [stem,base])
    have sP : Stable ((stem++[limRow 3 4])++RawTransientClosure.copies 5 (epsStep 5) m) := stable_prefix v s (List.prefix_append ..)
    have u := again_unary vP sP (by decide) (by omega)
    obtain ⟨x,y,z⟩ := again_rank vP sP (by decide) (by omega) r
    refine ⟨_,_,.back o x u,x,y,z,?_,u,t,fl,rfl⟩
    simp only [List.length_append,lB,List.length_singleton]
    rw [show stem.length = 3 by decide]; omega
  · intro P Q v s r u t f
    rcases call_floor h v s r u t f with k|k <;> omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapeS_flat
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.class_flat
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.calls_floor
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.calls_third
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.call_floor
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.two_calls
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.two_save
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.two_beat_one
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tower_gap_both
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.low_save_both
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tapes_both
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.one_exact
