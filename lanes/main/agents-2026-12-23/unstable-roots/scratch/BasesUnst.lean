import LogicUnity.CrossRepo.RoadCrossRootOpsCountForm

/-!
# A valid ranked root at which the comparison by rows fails

* `limR`: six rows, valid, rank `ω` (`limR_rank`), not stable. Its calls are `rawT (2^(m+1))` (`limR_call`), with rank `2^(m+2)`, none of them stable.
* **`stable_needed`**: at `limR` the scan of A-R2022 gives a wrong answer for names of 2 and 3, and says "earlier" for two addresses of the same tape.
* `rows_not_rank`: two tapes of this cone, the shorter one with the greater rank.
* `completed_blocks`, `rawT_rank`, `comT_rank`: the completed form and the ranks of the two families of tapes.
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
open Count
open Order (IsSuccLimit)
open Function (iterate_succ_apply iterate_succ_apply')
namespace Unst

variable {P Q R U V X Y H : Pat} {a b x y : O} {i j k l m n N : ℕ} {xs ys zs : List ℕ}

/-! ## Calls on tapes with a last row written out -/

theorem last_call {t : Row} (h : P.length ≠ 1) (fit : l+2 ≤ t.length) (ea : fromEnd t (l+2) = i) (eb : fromEnd t (l+1) = j) (pos : 1 ≤ i) (jP : j ≤ P.length+1) :
    copied (P++[(t,l)]) = (optMap (fun r : Row × ℕ => (ap r.1 t l).map (fun s => (s,r.2))) ((P.drop (i-1)).take (j-i))).map (P ++ ·) := by
  unfold copied
  rw [if_neg (by rw [List.length_append,List.length_singleton]; omega),List.getLast?_concat]
  dsimp only
  unfold copiedWith
  rw [ea,eb,if_neg (by omega),List.dropLast_concat]
  have key : ((P++[(t,l)]).drop (i-1)).take (j-i) = (P.drop (i-1)).take (j-i) := by
    rw [List.drop_append,List.take_append]
    by_cases q : j-i-(P.drop (i-1)).length = 0
    · rw [q,List.take_zero,List.append_nil]
    · rw [List.length_drop] at q; exfalso; omega
  rw [key]

/-- The row of a successor at place `n`. -/
abbrev sR (n : ℕ) : Row × ℕ := ([0,1,2,n,n+1],2)
/-- The row that is a child of row `n`, at place `n+1`. -/
abbrev kR (n : ℕ) : Row × ℕ := ([n,n+1,n+2],1)

theorem case_sR (h : base <+: P) (e : P.length+1 = n) : Raw.case (P++[sR n]) = .successor := by
  obtain ⟨D,rfl⟩ := h
  have l2 : (base++D).length = D.length+2 := by simp [base]
  have c : copied ((base++D)++[sR n]) ≠ none := by
    rw [last_call (i:=1) (j:=2) (by omega) (by simp) (by simp [fromEnd]) (by simp [fromEnd]) le_rfl (by omega)]
    have : ((base++D).drop (1-1)).take (2-1) = [([0,1,2],1)] := rfl
    rw [this]
    have n2 : 2 < n := by omega
    simp [optMap,ap,fromEnd,apEntry]
  unfold Raw.case
  rw [if_neg (by rw [List.length_append,l2,List.length_singleton]; omega),if_neg c]
  unfold kind
  rw [if_neg (by rw [List.length_append,l2,List.length_singleton]; omega),List.getLast?_concat]
  simp
theorem case_kR (e : P.length+1 = n) (n3 : 3 ≤ n) : Raw.case (P++[sR n]++[kR n]) = .M ∧ copied (P++[sR n]++[kR n]) = some (P++[sR n]++[sR (n+1)]) := by
  have c : copied (P++[sR n]++[kR n]) = some (P++[sR n]++[sR (n+1)]) := by
    have len : (P++[sR n]).length = n := by rw [List.length_append,List.length_singleton,e]
    rw [last_call (i:=n) (j:=n+1) (by omega) (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega) (by omega)]
    have : ((P++[sR n]).drop (n-1)).take (n+1-n) = [sR n] := by
      rw [List.drop_left' (by omega),Nat.add_sub_cancel_left]; rfl
    rw [this]
    have a0 : 0 < n := by omega
    have a1 : 1 < n := by omega
    have a2 : 2 < n := by omega
    have z : n ≠ 0 := by omega
    have e2 : n+1+(n+1)-n = n+2 := by omega
    simp [optMap,ap,fromEnd,apEntry,a0,a1,a2,z,e2]
  refine ⟨?_,c⟩
  have len : (P++[sR n]++[kR n]).length = n+1 := by simp only [List.length_append,List.length_singleton]; omega
  unfold Raw.case
  rw [if_neg (by omega),if_neg (by rw [c]; simp)]
  unfold kind
  rw [if_neg (by omega),List.getLast?_concat]
  simp

/-! ## The tapes over the root -/

/-- Rows whose chain goes through row `n`: not completed, and the two rows of the completed form. -/
abbrev rR (n : ℕ) : Row × ℕ := ([0,2,n+1,n+2,n+3],2)
abbrev aR (n : ℕ) : Row × ℕ := ([0,2,n,n+1,n+2,n+3],3)
abbrev bR (n : ℕ) : Row × ℕ := ([0,2,n,n+1,n+2,n+3,n+4],3)

theorem suit_s (n : ℕ) : suitable (sR n).1 = true := by simp [suitable]
theorem suit_r (n : ℕ) : suitable (rR n).1 = true := by simp [suitable]
theorem suit_k (n : ℕ) : suitable (kR n).1 = false := by simp [suitable]
theorem case_del (h : P.length ≠ 2) (c : copied P = none) : Raw.case P = .del := by unfold Raw.case; rw [if_neg h,if_pos c]
theorem optMap_none {α β : Type} {f : α → Option β} {z : α} {zs : List α} (h : f z = none) : optMap f (z::zs) = none := by rw [optMap,h]
theorem del_two {t : Row} (h : base <+: P) (l5 : l+2 ≤ t.length) (ea : fromEnd t (l+2) = 2) (eb : fromEnd t (l+1) = j) (lo : 3 ≤ j) (hi : j ≤ P.length+1)
    (h0 : t.headD 0 = 0) (h1 : 1 ∉ t) : Raw.case (P++[(t,l)]) = .del := by
  obtain ⟨D,rfl⟩ := h
  have l2 : (base++D).length = D.length+2 := by simp [base]
  refine case_del (by rw [List.length_append,List.length_singleton]; omega) ?_
  rw [last_call (by omega) l5 ea eb (by omega) hi]
  obtain ⟨q,rfl⟩ : ∃ q, j = q+3 := ⟨j-3,by omega⟩
  have : ((base++D).drop (2-1)).take (q+3-2) = ([0,1,2,3],1)::(D.take q) := by
    rw [show q+3-2 = q+1 by omega]; rfl
  rw [this,optMap_none]
  · rfl
  have n1 : ¬ fromEnd t (l+1) < 1 := by omega
  have h0 : (List.head? t).getD 0 = 0 := by rw [← List.headD_eq_head?_getD]; exact h0
  simp only [ap,optMap,apEntry,ea,h0,h1,n1,List.headD_eq_head?_getD]
  simp
theorem case_rR (h : base <+: P) (e : P.length+1 = n+2) (n3 : 3 ≤ n) : Raw.case (P++[rR n]) = .del :=
  del_two (j:=n+1) h (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega) (by omega) (by simp) (by simp; omega)
theorem case_aR (h : base <+: P) (e : P.length+1 = n+2) (n3 : 3 ≤ n) : Raw.case (P++[aR n]) = .del :=
  del_two (j:=n) h (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega) (by omega) (by simp) (by simp; omega)
theorem case_bR (e : P.length+1 = n) (n3 : 3 ≤ n) : Raw.case (P++[sR n]++[kR n,aR n]++[bR n]) = .del := by
  refine case_del (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) ?_
  rw [last_call (i:=n) (j:=n+1) (by simp only [List.length_append,List.length_cons,List.length_nil]; omega) (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega)
    (by simp only [List.length_append,List.length_cons,List.length_nil]; omega)]
  have : ((P++[sR n]++[kR n,aR n]).drop (n-1)).take (n+1-n) = [sR n] := by
    rw [List.append_assoc,List.drop_left' (by omega),Nat.add_sub_cancel_left]; rfl
  rw [this,optMap_none]
  · rfl
  have a1 : 1 < n := by omega
  have z : n ≠ 0 := by omega
  have z1 : 1 ≠ n := by omega
  simp [ap,optMap,apEntry,fromEnd,a1,z,z1]

/-- `k` blocks of three rows, not completed. -/
def rawT : ℕ → Pat
  | 0 => base
  | k+1 => rawT k++[sR (3*k+3),kR (3*k+3),rR (3*k+3)]
/-- `k` blocks of four rows, completed. -/
def comT : ℕ → Pat
  | 0 => base
  | k+1 => comT k++[sR (4*k+3),kR (4*k+3),aR (4*k+3),bR (4*k+3)]
theorem rawT_len : ∀ k, (rawT k).length = 3*k+2
  | 0 => rfl
  | k+1 => by rw [rawT,List.length_append,rawT_len k]; simp only [List.length_cons,List.length_nil]; omega
theorem comT_len : ∀ k, (comT k).length = 4*k+2
  | 0 => rfl
  | k+1 => by rw [comT,List.length_append,comT_len k]; simp only [List.length_cons,List.length_nil]; omega
theorem rawT_base : ∀ k, base <+: rawT k
  | 0 => List.prefix_rfl
  | k+1 => (rawT_base k).trans (List.prefix_append ..)
theorem comT_base : ∀ k, base <+: comT k
  | 0 => List.prefix_rfl
  | k+1 => (comT_base k).trans (List.prefix_append ..)

/-! ### Completion -/

theorem comp_nil (X : Pat) (i : ℕ) : comp X i [] = X := by simp [comp]
theorem full_triv {r : Row × ℕ} (e : X[i]? = some r) (t : Triv X r) : fullcomp X (i+1) = X := by
  unfold fullcomp
  rw [Nat.add_sub_cancel,e]
  unfold Triv at t
  dsimp only
  rw [t]; exact comp_nil _ _
theorem full_sR (h : base <+: X) (e : X[i]? = some (sR n)) : fullcomp X (i+1) = X := by
  obtain ⟨D,rfl⟩ := h
  unfold fullcomp
  rw [Nat.add_sub_cancel,e]
  have : (base++D).getD 1 ([],0) = ([0,1,2,3],1) := rfl
  have ch : chainXs (base++D) 1 2 2 = [2,1] := by
    rw [chainXs,if_pos (by omega),show 2-1 = 1 from rfl,this,show fromEnd (([0,1,2,3],1) : Row × ℕ).1 3 = 1 from rfl,chainXs,if_neg (by omega)]
  dsimp only
  rw [show ([0,1,2,n,n+1] : List ℕ).getD (2-1) 0 = 1 from rfl,show ([0,1,2,n,n+1] : List ℕ).getD 2 0 = 2 from rfl,ch]
  exact comp_nil _ _
theorem full_rR (P D : Pat) (e : P.length+1 = n) (n3 : 3 ≤ n) :
    fullcomp (P++[sR n,kR n,rR n]++D) (n+2) = P++[sR n,kR n,aR n,bR n]++D.map fun r => (r.1.map (fun x => if n+2 < x then x+1 else x),r.2) := by
  subst e
  have g0 : (P++[sR (P.length+1),kR (P.length+1),rR (P.length+1)]++D)[P.length+1+2-1]? = some (rR (P.length+1)) := by
    rw [List.append_assoc,List.getElem?_append_right (by omega)]; simp
  have g1 : (P++[sR (P.length+1),kR (P.length+1),rR (P.length+1)]++D).getD (P.length+1) ([],0) = kR (P.length+1) := by
    rw [List.getD_eq_getElem?_getD,List.append_assoc,List.getElem?_append_right (by omega)]; simp [show P.length+1-P.length = 1 by omega]
  have g2 : (P++[sR (P.length+1),kR (P.length+1),rR (P.length+1)]++D).getD (P.length+1-1) ([],0) = sR (P.length+1) := by
    rw [List.getD_eq_getElem?_getD,List.append_assoc,List.getElem?_append_right (by omega)]; simp
  have ch : chainXs (P++[sR (P.length+1),kR (P.length+1),rR (P.length+1)]++D) 2 (P.length+1+1) (P.length+1+1) = [P.length+1+1,P.length+1,2] := by
    obtain ⟨q,hq⟩ : ∃ q, P.length = q+1 := ⟨P.length-1,by omega⟩
    rw [chainXs,if_pos (by omega),Nat.add_sub_cancel,g1]
    rw [show fromEnd (kR (P.length+1)).1 3 = P.length+1 by simp [fromEnd],chainXs,if_pos (by omega),g2]
    rw [show fromEnd (sR (P.length+1)).1 3 = 2 by simp [fromEnd],hq,chainXs,if_neg (by omega)]
  unfold fullcomp
  rw [g0]
  dsimp only
  rw [show ([0,2,P.length+1+1,P.length+1+2,P.length+1+3] : List ℕ).getD (2-1) 0 = 2 from rfl,show ([0,2,P.length+1+1,P.length+1+2,P.length+1+3] : List ℕ).getD 2 0 = P.length+1+1 from rfl,ch]
  unfold comp
  have tk : (P++[sR (P.length+1),kR (P.length+1),rR (P.length+1)]++D).take (P.length+1+2-1) = P++[sR (P.length+1),kR (P.length+1)] := by
    rw [show P++[sR (P.length+1),kR (P.length+1),rR (P.length+1)]++D = (P++[sR (P.length+1),kR (P.length+1)])++(rR (P.length+1)::D) by simp,List.take_left' (by simp)]
  have dr : (P++[sR (P.length+1),kR (P.length+1),rR (P.length+1)]++D).drop (P.length+1+2) = D := by
    rw [List.drop_left' (by simp)]
  dsimp only
  rw [g0,tk,dr]
  simp [List.range_succ,List.range']

/-- `m` completed blocks from row `o` on, and two successors. -/
def tailT : ℕ → ℕ → Pat
  | 0,o => [sR o,sR (o+1)]
  | m+1,o => [sR o,kR o,aR o,bR o]++tailT m (o+4)
theorem tailT_shift : ∀ m o, i < o → 2 ≤ i → (tailT m o).map (fun r : Row × ℕ => (r.1.map (fun x => if i < x then x+1 else x),r.2)) = tailT m (o+1)
  | 0,o,h,h2 => by
    have a : ¬ i < 1 := by omega
    have b : ¬ i < 2 := by omega
    have c : i < o+1 := by omega
    have d : i < o+1+1 := by omega
    simp [tailT,h,b,c,d]; omega
  | m+1,o,h,h2 => by
    have b : ¬ i < 2 := by omega
    have c0 : i < o+1 := by omega
    have c1 : i < o+2 := by omega
    have c2 : i < o+3 := by omega
    have c3 : i < o+4 := by omega
    rw [tailT,tailT,List.map_append,tailT_shift m (o+4) (by omega) h2]
    simp [h,b,c0,c1,c2,c3]; omega
theorem comT_tail : ∀ m k, comT k++tailT m (4*k+3) = comT (k+m)++[sR (4*(k+m)+3),sR (4*(k+m)+4)]
  | 0,_ => rfl
  | m+1,k => by
    rw [tailT,← List.append_assoc,show comT k++[sR (4*k+3),kR (4*k+3),aR (4*k+3),bR (4*k+3)] = comT (k+1) from rfl,show 4*k+3+4 = 4*(k+1)+3 by ring,comT_tail m (k+1),
      show k+1+m = k+(m+1) by ring]

theorem sweep_blocks (C : Pat) : ∀ j m, rawT j <+: C → (RawStableSweep.schedule C (3*j+2)).foldl (fun X i => fullcomp X (i+1)) (rawT j++tailT m (3*j+3)) = comT j++tailT m (4*j+3)
  | 0,m,h => by
    obtain ⟨D,rfl⟩ := h
    have : RawStableSweep.schedule (rawT 0++D) (3*0+2) = [] := by
      have a : (rawT 0++D).getD 0 ([],0) = ([0,1,2],1) := rfl
      have b : (rawT 0++D).getD 1 ([],0) = ([0,1,2,3],1) := rfl
      rw [RawStableSweep.schedule_succ,RawStableSweep.schedule_succ,a,b]; rfl
    rw [this]; rfl
  | j+1,m,h => by
    have h' : rawT j <+: C := (List.prefix_append _ _).trans h
    obtain ⟨D,rfl⟩ := h
    have len := rawT_len j
    have g : ∀ q (hq : q < 3), (rawT (j+1)++D).getD (3*j+2+q) ([],0) = [sR (3*j+3),kR (3*j+3),rR (3*j+3)][q] := fun q hq => by
      rw [rawT,List.append_assoc,List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,List.getElem?_append_left (by simpa using hq),
        List.getElem?_eq_getElem (by simpa using hq)]; rfl
    rw [show 3*(j+1)+2 = 3*j+2+1+1+1 by ring,RawStableSweep.schedule_succ,RawStableSweep.schedule_succ,RawStableSweep.schedule_succ,
      show (rawT (j+1)++D).getD (3*j+2+1+1) ([],0) = rR (3*j+3) from g 2 (by omega),show (rawT (j+1)++D).getD (3*j+2+1) ([],0) = kR (3*j+3) from g 1 (by omega),
      show (rawT (j+1)++D).getD (3*j+2) ([],0) = sR (3*j+3) from g 0 (by omega)]
    rw [suit_r,suit_k,suit_s]
    simp only [if_true,Bool.false_eq_true,if_false,List.nil_append,List.cons_append,List.foldl_cons]
    rw [show 3*j+2+1+1+1 = 3*j+3+2 by ring,rawT,full_rR _ _ (by omega) (by omega),tailT_shift _ _ (by omega) (by omega)]
    rw [full_sR ((rawT_base j).trans (by rw [List.append_assoc]; exact List.prefix_append ..)) (n:=3*j+3)
      (by rw [List.append_assoc,List.getElem?_append_right (by omega),len]; simp)]
    have := sweep_blocks (rawT (j+1)++D) j (m+1) h'
    rw [comT,List.append_assoc (comT j),List.append_assoc (rawT j)]
    exact this
/-- **The completed form** of `k` blocks and two successors. -/
theorem completed_blocks (k : ℕ) : completed (rawT k++[sR (3*k+3),sR (3*k+4)]) = comT k++[sR (4*k+3),sR (4*k+4)] := by
  have len := rawT_len k
  have b := (rawT_base k).trans (List.prefix_append _ [sR (3*k+3),sR (3*k+4)])
  change (RawStableSweep.schedule _ _).foldl _ _ = _
  rw [List.length_append,len,show 3*k+2+[sR (3*k+3),sR (3*k+4)].length = 3*k+2+1+1 from rfl,RawStableSweep.schedule_succ,RawStableSweep.schedule_succ]
  have g1 : (rawT k++[sR (3*k+3),sR (3*k+4)])[3*k+2+1]? = some (sR (3*k+4)) := by rw [List.getElem?_append_right (by omega),len]; simp
  have g0 : (rawT k++[sR (3*k+3),sR (3*k+4)])[3*k+2]? = some (sR (3*k+3)) := by rw [List.getElem?_append_right (by omega),len]; simp
  rw [List.getD_eq_getElem?_getD,g1,List.getD_eq_getElem?_getD,g0]
  rw [Option.getD_some,Option.getD_some,suit_s,suit_s]
  simp only [if_true,List.cons_append,List.nil_append,List.foldl_cons]
  rw [full_sR b g1,full_sR b g0]
  exact sweep_blocks _ k 0 (List.prefix_append ..)

open OmegaLinedSeeds (rowSyntax)
/-! ## The ranks -/

theorem valid_snoc (v : Valid P) {r : Row × ℕ} (h : RowAt (P.length+1) r) : Valid (P++[r]) := by
  refine ⟨v.starts.trans (List.prefix_append ..),fun i l => ?_⟩
  rw [List.length_append,List.length_singleton] at l
  rcases (show i < P.length ∨ i = P.length by omega) with q|rfl
  · rw [List.getElem_append_left q]; exact v.rows i q
  · rw [List.getElem_append_right le_rfl]; simpa using h
theorem at_sR (h : 3 ≤ n) : RowAt n (sR n) := rowSyntax_iff.mp (by simp [rowSyntax,fromEnd]; omega)
theorem at_kR : RowAt (n+1) (kR n) := rowSyntax_iff.mp (by simp [rowSyntax,fromEnd])
theorem at_rR (h : 3 ≤ n) : RowAt (n+2) (rR n) := rowSyntax_iff.mp (by simp [rowSyntax,fromEnd]; omega)
theorem valid_base : Valid base := valid_iff_syntax.mpr (by decide)
theorem rawT_valid : ∀ k, Valid (rawT k)
  | 0 => valid_base
  | k+1 => by
    have l := rawT_len k
    have a := valid_snoc (rawT_valid k) (r:=sR (3*k+3)) (by rw [l]; exact at_sR (by omega))
    have b := valid_snoc a (r:=kR (3*k+3)) (by rw [List.length_append,List.length_singleton,l]; exact at_kR)
    have c := valid_snoc b (r:=rR (3*k+3)) (by rw [List.length_append,List.length_append,List.length_singleton,List.length_singleton,l]; exact at_rR (by omega))
    simpa [rawT] using c
theorem rawT_two (k : ℕ) : Valid (rawT k++[sR (3*k+3),sR (3*k+4)]) := by
  have l := rawT_len k
  have a := valid_snoc (rawT_valid k) (r:=sR (3*k+3)) (by rw [l]; exact at_sR (by omega))
  have b := valid_snoc a (r:=sR (3*k+4)) (by rw [List.length_append,List.length_singleton,l]; exact at_sR (by omega))
  simpa using b
/-- A stable tape is its own completed form. -/
theorem completed_id (s : Stable P) : completed P = P := by
  have : ∀ is : List ℕ, (∀ i ∈ is, i < P.length ∧ suitable (P.getD i ([],0)).1 = true) → is.foldl (fun X i => fullcomp X (i+1)) P = P := by
    intro is
    induction is with
    | nil => exact fun _ => rfl
    | cons i is ih =>
      intro q
      obtain ⟨l,g⟩ := q i List.mem_cons_self
      rw [List.getD_eq_getElem _ _ l] at g
      have t := s [] P[i] (List.getElem_mem l) g
      rw [List.append_nil] at t
      rw [List.foldl_cons,full_triv (List.getElem?_eq_getElem l) t]
      exact ih fun j m => q j (List.mem_cons_of_mem _ m)
  exact this _ fun i m => by
    have m := List.mem_filter.mp m
    exact ⟨List.mem_range.mp (List.mem_reverse.mp m.1),m.2⟩

theorem rank_two (h : base <+: P) (e : P.length+1 = n) (r : HasRankRaw P a) : HasRankRaw (P++[sR n,sR (n+1)]) (a+1+1) := by
  have e1 : (P++[sR n]).length+1 = n+1 := by rw [List.length_append,List.length_singleton,e]
  have s1 : HasRankRaw (P++[sR n]) (a+1) := .succ (case_sR h e) (by rwa [List.dropLast_concat])
  have := HasRankRaw.succ (case_sR (h.trans (List.prefix_append _ [sR n])) e1) (by rwa [List.dropLast_concat])
  simpa using this
theorem comT_rank : ∀ k, HasRankRaw (comT k) ((2*k : ℕ) : O)
  | 0 => by simpa using HasRankRaw.zero (p:=comT 0) rfl
  | k+1 => by
    have l := comT_len k
    have b := comT_base k
    have two := rank_two (n:=4*k+3) b (by omega) (comT_rank k)
    have st := completed_stable (rawT_two k)
    rw [completed_blocks] at st
    obtain ⟨c,q⟩ := case_kR (P:=comT k) (n:=4*k+3) (by omega) (by omega)
    have m : M (comT k++[sR (4*k+3)]++[kR (4*k+3)]) = some (comT k++[sR (4*k+3),sR (4*k+4)]) := by
      unfold M
      rw [q,Option.map_some]
      rw [show comT k++[sR (4*k+3)]++[sR (4*k+3+1)] = comT k++[sR (4*k+3),sR (4*k+4)] by simp]
      exact congrArg some (completed_id st)
    have r1 := HasRankRaw.trans c m two
    have r2 : HasRankRaw (comT k++[sR (4*k+3)]++[kR (4*k+3)]++[aR (4*k+3)]) _ :=
      .del (case_aR (b.trans (by rw [List.append_assoc]; exact List.prefix_append ..)) (by simp only [List.length_append,List.length_singleton]; omega) (by omega)) (by rw [List.dropLast_concat]; exact r1)
    have r3 : HasRankRaw (comT k++[sR (4*k+3)]++[kR (4*k+3),aR (4*k+3)]++[bR (4*k+3)]) _ :=
      .del (case_bR (by omega) (by omega)) (by rw [List.dropLast_concat]; simpa using r2)
    have e : ((2*(k+1) : ℕ) : O) = ((2*k : ℕ) : O)+1+1 := by push_cast; rw [mul_add,mul_one,add_assoc]; norm_num
    rw [e]
    simpa [comT] using r3
theorem rawT_rank (k : ℕ) : HasRankRaw (rawT (k+1)) ((2*(k+1) : ℕ) : O) := by
  have l := rawT_len k
  have b := rawT_base k
  have two := rank_two (n:=4*k+3) (comT_base k) (by rw [comT_len]) (comT_rank k)
  obtain ⟨c,q⟩ := case_kR (P:=rawT k) (n:=3*k+3) (by omega) (by omega)
  have m : M (rawT k++[sR (3*k+3)]++[kR (3*k+3)]) = some (comT k++[sR (4*k+3),sR (4*k+4)]) := by
    unfold M
    rw [q,Option.map_some,← completed_blocks]
    simp only [List.append_assoc]; rfl
  have r1 := HasRankRaw.trans c m two
  have r2 : HasRankRaw (rawT k++[sR (3*k+3)]++[kR (3*k+3)]++[rR (3*k+3)]) _ :=
    .del (case_rR (b.trans (by rw [List.append_assoc]; exact List.prefix_append ..)) (by simp only [List.length_append,List.length_singleton]; omega) (by omega)) (by rw [List.dropLast_concat]; exact r1)
  have e : ((2*(k+1) : ℕ) : O) = ((2*k : ℕ) : O)+1+1 := by push_cast; rw [mul_add,mul_one,add_assoc]; norm_num
  rw [e]
  simpa [rawT] using r2

/-! ### The limit -/

/-- Entries from 3 on moved by `d`. -/
def sh (d : ℕ) (r : Row × ℕ) : Row × ℕ := (r.1.map fun x => if x < 3 then x else x+d,r.2)
theorem rawT_add (k : ℕ) : ∀ j, rawT k++((rawT j).drop 2).map (sh (3*k)) = rawT (k+j)
  | 0 => by simp [rawT,base]
  | j+1 => by
    have l := rawT_len j
    rw [rawT,List.drop_append_of_le_length (by omega),List.map_append,← List.append_assoc,rawT_add k j,← Nat.add_assoc,rawT]
    congr 1
    have a0 : ¬ 3*j+3 < 3 := by omega
    have a1 : ¬ 3*j+3+1 < 3 := by omega
    have a2 : ¬ 3*j+3+2 < 3 := by omega
    have a3 : ¬ 3*j+3+3 < 3 := by omega
    simp [sh,a0,a1,a2,a3]; omega
theorem step_rawT (k : ℕ) : Estep 3 (rawT k) = some (rawT (k+k)) := by
  have l := rawT_len k
  unfold Estep
  rw [last_call (i:=3) (j:=(rawT k).length+1) (by omega) (by simp) (by simp [fromEnd]) (by simp [fromEnd]) (by omega) le_rfl]
  rw [List.take_of_length_le (by rw [List.length_drop]; omega),show 3-1 = 2 from rfl,← rawT_add k k]
  rw [optMap_eq_map (g:=sh (3*k))]
  · rfl
  intro r m
  have key : ∀ x ∈ r.1, x ≤ (rawT k).length+1 := fun x hx => by
    obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem (List.mem_of_mem_drop m)
    have rw' := (rawT_valid k).rows i hi
    exact (rw'.entry_le hx).trans (by omega)
  have : ap r.1 [3,(rawT k).length+1,(rawT k).length+2] 1 = some (r.1.map fun x => if x < 3 then x else x+3*k) := by
    unfold ap
    rw [if_neg (by simp [fromEnd])]
    refine optMap_eq_map fun x hx => ?_
    have q := key x hx
    have n1 : ¬ (rawT k).length+1 < x := by omega
    by_cases x3 : x < 3
    · simp [apEntry,fromEnd,n1,x3]
    · simp [apEntry,fromEnd,n1,x3]; omega
  rw [this]; rfl
theorem iter_rawT : ∀ m k, 1 ≤ k → Eiter 3 m (rawT k) = some (rawT (k*2^m))
  | 0,k,_ => by simp [Eiter]
  | m+1,k,h => by
    rw [Eiter,step_rawT k,Option.bind_some,iter_rawT m (k+k) (by omega)]
    congr 2; rw [pow_succ]; ring
/-- **The root**: six rows. -/
def limR : Pat := rawT 1++[([0,1,2,3,6,7],3)]
theorem limR_eq : limR = [([0,1,2],1),([0,1,2,3],1),([0,1,2,3,4],2),([3,4,5],1),([0,2,4,5,6],2),([0,1,2,3,6,7],3)] := rfl
theorem limR_call (m : ℕ) : rawStep limR m = some (rawT (2^(m+1))) := by
  have c : Raw.case limR = .limit := by decide +kernel
  simp only [rawStep,c]
  have := iter_rawT (m+1) 1 le_rfl
  rw [one_mul] at this
  rw [← this]; rfl
/-- **Its rank is `ω`.** -/
theorem limR_rank : HasRankRaw limR ω := by
  have c : Raw.case limR = .limit := by decide +kernel
  have r := HasRankRaw.lim (p:=limR) (fun m => ((2*2^(m+1) : ℕ) : O)) (fun m => rawT (2^(m+1))) c
    (fun m => by have := limR_call m; simpa only [rawStep,c] using this)
    (fun m => by obtain ⟨q,hq⟩ := Nat.exists_eq_succ_of_ne_zero (pow_ne_zero (m+1) (two_ne_zero (α:=ℕ))); rw [hq]; exact rawT_rank q)
  have e : (⨆ m, ((2*2^(m+1) : ℕ) : O)) = ω := by
    apply le_antisymm
    · exact Ordinal.iSup_le fun m => (natCast_lt_omega0 _).le
    · refine omega0_le.mpr fun n => ?_
      refine le_trans ?_ (Ordinal.le_iSup _ n)
      have : n < 2^n := Nat.lt_two_pow_self
      exact_mod_cast (by rw [pow_succ]; omega : n ≤ 2*2^(n+1))
  rwa [e] at r
theorem limR_valid : Valid limR := valid_iff_syntax.mpr (by decide +kernel)
theorem limR_unstable : ¬ Stable limR := fun s => absurd ((stableOK_iff limR_valid).mpr s) (by decide +kernel)

theorem walk_reaches : ∀ {xs : List ℕ} {P : Pat}, walk rawStep P xs = some Q → Reaches P Q
  | [],P,h => by obtain rfl := Option.some.inj h; exact .refl _
  | i::xs,P,h => by obtain ⟨R,e,h⟩ := Option.bind_eq_some_iff.mp h; exact (Reaches.call ⟨i,e⟩).trans (walk_reaches h)
theorem reaches_valid (v : Valid P) (w : Reaches P Q) : Valid Q := by
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact v
  | head e _ ih => obtain ⟨_,e⟩ := e; exact raw_call_valid ih e

/-! ## The scan is wrong at this root -/

/-- An address in the first child, and one in the second. -/
def adA : List ℕ := [0,0,0]
def adB : List ℕ := 1::List.replicate 12 0
def adC : List ℕ := 1::List.replicate 13 0
theorem comT_succ (k : ℕ) : HasRankRaw (comT k++[sR (4*k+3)]) (((2*k : ℕ) : O)+1) :=
  .succ (case_sR (comT_base k) (by rw [comT_len])) (by rw [List.dropLast_concat]; exact comT_rank k)
theorem name_A : Names limR adA ((3 : ℕ) : O) := by
  refine ⟨comT 1++[sR 7]++[sR 8],by decide +kernel,by decide +kernel,?_⟩
  rw [List.dropLast_concat]
  have := comT_succ 1
  rwa [show ((2*1 : ℕ) : O)+1 = ((3 : ℕ) : O) by norm_num] at this
theorem name_B : Names limR adB ((3 : ℕ) : O) := by
  refine ⟨comT 1++[sR 7]++[sR 8],by decide +kernel,by decide +kernel,?_⟩
  rw [List.dropLast_concat]
  have := comT_succ 1
  rwa [show ((2*1 : ℕ) : O)+1 = ((3 : ℕ) : O) by norm_num] at this
theorem name_C : Names limR adC ((2 : ℕ) : O) := by
  refine ⟨comT 1++[sR 7],by decide +kernel,by decide +kernel,?_⟩
  rw [List.dropLast_concat]
  simpa using comT_rank 1
/-- **The old comparison fails at a valid ranked root**: `adC` names 2 and `adA` names 3, and the scan does not say that the first is earlier. -/
theorem scan_misses : BOPath.earlier limR adC adA = false ∧ BOPath.earlier limR adA adC = false := by decide +kernel
/-- **Two addresses of the same tape**, name 3 for both, and the scan says that the first is earlier. -/
theorem scan_false_less : BOPath.earlier limR adA adB = true ∧ walk rawStep limR adA = walk rawStep limR adB := by decide +kernel
/-- **Stability cannot be left out** of the comparison for names of one root. -/
theorem stable_needed : ∃ P, Valid P ∧ HasRankRaw P ω ∧ P.length = 6 ∧
    (∃ xs ys, ∃ a b : O, Names P xs a ∧ Names P ys b ∧ a < b ∧ BOPath.earlier P xs ys = false) ∧ ∃ xs ys, ∃ a : O, Names P xs a ∧ Names P ys a ∧ BOPath.earlier P xs ys = true :=
  ⟨limR,limR_valid,limR_rank,rfl,⟨adC,adA,_,_,name_C,name_A,by exact_mod_cast (by omega : 2 < 3),scan_misses.1⟩,adA,adB,_,name_A,name_B,scan_false_less.1⟩
/-- **Two tapes of this cone, the shorter with the greater rank**: 14 rows and rank 8, 15 rows and rank 7. -/
theorem rows_not_rank : ∃ U W, Reaches limR U ∧ Reaches limR W ∧ U.length = 14 ∧ W.length = 15 ∧ HasRankRaw U ((8 : ℕ) : O) ∧ HasRankRaw W ((7 : ℕ) : O) := by
  refine ⟨rawT 4,comT 3++[sR 15],walk_reaches (xs:=[1]) (by decide +kernel),walk_reaches (xs:=[1,0,0,0]) (by decide +kernel),rfl,rfl,rawT_rank 3,?_⟩
  have := comT_succ 3
  rwa [show ((2*3 : ℕ) : O)+1 = ((7 : ℕ) : O) by norm_num] at this

end Unst
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
