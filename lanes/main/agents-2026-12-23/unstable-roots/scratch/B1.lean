import LogicUnity.CrossRepo.RoadCrossRootOpsCountForm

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

/-! ## A common beginning that reaches a stable tape -/

theorem scan_common : ∀ (zs : List ℕ) {P : Pat} (k : ℕ), walk rawStep P zs = some U → BOPath.scan (zs.length+k) P P (zs++xs) (zs++ys) = BOPath.scan k U U xs ys
  | [],P,k,h => by obtain rfl := Option.some.inj h; rw [List.length_nil,Nat.zero_add]; rfl
  | i::zs,P,k,h => by
    obtain ⟨R,e,h⟩ := Option.bind_eq_some_iff.mp h
    rw [List.length_cons,show zs.length+1+k = zs.length+k+1 by omega,BOPath.scan.eq_def]
    simp only [lt_irrefl,if_false,List.cons_append,e,Option.getD_some]
    exact scan_common zs k h
theorem Names.after : ∀ {zs : List ℕ} {P : Pat}, walk rawStep P zs = some U → Names P (zs++xs) a → Names U xs a
  | [],P,h,n => by obtain rfl := Option.some.inj h; exact n
  | i::zs,P,h,n => by
    obtain ⟨R,e,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨R',e',n⟩ := Names.tail n
    obtain rfl := Option.some.inj (e.symm.trans e')
    exact Names.after h n
/-- **What remains true for every valid ranked root**: the old comparison is right for two names if their common beginning reaches a stable tape. After a call by rule 2 this is always so. -/
theorem common_compare (v : Valid P) (r : Ranked P) (h : walk rawStep P zs = some U) (s : Stable U) (n : Names P (zs++xs) a) (m : Names P (zs++ys) b) :
    BOPath.earlier P (zs++xs) (zs++ys) = true ↔ a < b := by
  have w := walk_reaches h
  have q : Ready U := ⟨reaches_valid v w,s,w.ranked r⟩
  unfold BOPath.earlier
  rw [show (zs++xs).length+(zs++ys).length = zs.length+(zs.length+xs.length+ys.length) by simp only [List.length_append]; omega,scan_common zs _ h]
  exact BOPath.Successor.scan_iff q q (.inl List.prefix_rfl) (Names.after h n) (Names.after h m) (by omega)

/-! ## The two parts of a cone -/

/-- **Every tape of the cone is stable, or no call by rule 2 leads to it.** -/
theorem stable_or_early (v : Valid P) (w : Reaches P Q) : Stable Q ∨ Relation.ReflTransGen BeforeM Q P := by
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact .inr .refl
  | @head Q R e w ih =>
    have vr := reaches_valid v w
    rcases ih with s|g
    · exact .inl (raw_stable vr s e)
    · by_cases c : Raw.case R = .M
      · obtain ⟨i,e⟩ := e
        have m := (show i = 0 ∧ M R = some Q by simpa [rawStep,c] using e).2
        exact .inl (RawStableSweep.M_stabilizes vr m)
      · exact .inr (.head ⟨e,c⟩ g)
/-- **No unstable limit tape in the cone.** -/
def Tame (P : Pat) : Prop := ∀ Q, Reaches P Q → Raw.case Q = .limit → Stable Q
theorem Tame.step (t : Tame P) (w : Reaches P Q) : Tame Q := fun _ h => t _ (w.trans h)
theorem stable_reaches (v : Valid P) (s : Stable P) (w : Reaches P Q) : Stable Q := by
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact s
  | head e w ih => exact raw_stable (reaches_valid v w) ih e
theorem stable_tame (v : Valid P) (s : Stable P) : Tame P := fun _ w _ => stable_reaches v s w
/-- **The unstable tapes of such a cone are prefixes of the root.** -/
theorem Tame.prefix (v : Valid P) (t : Tame P) (w : Reaches P Q) (u : ¬ Stable Q) : Q <+: P := by
  induction w using Relation.ReflTransGen.head_induction_on with
  | refl => exact List.prefix_rfl
  | @head Q R e w ih =>
    have vr := reaches_valid v w
    have ur : ¬ Stable R := fun s => u (raw_stable vr s e)
    obtain ⟨i,e⟩ := e
    cases c : Raw.case R with
    | zero => simp [rawStep,c] at e
    | limit => exact absurd (t R w c) ur
    | M => exact absurd (RawStableSweep.M_stabilizes vr (show i = 0 ∧ M R = some Q by simpa [rawStep,c] using e).2) u
    | del | successor =>
      have := (show i = 0 ∧ R.dropLast = Q by simpa [rawStep,c] using e).2
      exact this ▸ (List.dropLast_prefix R).trans (ih ur)
theorem limit_last (c : Raw.case Q = .limit) : ∃ t l, Q.getLast? = some (t,l) ∧ t.length = 6 ∧ t.take 3 = [0,1,2] := by
  unfold Raw.case at c
  split at c
  · cases c
  split at c
  · cases c
  unfold kind at c
  split at c
  · cases c
  split at c
  · cases c
  · rename_i t l e
    split at c
    · rename_i h; exact ⟨t,l,e,h.2.1,h.1⟩
    · split at c <;> cases c
theorem dropLast_unstable (c : Raw.case Q = .limit) (u : ¬ Stable Q) : ¬ Stable Q.dropLast := by
  intro s
  obtain ⟨t,l,e⟩ := limit_last c
  have q : Q = Q.dropLast++[(t,l)] := (List.dropLast_append_getLast? _ (by rw [e.1]; rfl)).symm
  refine u fun D r m g => ?_
  rw [q] at m
  rcases List.mem_append.mp m with m|m
  · have := s ([(t,l)]++D) r m g
    rwa [← List.append_assoc,← q] at this
  · rw [List.mem_singleton.mp m] at g
    simp [suitable,e.2.1] at g
theorem optMap_len {α β : Type} {f : α → Option β} {l : List α} {l' : List β} (h : optMap f l = some l') : l'.length = l.length := (optMap_rel f h).length_eq.symm
theorem limit_entry {t : Row} (ra : RowAt n (t,l)) (h : t.length = 6 ∧ t.take 3 = [0,1,2]) : 1 ≤ fromEnd t 3 ∧ fromEnd t 3 + 1 ≤ n := by
  have inc := ra.increasing
  have own := ra.own
  match t,h with
  | [p,q,r,x,y,z],h =>
    simp only [List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] at h
    simp [RawOrderedCopy.Increasing,fromEnd] at inc own ⊢
    omega
theorem Estep_grows (h : P.length ≠ 1) (a1 : 1 ≤ i) (a2 : i ≤ P.length) (e : Estep i P = some Q) : P.length < Q.length := by
  unfold Estep at e
  rw [last_call (i:=i) (j:=P.length+1) h (by simp) (by simp [fromEnd]) (by simp [fromEnd]) a1 le_rfl] at e
  obtain ⟨l,q,rfl⟩ := Option.map_eq_some_iff.mp e
  have := optMap_len q
  rw [List.length_take,List.length_drop] at this
  rw [List.length_append]; omega
/-- **One unstable limit tape in the cone gives infinitely many unstable tapes.** -/
theorem unstable_infinite (v : Valid P) (w : Reaches P Q) (c : Raw.case Q = .limit) (u : ¬ Stable Q) : {R | Reaches P R ∧ ¬ Stable R}.Infinite := by
  have vq := reaches_valid v w
  have ex : ∀ m, ∃ R, E Q (m+1) = some R := fun m => by
    obtain ⟨R,e,_⟩ := required_valid_call vq (i:=m) (.inl c)
    exact ⟨R,by simpa [rawStep,c] using e⟩
  choose f hf using ex
  have st : ∀ m, rawStep Q m = some (f m) := fun m => by simpa [rawStep,c] using hf m
  have vf := fun m => raw_call_valid vq (st m)
  have un : ∀ m, ¬ Stable (f m) := fun m s => dropLast_unstable c u (stable_prefix (vf m) s (RawPersistentPrefix.expansion_preserves (hf m)))
  have size := case_nonzero_size vq (by rw [c]; decide)
  have mono : StrictMono fun m => (f m).length := strictMono_nat_of_lt_succ fun m => by
    have e := hf (m+1)
    rw [show m+1+1 = (m+1)+1 from rfl,DotConeDescent.E_add,hf m,Option.bind_some,Eiter] at e
    obtain ⟨R,e,e'⟩ := Option.bind_eq_some_iff.mp e
    obtain rfl := Option.some.inj e'
    have big : Q.dropLast.length ≤ (f m).length := (RawPersistentPrefix.expansion_preserves (hf m)).length_le
    rw [List.length_dropLast] at big
    obtain ⟨t,l,g,g'⟩ := limit_last c
    have g2 : Q[Q.length-1]'(by omega) = (t,l) := by
      rw [List.getLast?_eq_getElem?,List.getElem?_eq_getElem (by omega)] at g; exact Option.some.inj g
    have ra := vq.rows (Q.length-1) (by omega)
    rw [g2] at ra
    have pos := limit_entry ra g'
    refine Estep_grows (by have := (vf m).base_len; omega) ?_ ?_ e
    · rw [g]; exact pos.1
    · rw [g]; have := pos.2; change fromEnd t 3 ≤ _; omega
  exact Set.infinite_of_injective_forall_mem (f:=f) (fun a b e => mono.injective (congrArg List.length e)) fun m => ⟨w.trans (.call ⟨m,st m⟩),un m⟩
/-- **Finitely many unstable tapes, or infinitely many**: which of the two holds is whether an unstable limit tape is reached. -/
theorem tame_iff (v : Valid P) : Tame P ↔ {R | Reaches P R ∧ ¬ Stable R}.Finite := by
  constructor
  · intro t
    refine Set.Finite.subset (List.finite_toSet P.inits) fun R h => ?_
    exact (List.mem_inits R P).mpr (t.prefix v h.1 h.2)
  · intro f Q w c
    by_contra u
    exact unstable_infinite v w c u f

/-- **The test**: take rows away at the rules 1 and 3 until the tape is stable or another rule applies. -/
def tameB : ℕ → Pat → Bool
  | 0,P => stableOK P
  | n+1,P => stableOK P || match Raw.case P with
    | .limit => false
    | .zero => true
    | .M => true
    | .del => tameB n P.dropLast
    | .successor => tameB n P.dropLast
theorem case_zero_stable (v : Valid P) (c : Raw.case P = .zero) : Stable P := by
  have : P.length = 2 := by
    by_contra h
    unfold Raw.case at c
    rw [if_neg h] at c
    split at c
    · cases c
    unfold kind at c
    rw [if_neg h] at c
    split at c
    · cases c
    split at c
    · cases c
    split at c <;> cases c
  have e : P = base := (v.starts.eq_of_length (by rw [this]; rfl)).symm
  exact (stableOK_iff v).mp (by rw [e]; decide)
theorem tame_drop (e : rawStep P 0 = some Q) (one : ∀ i R, rawStep P i = some R → R = Q) (nl : Raw.case P ≠ .limit) : Tame P ↔ Tame Q := by
  refine ⟨fun t => t.step (.call ⟨0,e⟩),fun t R w c => ?_⟩
  rcases Relation.ReflTransGen.cases_tail w with h|⟨S,w,i,s⟩
  · exact absurd (h ▸ c) nl
  · exact t R (one i S s ▸ w) c
theorem tameB_spec : ∀ n {P : Pat}, Valid P → P.length ≤ n+2 → (tameB n P = true ↔ Tame P)
  | 0,P,v,l => by
    have : Raw.case P = .zero := by unfold Raw.case; rw [if_pos (by have := v.base_len; omega)]
    have s := case_zero_stable v this
    exact iff_of_true ((stableOK_iff v).mpr s) (stable_tame v s)
  | n+1,P,v,l => by
    by_cases s : Stable P
    · exact iff_of_true (by rw [tameB,(stableOK_iff v).mpr s,Bool.true_or]) (stable_tame v s)
    have sb : stableOK P = false := Bool.eq_false_iff.mpr fun h => s ((stableOK_iff v).mp h)
    have down : Raw.case P = .del ∨ Raw.case P = .successor → (tameB n P.dropLast = true ↔ Tame P) := fun c => by
      have e : rawStep P 0 = some P.dropLast := by rcases c with c|c <;> simp [rawStep,c]
      have nl : Raw.case P ≠ .limit := by rcases c with c|c <;> rw [c] <;> decide
      rw [tame_drop e (fun i R h => by rcases c with c|c <;> · simp [rawStep,c] at h; exact h.2.symm) nl]
      exact tameB_spec n (raw_call_valid v e) (by rw [List.length_dropLast]; omega)
    cases c : Raw.case P with
    | zero => exact absurd (case_zero_stable v c) s
    | limit =>
      rw [tameB,sb,c]
      exact iff_of_false (by simp) fun t => s (t P (.refl _) c)
    | M =>
      rw [tameB,sb,c]
      refine iff_of_true rfl ?_
      obtain ⟨Q,m⟩ := M_exists c
      have e : rawStep P 0 = some Q := by simp [rawStep,c,m]
      exact (tame_drop e (fun i R h => by simp [rawStep,c,m] at h; exact h.2.symm) (by rw [c]; decide)).mpr
        (stable_tame (raw_call_valid v e) (RawStableSweep.M_stabilizes v m))
    | del => rw [tameB,sb,c]; exact down (.inl c)
    | successor => rw [tameB,sb,c]; exact down (.inr c)

/-- **For such roots the old comparison is right**, stable or not. -/
theorem tame_scan : ∀ (xs : List ℕ) {P : Pat} {ys : List ℕ} {k : ℕ} {a b : O}, Valid P → Ranked P → Tame P → Names P xs a → Names P ys b → xs.length+ys.length ≤ k →
    (BOPath.scan k P P xs ys = true ↔ a < b)
  | [],P,ys,k,a,b,v,r,t,n,m,h => by
    refine iff_of_false ?_ (Order.lt_succ_iff.mp (m.lt n.result.nil)).not_gt
    cases k with
    | zero => simp [BOPath.scan]
    | succ k => rw [BOPath.scan.eq_def]; simp
  | i::xs,P,ys,k,a,b,v,r,t,n,m,h => by
    by_cases s : Stable P
    · exact BOPath.Successor.scan_iff ⟨v,s,r⟩ ⟨v,s,r⟩ (.inl List.prefix_rfl) n m h
    obtain ⟨k,rfl⟩ : ∃ k', k = k'+1 := ⟨k-1,by simp only [List.length_cons] at h; omega⟩
    rw [BOPath.scan.eq_def]
    simp only [lt_irrefl,if_false]
    cases ys with
    | nil => exact iff_of_true (by simp [BOPath.drops,m.nil.1]) (after_step m n)
    | cons j ys =>
      obtain ⟨A,e,n'⟩ := n.tail
      obtain ⟨B,f,m'⟩ := m.tail
      have same : B = A := by
        cases c : Raw.case P with
        | zero => simp [rawStep,c] at e
        | limit => exact absurd (t P (.refl _) c) s
        | del | successor | M => simp [rawStep,c] at e f; simp_all
      subst same
      have w : Reaches P B := .call ⟨_,e⟩
      simpa [e,f] using tame_scan xs (raw_call_valid v e) (w.ranked r) (t.step w) n' m' (by simp only [List.length_cons] at h; omega)
theorem tame_compare (v : Valid P) (r : Ranked P) (t : tameB P.length P = true) (n : Names P xs a) (m : Names P ys b) : BOPath.earlier P xs ys = true ↔ a < b :=
  tame_scan xs v r ((tameB_spec _ v (by omega)).mp t) n m le_rfl
theorem limR_not_tame : tameB limR.length limR = false := by decide +kernel

/-! ## Without ranks -/

/-- The walk along `xs` passes a proper prefix of `Y`, or `Y` itself before its end. -/
def Through (P : Pat) (xs : List ℕ) (Y : Pat) : Prop := ∃ us ws U, xs = us++ws ∧ walk rawStep P us = some U ∧ U <+: Y ∧ (U = Y → ws ≠ [])
theorem Through.cons (e : rawStep P i = some Q) (h : Through Q xs Y) : Through P (i::xs) Y := by
  obtain ⟨us,ws,U,rfl,w,p,q⟩ := h
  exact ⟨i::us,ws,U,rfl,by simp [RawCallOrder.walk,e,w],p,q⟩
theorem Through.here (p : P <+: Y) (l : P.length < Y.length) : Through P xs Y := ⟨[],xs,P,rfl,rfl,p,fun e => absurd (congrArg List.length e) l.ne⟩
theorem nested_move (d : Nested P Q) (l : P.length < Q.length) (v : Valid Q) (s : Stable Q) (e : rawStep Q i = some R) : Nested P R := by
  have f : P <+: Q.dropLast := List.prefix_of_prefix_length_le (d.prefix l.le) (List.dropLast_prefix Q) (by rw [List.length_dropLast]; omega)
  exact .inl (f.trans (RawStablePrefixAccess.stable_step_prefix v s ⟨_,e⟩))
/-- **What the scan says without any rank**, for two valid stable nested tapes and two addresses of successor tapes `X`, `Y`: `true`, and then the walk to `X` passes a proper prefix of `Y` (or `Y` before its end);
or `false`, and then the walk to `Y` does so for `X`, or `X = Y`. -/
theorem scan_free : ∀ (k : ℕ) {P Q : Pat} {xs ys : List ℕ}, Valid P → Stable P → Valid Q → Stable Q → Nested P Q → walk rawStep P xs = some X → Raw.case X = .successor →
    walk rawStep Q ys = some Y → Raw.case Y = .successor → xs.length+ys.length ≤ k →
    (BOPath.scan k P Q xs ys = true ∧ Through P xs Y) ∨ (BOPath.scan k P Q xs ys = false ∧ (Through Q ys X ∨ X = Y))
  | 0,P,Q,xs,ys,vP,sP,vQ,sQ,d,hx,cx,hy,cy,h => by
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl : ys = [] := List.length_eq_zero_iff.mp (by omega)
    obtain rfl := Option.some.inj hx
    obtain rfl := Option.some.inj hy
    by_cases l : P.length < Q.length
    · exact .inl ⟨by simp [BOPath.scan,l],.here (d.prefix l.le) l⟩
    · refine .inr ⟨by simp [BOPath.scan]; omega,?_⟩
      rcases (not_lt.mp l).lt_or_eq with g|g
      · exact .inl (.here (d.symm.prefix g.le) g)
      · exact .inr (d.equal g.symm)
  | k+1,P,Q,xs,ys,vP,sP,vQ,sQ,d,hx,cx,hy,cy,h => by
    by_cases l : P.length < Q.length
    · rw [BOPath.scan.eq_def]; dsimp only; rw [if_pos l]
      cases ys with
      | nil => obtain rfl := Option.some.inj hy; exact .inl ⟨rfl,.here (d.prefix l.le) l⟩
      | cons j js =>
        obtain ⟨R,e,hy⟩ := Option.bind_eq_some_iff.mp hy
        have := scan_free k vP sP (raw_call_valid vQ e) (raw_stable vQ sQ ⟨_,e⟩) (nested_move d l vQ sQ e) hx cx hy cy (by simp only [List.length_cons] at h; omega)
        dsimp only
        rw [e,Option.getD_some]
        exact this.imp id fun t => ⟨t.1,t.2.imp (Through.cons e) id⟩
    rw [BOPath.scan.eq_def]; dsimp only; rw [if_neg l]
    by_cases g : Q.length < P.length
    · rw [if_pos g]
      cases xs with
      | nil => obtain rfl := Option.some.inj hx; exact .inr ⟨rfl,.inl (.here (d.symm.prefix g.le) g)⟩
      | cons i is =>
        obtain ⟨R,e,hx⟩ := Option.bind_eq_some_iff.mp hx
        have := scan_free k (raw_call_valid vP e) (raw_stable vP sP ⟨_,e⟩) vQ sQ (nested_move d.symm g vP sP e).symm hx cx hy cy (by simp only [List.length_cons] at h; omega)
        dsimp only
        rw [e,Option.getD_some]
        exact this.imp (fun t => ⟨t.1,t.2.cons e⟩) id
    rw [if_neg g]
    obtain rfl := d.equal (by omega)
    cases xs with
    | nil =>
      obtain rfl := Option.some.inj hx
      refine .inr ⟨rfl,?_⟩
      cases ys with
      | nil => exact .inr (Option.some.inj hy)
      | cons j js => exact .inl ⟨[],j::js,P,rfl,rfl,List.prefix_rfl,fun _ => by simp⟩
    | cons i is =>
      cases ys with
      | nil =>
        obtain rfl := Option.some.inj hy
        exact .inl ⟨by simp [BOPath.drops,cy],[],i::is,P,rfl,rfl,List.prefix_rfl,fun _ => by simp⟩
      | cons j js =>
        obtain ⟨A,e,hx⟩ := Option.bind_eq_some_iff.mp hx
        obtain ⟨B,f,hy⟩ := Option.bind_eq_some_iff.mp hy
        have := scan_free k (raw_call_valid vP e) (raw_stable vP sP ⟨_,e⟩) (raw_call_valid vP f) (raw_stable vP sP ⟨_,f⟩) (siblings e f) hx cx hy cy
          (by simp only [List.length_cons] at h; omega)
        dsimp only
        rw [e,f,Option.getD_some,Option.getD_some]
        exact this.imp (fun t => ⟨t.1,t.2.cons e⟩) fun t => ⟨t.1,t.2.imp (Through.cons f) id⟩
/-- **One valid stable root, ranked or not.** -/
theorem earlier_free (v : Valid P) (s : Stable P) (hx : walk rawStep P xs = some X) (cx : Raw.case X = .successor) (hy : walk rawStep P ys = some Y) (cy : Raw.case Y = .successor) :
    (BOPath.earlier P xs ys = true ∧ Through P xs Y) ∨ (BOPath.earlier P xs ys = false ∧ (Through P ys X ∨ X = Y)) :=
  scan_free _ v s v s (.inl List.prefix_rfl) hx cx hy cy le_rfl
/-- **This also needs stability**: at the root `limR` the answer is `false`, the tapes differ, and the walk to the second does not pass a prefix of the first. -/
theorem free_needs_stable : ∃ X Y, walk rawStep limR adC = some X ∧ walk rawStep limR adA = some Y ∧ Raw.case X = .successor ∧ Raw.case Y = .successor ∧
    BOPath.earlier limR adC adA = false ∧ ¬ (Through limR adA X ∨ X = Y) := by
  refine ⟨comT 1++[sR 7],comT 1++[sR 7]++[sR 8],by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,scan_misses.1,?_⟩
  rintro (⟨us,ws,U,e,w,p,q⟩|h)
  · have m : us ∈ adA.inits := (List.mem_inits _ _).mpr ⟨ws,e.symm⟩
    have all : ∀ us ∈ adA.inits, ∀ U ∈ walk rawStep limR us, ¬ U <+: comT 1++[sR 7] := by decide +kernel
    exact all us m U w p
  · exact absurd (congrArg List.length h) (by decide)

/-! ## The completed form and the rank -/

/-- The rank of a tape that needs no limit call, by running it. -/
def runRk : ℕ → Pat → Option ℕ
  | 0,_ => none
  | n+1,P => match Raw.case P with
    | .zero => some 0
    | .del => runRk n P.dropLast
    | .successor => (runRk n P.dropLast).map (·+1)
    | .M => (M P).bind (runRk n)
    | .limit => none
theorem runRk_sound : ∀ n {P : Pat} {r : ℕ}, runRk n P = some r → HasRankRaw P (r : O)
  | 0,_,_,h => by cases h
  | n+1,P,r,h => by
    rw [runRk] at h
    cases c : Raw.case P with
    | zero => rw [c] at h; obtain rfl := Option.some.inj h; simpa using HasRankRaw.zero c
    | del => rw [c] at h; exact .del c (runRk_sound n h)
    | successor =>
      rw [c] at h
      obtain ⟨q,e,rfl⟩ := Option.map_eq_some_iff.mp h
      have := HasRankRaw.succ c (runRk_sound n e)
      push_cast; exact this
    | M =>
      rw [c] at h
      obtain ⟨Q,e,h⟩ := Option.bind_eq_some_iff.mp h
      exact .trans c e (runRk_sound n h)
    | limit => rw [c] at h; cases h
def lowP : Pat := base++[([1,3,4],1),([1,3,4,5],1),([0,2,3,4,5,6],2),([0,1,2,6,7],2),([0,1,2,5,6,7,8],3)]
def lowV : Pat := lowP++[([0,1,2,3,4,5,6,7,8,9],4)]
def risP : Pat := base++[([0,3,4],1),([1,3,4,5],1),([0,1,2,5,6],2),([0,2,4,6,7],2)]
/-- **Completing the rows can lower the rank**, from 8 to 4 here; **a longer valid tape can have a smaller rank**: one row more than `lowP`, and rank 4. -/
theorem completed_lower : Valid lowP ∧ Valid lowV ∧ HasRankRaw lowP ((8 : ℕ) : O) ∧ HasRankRaw (completed lowP) ((4 : ℕ) : O) ∧ lowP <+: lowV ∧ HasRankRaw lowV ((4 : ℕ) : O) :=
  ⟨valid_iff_syntax.mpr (by decide +kernel),valid_iff_syntax.mpr (by decide +kernel),runRk_sound 50 (by decide +kernel),runRk_sound 50 (by decide +kernel),List.prefix_append ..,runRk_sound 50 (by decide +kernel)⟩
/-- **It can also raise the rank**, from 1 to 2 here. -/
theorem completed_higher : Valid risP ∧ HasRankRaw risP ((1 : ℕ) : O) ∧ HasRankRaw (completed risP) ((2 : ℕ) : O) :=
  ⟨valid_iff_syntax.mpr (by decide +kernel),runRk_sound 60 (by decide +kernel),runRk_sound 60 (by decide +kernel)⟩

end Unst
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
