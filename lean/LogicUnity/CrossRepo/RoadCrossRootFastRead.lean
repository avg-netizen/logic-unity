import LogicUnity.CrossRepo.RoadCrossRootFastWd

/-!
# CROSS-ROOT: the reader with a memory

* `famOf U`: the tapes that can be read from `U`: at most `2*(rows+1)^3`.
* **`run_readM`**: every one of them is read exactly, for one call; the price `4625*(rows+1)^11` of a tape covers its reading.
* **`readD_eq`**: `readD U = descT U` for every tape. **`readD_calls`**: at most `9251*(rows+1)^14` calls.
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
open BOGainMultiplication (stub)
variable {S T P Q R X Y U V : Pat} {D : Desc} {i j m n a l p r A L N : ℕ} {w : WC} {g : Pat → PM (Option Desc)} {o : Op}

/-! ## The tapes that can be read -/

theorem relabel_two {p A p' A' : ℕ} (hp : 0 < p') (hA : 0 < A') (X : Pat) : relabel p A (relabel p' A' X) = relabel (p'+A) (A'+A) X := by
  have e : jump p A ∘ jump p' A' = jump (p'+A) (A'+A) := by
    funext x
    simp only [Function.comp_apply,jump,sh]
    split_ifs <;> omega
  unfold relabel
  rw [List.map_map]
  refine List.map_congr_left fun r _ => ?_
  rw [← e]
  simp only [Function.comp_apply,mapRow,List.map_map]

theorem relabel_zero (X : Pat) : relabel 0 0 X = X := by
  have e : jump 0 0 = id := by
    funext x
    simp only [jump,sh,id]
    split_ifs <;> omega
  unfold relabel
  rw [e]
  conv_rhs => rw [← List.map_id X]
  refine List.map_congr_left fun r _ => ?_
  simp only [mapRow,List.map_id,id]

/-- `T` stands in `U`, up to its labels. -/
def InU (U T : Pat) : Prop := ∃ p A, p ≤ A+1 ∧ A+T.length ≤ U.length ∧ relabel p A T = (U.drop A).take T.length

open Classical in
noncomputable def famOf (U : Pat) : Finset Pat := ((Finset.range (U.length+2) ×ˢ Finset.range (U.length+1) ×ˢ Finset.range (U.length+1)).image
  fun x => unl x.1 x.2.1 ((U.drop x.2.1).take x.2.2)).filter (InU U)

theorem fam_iff : T ∈ famOf U ↔ InU U T := by
  classical
  refine ⟨fun h => (Finset.mem_filter.mp h).2,fun h => Finset.mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨p,A,a,b,c⟩ := h
  refine Finset.mem_image.mpr ⟨(p,A,T.length),Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by dsimp only; omega),Finset.mem_range.mpr (by dsimp only; omega)⟩⟩,?_⟩
  dsimp only
  rw [← c,unl_relabel]

theorem fam_card (U : Pat) : (famOf U).card ≤ 2*(U.length+1)^3 := by
  classical
  refine (Finset.card_filter_le _ _).trans (Finset.card_image_le.trans ?_)
  rw [Finset.card_product,Finset.card_product,Finset.card_range,Finset.card_range]
  nlinarith [Nat.zero_le ((U.length+1)*(U.length+1)*U.length)]

theorem self_fam (U : Pat) : U ∈ famOf U := fam_iff.mpr ⟨0,0,by omega,by omega,by rw [relabel_zero,List.drop_zero,List.take_length]⟩
theorem InU.len (h : InU U T) : T.length ≤ U.length := by obtain ⟨p,A,_,b,_⟩ := h; omega
theorem InU.take (h : InU U T) (m : ℕ) : InU U (T.take m) := by
  obtain ⟨p,A,a,b,c⟩ := h
  have l : (T.take m).length = min m T.length := List.length_take
  refine ⟨p,A,a,by omega,?_⟩
  rw [show relabel p A (T.take m) = (relabel p A T).take m from List.map_take,c,List.take_take,l]
theorem InU.sub (h : InU U T) {A p : ℕ} (hp : 0 < p) (hA : 0 < A) (le : p ≤ A+1) (l : A+Y.length ≤ T.length)
    (e : relabel p A Y = (T.drop A).take Y.length) : InU U Y := by
  obtain ⟨p0,A0,a,b,c⟩ := h
  refine ⟨p+A0,A+A0,by omega,by omega,?_⟩
  rw [← relabel_two hp hA,e]
  rw [show relabel p0 A0 ((T.drop A).take Y.length) = ((relabel p0 A0 T).drop A).take Y.length by
    unfold relabel; rw [List.map_take,List.map_drop],c,List.drop_take,List.drop_drop,List.take_take]
  congr 1
  · omega
  · rw [Nat.add_comm A A0]

/-! ## Candidates -/

theorem runL_le (a : ℕ) : ∀ (b : Bool) (pos : ℕ) (R : Pat), runL a b pos R ≤ R.length
  | _, _, [] => le_rfl
  | b, pos, r::R => by
    rw [runL]
    split
    · exact Nat.succ_le_succ (runL_le a _ _ R)
    · exact Nat.zero_le _
theorem stepL_le (j : ℕ) : ∀ R : Pat, stepL j R ≤ R.length
  | [] => le_rfl
  | r::R => by
    rw [stepL]
    split
    · exact Nat.succ_le_succ (runL_le _ _ _ R)
    · exact Nat.zero_le _

theorem WC.Sg.seg (hs : w.Sg j S) (h : m+l ≤ S.length) : (S.drop m).take l = (w.U.drop (j-4+m)).take l := by
  conv_lhs => rw [hs.2.2]
  rw [List.drop_take,List.drop_drop,List.take_take]
  congr 1
  omega

/-- The parts of a step are in the family. -/
theorem part_mem (ok : w.Ok N g) (hs : w.Sg j R) (h : R.take l = stp i P Q j) :
    (P ∈ w.fam ∧ P.length < w.U.length) ∧ Q ∈ w.fam ∧ Q.length < w.U.length := by
  have j4 := hs.1
  have jl := hs.2.1
  obtain ⟨M,lM,row⟩ := inscribe_rows P Q (lifted epsStep i) j
  have lt := lifted_eq j i
  change stp i P Q j = _ at row
  generalize lifted epsStep i j = T at *
  rw [show j+T.length-2+2 = j+T.length by omega,show j+T.length-4+(4+P.length) = j+T.length+P.length by omega] at row
  rw [row] at h
  have len := congrArg List.length h
  simp only [List.length_append,relabel_len,lM,List.length_take] at len
  have d1 : (R.take l).drop (T.length+4) = relabel (j+T.length-1) (j+T.length) P ++ relabel (j+T.length-3) (j+T.length+P.length) Q := by
    rw [h,← List.drop_drop,List.drop_left,← lM,List.drop_left]
  have d2 : (R.take l).drop (T.length+4+P.length) = relabel (j+T.length-3) (j+T.length+P.length) Q := by
    rw [← List.drop_drop,d1]; exact List.drop_left' (relabel_len _ _ _)
  refine ⟨⟨ok.mem (j+T.length) (j+T.length-1) P (by omega) (by omega) (by omega) (by omega) ?_,by omega⟩,
    ok.mem (j+T.length+P.length) (j+T.length-3) Q (by omega) (by omega) (by omega) (by omega) ?_,by omega⟩
  · rw [show j+T.length = j-4+(T.length+4) by omega,← hs.seg (by omega)]
    rw [show j-4+(T.length+4) = j+T.length by omega]
    have := congrArg (List.take P.length) d1
    rw [List.take_left' (relabel_len _ _ _),List.drop_take,List.take_take,show min P.length (l-(T.length+4)) = P.length by omega] at this
    exact this.symm
  · rw [show j+T.length+P.length = j-4+(T.length+4+P.length) by omega,← hs.seg (by omega)]
    rw [show j-4+(T.length+4+P.length) = j+T.length+P.length by omega]
    have := congrArg (List.take Q.length) d2
    rw [List.take_of_length_le (relabel_len _ _ _).le,List.drop_take,List.take_take,
      show min Q.length (l-(T.length+4+P.length)) = Q.length by omega] at this
    exact this.symm

theorem run_candM (ok : w.Ok N g) (hs : w.Sg j R) :
    Run (tapeSys w.n w.fam w.Q w.R) (candM g j R) (· = candV (treeD w.n) j R) (N*(N*2)) := by
  have l1 := stepL_le j R
  have l2 := hs.lt ok
  unfold candM
  simp only [liftF_eq]
  refine Run.fst1 _ (fun i _ => Run.ite (fun _ => Run.fst1 _ (fun a _ => ?_) (by rw [List.length_range]; omega)) fun _ => .ret rfl _)
    (by rw [List.length_range]; omega)
  cases e : stepAt j R i a with
  | none => exact .ret rfl _
  | some x =>
    obtain ⟨P,Q⟩ := x
    have q : R.take (stepL j R) = stp i P Q j := by
      rw [stepAt_def] at e
      dsimp only at e
      split at e
      next q =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj e)
        exact q.2
      next => cases e
    obtain ⟨⟨p1,p2⟩,q1,q2⟩ := part_mem ok hs q
    exact (ok.rd P p1 p2).bnd (c':=1) fun E _ => (ok.rd Q q1 q2).bnd (c':=0) fun F _ => .ret rfl _

theorem run_candsM (ok : w.Ok N g) (hs : w.Sg j S) :
    Run (tapeSys w.n w.fam w.Q w.R) (candsM g j S) (· = candsV (treeD w.n) j S) (N*(N*(N*2)+0)) := by
  refine Run.allE _ (fun t ht => ?_) (by rw [List.length_range]; exact (hs.lt ok).le)
  exact (run_candM ok (hs.drop (List.mem_range.mp ht).le)).next fun a ha => .ret (by rw [ha]) _

/-! ## One row -/

/-- The context with the steps of the row. -/
def WC.with (w : WC) (cs : List SCand) (D : Desc) (X : Option Pat) : WC := {w with cs := cs.zipIdx, D := D, X := X}

theorem with_sc (cs : List SCand) (X : Option Pat) : (w.with cs D X).sc = cs := by
  unfold WC.with WC.sc
  exact List.zipIdx_map_fst _ _

theorem WC.Ok.with (ok : w.Ok N g) {cs : List SCand} (hc : cs.length ≤ N) (st : ∀ x ∈ cs, StepOK w.n x) (X : Option Pat) :
    (w.with cs D X).Ok N g where
  hU := ok.hU
  hc := by show cs.zipIdx.length ≤ N; rw [List.length_zipIdx]; exact hc
  ok := by rw [with_sc]; exact st
  fn x hx y hy e := by
    have hx := List.mk_mem_zipIdx_iff_getElem?.mp (show (x.1,x.2) ∈ cs.zipIdx from hx)
    have hy := List.mk_mem_zipIdx_iff_getElem?.mp (show (y.1,y.2) ∈ cs.zipIdx from hy)
    rw [e,hy] at hx
    exact Prod.ext (Option.some.inj hx).symm e
  num x hx := by
    have hx := List.mk_mem_zipIdx_iff_getElem?.mp (show (x.1,x.2) ∈ cs.zipIdx from hx)
    show x.2 < cs.zipIdx.length
    rw [List.length_zipIdx]
    exact (List.getElem?_eq_some_iff.mp hx).1
  rd := ok.rd
  mem := ok.mem
  hB := ok.hB

theorem keys_card (ok : w.Ok N g) : w.Kw.card+w.Ka.card+w.Kt.card ≤ 4*N^3+8*N^4 := by
  have hU := ok.hU
  have s : w.segs.card ≤ N*N := Finset.card_image_le.trans (by
    rw [Finset.card_product,Finset.card_range]; exact Nat.mul_le_mul hU hU)
  have h : w.hs.card ≤ 2 := Finset.card_le_two
  have v : w.vs.card ≤ N := (List.toFinset_card_le _).trans (by rw [List.length_map]; exact hU.le)
  have kt : w.Kt.card ≤ 2*(N*(N*N*N)) := Finset.card_image_le.trans (by
    rw [Finset.card_product,Finset.card_product,Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul h (Nat.mul_le_mul ok.hc (Nat.mul_le_mul s v)))
  have ka : w.Ka.card ≤ 3*(2*(N*(N*N*N))) := by
    unfold WC.Ka
    rw [Finset.card_product]; exact Nat.mul_le_mul (by decide) kt
  have kw : w.Kw.card ≤ 2*(2*(N*(N*N))) := by
    unfold WC.Kw
    rw [Finset.card_product,Finset.card_product,Finset.card_product,Finset.card_range]
    exact Nat.mul_le_mul (by decide) (Nat.mul_le_mul h (Nat.mul_le_mul ok.hc s))
  calc _ ≤ _ := Nat.add_le_add (Nat.add_le_add kw ka) kt
    _ = _ := by ring

theorem powr (h : 0 < N) {a b : ℕ} (l : a ≤ b) : N^a ≤ N^b := Nat.pow_le_pow_right h l

/-- Words for one row and one value. -/
theorem run_words (ok : w.Ok N g) (hB : w.B = 30*N^4) (N0 : 0 < N) {f : NCand → PM (Option Desc)} {F : SCand → Option Desc} {r : ℕ}
    (h : ∀ x ∈ w.cs, Run (w.sys r) (f x) (· = F x.1) (24*N^4)) :
    Run (tapeSys w.n w.fam w.Q w.R) (fresh (fst1 f w.cs)) (· = w.sc.findSome? F) (384*N^8) := by
  refine ((Run.fst1 (g:=fun x => F x.1) _ h ok.hc).fresh.mono ?_).eq (WC.fi_sc _).symm
  have := Nat.mul_le_mul_left w.B (keys_card ok)
  rw [hB] at this ⊢
  have e : 30*N^4*(4*N^3+8*N^4) = 120*N^7+240*N^8 := by ring
  have e' : N*(24*N^4) = 24*N^5 := by ring
  have p1 := powr N0 (show 5 ≤ 8 by omega)
  have p2 := powr N0 (show 7 ≤ 8 by omega)
  omega

theorem dups_len : ∀ (n : ℕ) (l : List Pat), l.length ≤ n → l.eraseDups.length ≤ l.length
  | _, [], _ => by simp
  | 0, _::_, h => absurd h (by simp)
  | n+1, a::l, h => by
    rw [List.eraseDups_cons,List.length_cons,List.length_cons]
    rw [List.length_cons] at h
    have := List.length_filter_le (fun b => !b == a) l
    exact Nat.succ_le_succ ((dups_len n _ (by omega)).trans this)

theorem bounds_len (cs : List Cand) (S : Pat) : (bounds cs j S).length ≤ 2*cs.length+S.length*(S.length+1) := by
  unfold bounds
  rw [List.length_append]
  refine Nat.add_le_add ?_ ?_
  · induction cs with
    | nil => simp
    | cons x cs ih => rw [List.flatMap_cons,List.length_append,List.length_cons,List.length_cons,List.length_cons,List.length_nil]; omega
  · rw [List.length_flatMap]
    have : ∀ l : List ℕ, (l.map fun t => ((List.range (S.length+1)).filterMap fun m => lettAt (j+t) (S.drop t) m).length).sum ≤ l.length*(S.length+1) := by
      intro l
      induction l with
      | nil => simp
      | cons t l ih =>
        have := List.length_filterMap_le (fun m => lettAt (j+t) (S.drop t) m) (List.range (S.length+1))
        rw [List.length_range] at this
        rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
        omega
    have := this (List.range S.length)
    rwa [List.length_range] at this

theorem bounds_mem (ok : w.Ok N g) (hs : w.Sg j S) (h : X ∈ bounds (stepsV (treeD w.n) j S) j S) : X ∈ w.fam ∧ X.length < w.U.length := by
  rcases List.mem_append.mp h with h|h
  · obtain ⟨x,hx,h⟩ := List.mem_flatMap.mp h
    obtain ⟨t,ht,hx⟩ := List.mem_flatMap.mp (once_sub _ _ _ hx)
    have q := (candV_ok (Option.mem_toList.mp hx)).2
    obtain ⟨i,u,v,P,Q⟩ := x
    obtain ⟨a,b⟩ := part_mem ok (hs.drop (List.mem_range.mp ht).le) (i:=i) (P:=P) (Q:=Q) q.symm
    rcases List.mem_cons.mp h with rfl|h
    · exact a
    · obtain rfl := List.mem_singleton.mp h; exact b
  · obtain ⟨t,ht,h⟩ := List.mem_flatMap.mp h
    obtain ⟨m,hm,h⟩ := List.mem_filterMap.mp h
    have tl := List.mem_range.mp ht
    unfold lettAt at h
    dsimp only at h
    split at h
    swap
    · cases h
    next q =>
    have e := Option.some.inj h
    rw [e] at q
    have l1 := stepL_le (j+t) (S.drop t)
    have len := congrArg List.length q.2
    rw [relabel_len,List.length_take,List.length_drop] at len
    refine lett_mem ok (hs.drop tl.le) q.1 l1 ?_ (by omega)
    rw [q.2,len,← List.length_drop]
    rw [List.take_eq_take_iff]; omega

theorem run_rowM (ok : w.Ok N g) (hB : w.B = 30*N^4) (hs : w.Sg j S) :
    Run (tapeSys w.n w.fam w.Q w.R) (rowM (smallG w.n) g o D j S) (· = rowV w.n (treeD w.n) o D j S) (1541*N^10) := by
  have sN := hs.lt ok
  have N0 := Nat.zero_lt_of_lt sN
  have cl : (none :: (stepsV (treeD w.n) j S).map some : List SCand).length ≤ N := by
    have := stepsV_len (G:=treeD w.n) (j:=j) (S:=S)
    rw [List.length_cons,List.length_map]; omega
  have st := stepsV_ok (treeD_trees w.n) (j:=j) (S:=S)
  have fu := full_of st
  unfold rowM rowV
  refine Run.mono (c:=N*(N*(N*2)+0)+(384*N^8+3*N^2*(1+384*N^8))) ((run_candsM ok hs).next fun c hc => ?_) ?_
  swap
  · have e1 : N*(N*(N*2)+0)+(384*N^8+3*N^2*(1+384*N^8)) = 2*N^3+384*N^8+3*N^2+1152*N^10 := by ring
    have p1 := powr N0 (show 3 ≤ 10 by omega)
    have p2 := powr N0 (show 8 ≤ 10 by omega)
    have p3 := powr N0 (show 2 ≤ 10 by omega)
    omega
  subst hc
  dsimp only
  change Run _ _ (· = (_ : Option Desc).orElse _) _
  refine Run.els ?_ fun _ => ?_
  · have ok' := WC.Ok.with (D:=D) ok cl st none
    have := run_words ok' hB N0 (r:=2*S.length+1) (F:=fun x => (wordT w.n (treeD w.n) (none :: (stepsV (treeD w.n) j S).map some) D (S.length+1)
      (decide (o = .opn)) none x.key j S).bind (finS o x.key D)) (f:=fun x => (wordM (smallG w.n) g (none :: (stepsV (treeD w.n) j S).map some).zipIdx D (S.length+1)
      (decide (o = .opn)) none x.key j S).bnd fun c => ret (finS o x.1.key D c)) fun x hx => ?_
    · rw [with_sc] at this; exact this
    · have q := run_wordM ok' (S.length+1) (decide (o = .opn)) none x.key j S (2*S.length+1) (Nat.lt_succ_self _) (WC.key_of hx) WC.none_hs hs (Nat.lt_succ_self _)
      rw [WC.V,with_sc] at q
      have q' : Run _ _ _ (1+0) := q.bnd (f:=fun c => ret (finS o x.1.key D c)) (g:=finS o x.1.key D) (c':=0) fun c _ => .ret rfl _
      refine Run.mono q' ?_
      have := powr N0 (show 0 ≤ 4 by omega)
      rw [Nat.pow_zero] at this; omega
  · refine Run.fst1 _ (fun X hX => ?_) ?_
    · obtain ⟨m,l⟩ := bounds_mem ok hs (List.mem_eraseDups.mp hX)
      refine (ok.rd X m l).bnd fun E _ => ?_
      cases asExpr E with
      | none => exact .ret rfl _
      | some v =>
      refine Run.ite (fun _ => ?_) fun _ => .ret rfl _
      have ok' := WC.Ok.with (D:=pureD v) ok cl st (some X)
      have hX : some X ∈ (w.with (none :: (stepsV (treeD w.n) j S).map some) (pureD v) (some X)).hs := Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
      have := run_words ok' hB N0 (r:=2*S.length+1) (F:=fun x => (if o = .opn then
        shutT w.n (wordT w.n (treeD w.n) (none :: (stepsV (treeD w.n) j S).map some) (pureD v) (S.length+1)) (none :: (stepsV (treeD w.n) j S).map some) (pureD v) true (some X) x.key j S
        else wordT w.n (treeD w.n) (none :: (stepsV (treeD w.n) j S).map some) (pureD v) (S.length+1) false (some X) x.key j S).bind (finS o x.key (pureD v)))
        (f:=fun x => (if o = .opn then
          shutM (smallG w.n) (wordM (smallG w.n) g (none :: (stepsV (treeD w.n) j S).map some).zipIdx (pureD v) (S.length+1))
            (none :: (stepsV (treeD w.n) j S).map some).zipIdx (pureD v) true (some X) x.key j S
          else wordM (smallG w.n) g (none :: (stepsV (treeD w.n) j S).map some).zipIdx (pureD v) (S.length+1) false (some X) x.key j S).bnd
            fun c => ret (finS o x.1.key (pureD v) c)) fun x hx => ?_
      · rw [with_sc] at this; exact this
      suffices q0 : Run ((w.with (none :: (stepsV (treeD w.n) j S).map some) (pureD v) (some X)).sys (2*S.length+1)) (if o = .opn then
          shutM (smallG w.n) (wordM (smallG w.n) g (none :: (stepsV (treeD w.n) j S).map some).zipIdx (pureD v) (S.length+1)) (none :: (stepsV (treeD w.n) j S).map some).zipIdx (pureD v) true (some X) x.key j S
          else wordM (smallG w.n) g (none :: (stepsV (treeD w.n) j S).map some).zipIdx (pureD v) (S.length+1) false (some X) x.key j S)
          (· = if o = .opn then shutT w.n (wordT w.n (treeD w.n) (none :: (stepsV (treeD w.n) j S).map some) (pureD v) (S.length+1)) (none :: (stepsV (treeD w.n) j S).map some) (pureD v) true (some X) x.1.key j S
            else wordT w.n (treeD w.n) (none :: (stepsV (treeD w.n) j S).map some) (pureD v) (S.length+1) false (some X) x.1.key j S) (24*N^4) by
        exact q0.bnd (f:=fun c => ret (finS o x.1.key (pureD v) c)) (g:=finS o x.1.key (pureD v)) (c':=0) fun c _ => .ret rfl _
      refine Run.ite (fun _ => ?_) fun _ => ?_
      · have q := run_shutM (b:=true) (k:=x.key) (r:=2*S.length+1) ok' (fun b h k j T r a c d e z => run_wordM ok' (S.length+1) b h k j T r (by omega) a c d z)
          hX hs (Nat.le_succ _)
        rw [with_sc] at q
        refine q.eq (shutT_congr fun b h k j T e => ?_)
        rw [WC.V,with_sc]
        exact (wordT_fuel fu (by rcases e with e|rfl
                                 · omega
                                 · exact Nat.succ_pos _)).symm
      · have q := run_wordM ok' (S.length+1) false (some X) x.key j S (2*S.length+1) (Nat.lt_succ_self _) (WC.key_of hx) hX hs (Nat.lt_succ_self _)
        rw [WC.V,with_sc] at q
        refine Run.mono q ?_
        have := powr N0 (show 0 ≤ 4 by omega)
        rw [Nat.pow_zero] at this; omega
    · have a := bounds_len (j:=j) (stepsV (treeD w.n) j S) S
      have b := stepsV_len (G:=treeD w.n) (j:=j) (S:=S)
      have c : (bounds (stepsV (treeD w.n) j S) j S).eraseDups.length ≤ (bounds (stepsV (treeD w.n) j S) j S).length := dups_len _ _ le_rfl
      have d := Nat.mul_le_mul sN.le (show S.length+1 ≤ N from sN)
      have p := powr N0 (show 1 ≤ 2 by omega)
      rw [Nat.pow_one] at p
      rw [show N*N = N^2 by ring] at d
      show (bounds (stepsV (treeD w.n) j S) j S).eraseDups.length ≤ 3*N^2
      omega

/-! ## Tapes -/

theorem slot_take (h : m ≤ U.length) : slot (U.take m) = 4+m := by
  rw [slot_eq,List.length_take]; omega

theorem run_cut {n k : ℕ} {V U S : Pat} (iU : InU V U) (UV : U.length < V.length+1)
    (rd0 : ∀ X ∈ famOf V, X.length < U.length → Run (tapeSys n (famOf V) (4625*(V.length+1)^11) U.length) (readM (leafG n) (smallG n) k X)
      (· = treeD n X) 1) (ml : m ≤ U.length) (m0 : 0 < m) (e : cutOp o m U = some S) :
    Run (tapeSys n (famOf V) (4625*(V.length+1)^11) U.length) (rowM (smallG n) (readM (leafG n) (smallG n) k) o D (slot (U.take m)) S)
      (· = rowV n (treeD n) o D (slot (U.take m)) S) (1541*(V.length+1)^10) := by
  generalize 4625*(V.length+1)^11 = q at *
  generalize V.length+1 = N at *
  let w : WC := ⟨n,famOf V,q,U.length,30*(N)^4,U,[],D,none⟩
  have ok : w.Ok (N) (readM (leafG n) (smallG n) k) :=
    { hU := UV
      hc := Nat.zero_le _
      ok := fun x h => by cases h
      fn := fun x h => by cases h
      num := fun x h => by cases h
      rd := rd0
      mem := fun A p Y a b c d e => fam_iff.mpr (iU.sub a b c d e)
      hB := le_rfl }
  have hS : S <+: U.drop m := by
    unfold cutOp at e
    split at e
    · obtain rfl := Option.some.inj e
      cases o with
      | opn => exact List.prefix_rfl
      | cls => exact List.dropLast_prefix _
      | inn => exact (List.dropLast_prefix _).trans (List.dropLast_prefix _)
    · cases e
  have hs : w.Sg (slot (U.take m)) S := by
    have := hS.length_le
    rw [List.length_drop] at this
    rw [slot_take ml]
    refine ⟨by omega,by show 4+m-4+S.length ≤ U.length; omega,?_⟩
    rw [show 4+m-4 = m by omega]
    exact List.prefix_iff_eq_take.mp hS
  exact run_rowM (w:=w) ok rfl hs

theorem run_readM (n : ℕ) (V : Pat) : ∀ (k : ℕ) (U : Pat) (R : ℕ), U ∈ famOf V → U.length < k → U.length < R →
    Run (tapeSys n (famOf V) (4625*(V.length+1)^11) R) (readM (leafG n) (smallG n) k U) (· = treeD n U) 1
  | 0, _, _, _, l, _ => absurd l (Nat.not_lt_zero _)
  | k+1, U, R, hU, l, hR => by
    have iU := fam_iff.mp hU
    have UV := iU.len
    have N0 : 0 < V.length+1 := Nat.succ_pos _
    rw [readM]
    refine run_rdM hU hR (c:=0+(0+(1+0+(V.length+1)*(1+3*(1541*(V.length+1)^10))))) ?_ ?_
    · have e : (V.length+1)*(1+3*(1541*(V.length+1)^10)) = (V.length+1)^1+4623*(V.length+1)^11 := by ring
      have p := powr N0 (show 1 ≤ 11 by omega)
      have p' := powr N0 (show 0 ≤ 11 by omega)
      rw [Nat.pow_zero] at p'
      omega
    have rd0 : ∀ X ∈ famOf V, X.length < U.length → Run (tapeSys n (famOf V) (4625*(V.length+1)^11) U.length) (readM (leafG n) (smallG n) k X)
        (· = treeD n X) 1 := fun X h q => run_readM n V k X _ h (by omega) q
    rw [← bodyV_eq,bodyV]
    refine Run.els (.ret rfl _) fun _ => Run.els (.ret rfl _) fun _ => Run.els (Run.ite (fun e => ?_) fun _ => .ret rfl _) fun _ => ?_
    · have p : 0 < U.length := by rw [e]; simp [innRows,closeAt]
      refine ((rd0 _ (fam_iff.mpr (iU.take _)) (by rw [List.length_take]; omega)).bnd (c':=0) fun D _ => .ret rfl _).eq ?_
      exact (Option.map_eq_bind).symm
    refine Run.fst1 _ (fun m hm => ?_) (by rw [List.length_range]; omega)
    have ml := List.mem_range.mp hm
    refine (rd0 _ (fam_iff.mpr (iU.take _)) (by rw [take_len hm]; exact ml)).bnd fun D hD => Run.fst1 (L:=3) _ (fun o _ => ?_) (by simp)
    have m0 : 0 < m := by
      obtain ⟨s,_,e,d⟩ := treeD_trees n _ _ hD
      have := (s.reads d).len
      rw [e,take_len hm] at this
      exact this
    cases e : cutOp o m U with
    | none => exact .ret rfl _
    | some S =>
      exact run_cut iU (by omega) rd0 ml.le m0 e

/-! ## The reader -/

/-- The reader with a memory. -/
def readD (U : Pat) : Option Desc := (runT U).1
/-- The number of calls it makes. -/
def callsD (U : Pat) : ℕ := (runT U).2.tk

theorem run_all (U : Pat) : (runT U).1 = treeD (budget U) U ∧ (runT U).2.tk ≤ 9251*(U.length+1)^14 := by
  have i0 : (tapeSys (budget U) (famOf U) (4625*(U.length+1)^11) (U.length+1)).I .start := by
    refine ⟨?_,?_⟩
    · intro _ _ h; cases h
    · intro _ _ h; cases h
  obtain ⟨a,_,_,d⟩ := run_readM (budget U) U (U.length+1) U (U.length+1) (self_fam U) (Nat.lt_succ_self _) (Nat.lt_succ_self _) .start i0
  unfold runT
  rw [leafQ_eq,smallQ_eq]
  refine ⟨a,?_⟩
  generalize readM (leafG (budget U)) (smallG (budget U)) (U.length+1) U .start = r at d ⊢
  have d : r.2.tk+4625*(U.length+1)^11*miss (famOf U) r.2.rd ≤ 0+4625*(U.length+1)^11*miss (famOf U) (Tab.nil : Tab Pat (Option Desc))+1 := d
  have m := Nat.mul_le_mul_left (4625*(U.length+1)^11) ((miss_le (famOf U) (Tab.nil : Tab Pat (Option Desc))).trans (fam_card U))
  have q : 4625*(U.length+1)^11*(2*(U.length+1)^3) = 9250*(U.length+1)^14 := by ring
  have p := powr (show 0 < U.length+1 from Nat.succ_pos _) (show 0 ≤ 14 by omega)
  rw [Nat.pow_zero] at p
  omega

/-- **The reader with a memory is `descT`, on every tape.** -/
theorem readD_eq (U : Pat) : readD U = descT U := by
  refine Option.ext fun D => ?_
  rw [readD,(run_all U).1,treeD_budget,descT_iff]

/-- **It makes at most `9251*(rows+1)^14` calls**, on every tape, in the class or not. This is not a bound on time: a reading by `leafG` or
`smallG` is one call, and their part `expo` was measured to double about every 6 rows on some tapes. -/
theorem readD_calls (U : Pat) : callsD U ≤ 9251*(U.length+1)^14 := (run_all U).2

theorem readD_iff (U : Pat) (D : Desc) : readD U = some D ↔ ∃ s : Tr, s.rows = U ∧ s.desc = some D := by rw [readD_eq,descT_iff]
theorem readD_class (U : Pat) : (readD U).isSome = true ↔ TreeBase U := by rw [readD_eq,descT_class]

/-- The class, decided by the reader with a memory. -/
instance fastTreeBase (U : Pat) : Decidable (TreeBase U) := decidable_of_iff _ (readD_class U)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
