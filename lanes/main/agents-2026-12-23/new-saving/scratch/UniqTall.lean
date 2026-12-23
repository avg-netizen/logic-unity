import LogicUnity.CrossRepo.RoadCrossRootUniqMove

/-!
# CROSS-ROOT: upper bounds for the least length in the joint class

`f` is a notation with `f < ω^ω` or `f` a limit (`Att`); then the least length in the recursive class at `ε_f` is `6 + wN eC f` (`tapeS_good`), where a digit
`ω^g` costs `eC g`: 3 rows for `g = ω`, else `2 + nN g`. `Saves f d`: `OrdZ` has a stable tape of rank `ε_f` with `d` rows fewer.

* **`digits_save`**: last digit `ω^g·k`, `0 < m`, `2m ≤ k`: `d = m·eC g - 1`.
* **`terms_save`**: the last exponent ends, at any depth, in a term `ω^h·k`, `2m ≤ k`: `d = m(1 + nN h) - 1`.
* **`finite_save`**: last digit `ω^n`, `n` finite, `2 ≤ m`, `2m ≤ n+1`: `d = m - 1`.
* **`pair_save`**, **`chain_save`**: the shortest tape ends in a chain of limit rows, each over the one before: `d = 1`, and `d = k-1` for a chain of `q+k` rows
  after its first, `2 ≤ k < q`.
* **`tower_joint`**: the towers `f = ω^(ω^(…))`.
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
open RawBLPWellFormed RawAffineTransient RawOrderedCopy
open LogicUnity.Lanes.AstraA8.Five (stable_M short_case)


/-! ## The rows of the shortest tape of the class -/

/-- The rows of one digit `ω^g` in the shortest tape, at the slot `j`. -/
def rowsD (g : ONote) (j : ℕ) : Pat :=
  if g = omegaNote.1 then [BOGainMultiplication.stub j,limRow j (j+1),limRow (j+1) (j+2)] else Product.placed epsStep (cutW g) j

theorem rowsD_len (g : ONote) (j : ℕ) : (rowsD g j).length = eC g := by
  unfold rowsD eC
  split
  · rfl
  · rw [Product.placed,List.length_append,relabel_len,nN_cut]; rfl

/-- The rows for a list of digits. -/
def rowsDs (U : Pat) : List ONote → Pat
  | [] => U
  | g::t => rowsDs (U++rowsD g (slot U)) t

theorem rowsDs_append : ∀ (c d : List ONote) (U : Pat), rowsDs U (c++d) = rowsDs (rowsDs U c) d
  | [], _, _ => rfl
  | _::c, d, _ => rowsDs_append c d _

theorem rowsDs_pre : ∀ (c : List ONote) (U : Pat), U <+: rowsDs U c
  | [], _ => List.prefix_rfl
  | _::c, _ => (List.prefix_append ..).trans (rowsDs_pre c _)

theorem rowsDs_len : ∀ (c : List ONote) (U : Pat), (rowsDs U c).length = U.length+(c.map eC).sum
  | [], _ => rfl
  | g::c, U => by rw [rowsDs,rowsDs_len c,List.length_append,rowsD_len,List.map_cons,List.sum_cons,Nat.add_assoc]

theorem limRow_shift {s n j d : ℕ} (hj : 4 ≤ j) :
    mapRow (sh j d) (limRow s n) = ([0,1,2,sh j d s,sh j d n,sh j d (n+1)],3) := by
  simp only [limRow,mapRow,List.map_cons,List.map_nil]
  rw [show sh j d 0 = 0 from if_pos (by omega),show sh j d 1 = 1 from if_pos (by omega),show sh j d 2 = 2 from if_pos (by omega)]

theorem rowsD_shift (g : ONote) {j : ℕ} (hj : 4 < j) (d : ℕ) : rowsD g (j+d) = (rowsD g j).map (mapRow (sh j d)) := by
  unfold rowsD
  split
  · simp only [List.map_cons,List.map_nil,limRow_shift (show 4 ≤ j by omega)]
    simp only [BOGainMultiplication.stub,limRow,mapRow,sh,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true,true_and]
    refine ⟨⟨?_,?_,?_,?_⟩,⟨?_,?_,?_⟩,?_,?_,?_⟩ <;> split_ifs <;> omega
  · rw [Product.placed,Product.placed,List.map_append]
    congr 1
    · have ep : ∀ j, 0 < j → epsStep j = [BOGainMultiplication.stub j,limRow j (j+1)] := fun j l => by
        simp [epsStep,BOGainMultiplication.stub,nodeRow,limRow,show j ≠ 0 by omega]
      rw [ep _ (by omega),ep _ (by omega)]
      simp only [List.map_cons,List.map_nil,limRow_shift (show 4 ≤ j by omega)]
      simp only [BOGainMultiplication.stub,limRow,mapRow,sh,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true,true_and]
      refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_⟩ <;> split_ifs <;> omega
    · have a : (epsStep (j+d)).length = 2 := rfl
      have b : (epsStep j).length = 2 := rfl
      rw [a,b,relabel,relabel,List.map_map]
      apply List.map_congr_left
      intro r _
      simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply,jump,sh]
      split_ifs <;> omega

theorem rowsDs_rep (g : ONote) (U : Pat) (hU : 0 < U.length) : ∀ k, rowsDs U (List.replicate k g) = U++RawTransientClosure.copies (slot U) (rowsD g (slot U)) k
  | 0 => by simp [rowsDs,RawTransientClosure.copies]
  | k+1 => by
    rw [List.replicate_succ',rowsDs_append,rowsDs_rep g U hU k,rowsDs,rowsDs,RawTransientClosure.copies,List.append_assoc]
    congr 2
    rw [← rowsD_shift g (by rw [slot_eq]; omega)]
    congr 1
    simp only [slot_eq,List.length_append,RawTransientClosure.copies_len]; omega

/-- The exponents of a notation, each as often as its coefficient. -/
def expoL : ONote → List ONote
  | .zero => []
  | .oadd e n a => List.replicate n e++expoL a

theorem expoL_cost : ∀ f : ONote, ((expoL f).map eC).sum = wN eC f
  | .zero => rfl
  | .oadd g m r => by rw [expoL,List.map_append,List.sum_append,expoL_cost r,wN]; simp

theorem noteC_expoL : ∀ f : ONote, f.NF → (noteC f).map (fun d => d.2.1) = expoL f ∧ ∀ d ∈ noteC f, d.1 = none
  | .zero, _ => ⟨rfl,fun _ h => by cases h⟩
  | .oadd e n a, h => by
    obtain ⟨p,q⟩ := noteC_expoL a h.snd
    rw [noteC,dif_pos h.fst,expoL]
    refine ⟨by rw [List.map_append,p]; simp,fun d m => ?_⟩
    rcases List.mem_append.mp m with m|m
    · rw [List.eq_of_mem_replicate m]
    · exact q d m

theorem inn_rows (U : Pat) : innRows U = U++[BOGainMultiplication.stub (slot U),limRow (slot U) (slot U+1),limRow (slot U+1) (slot U+2)] := by
  simp [innRows,closeAt,limRow,nodeRow,BOGainMultiplication.stub,slot_eq]; omega

theorem tP_rows : ∀ (c : Cnf) (U : Tr), (∀ d ∈ c, d.1 = none) → (tP U c).rows = rowsDs U.rows (c.map fun d => d.2.1)
  | [], _, _ => by rw [tP]; rfl
  | (none,e)::t, U, h => by
    rw [tP,tP_rows t _ fun d m => h d (.tail _ m),List.map_cons,rowsDs]
    congr 1
    unfold rowsD
    by_cases q : e = omegaNote
    · rw [if_pos q,if_pos (by rw [q]),Tr.rows,inn_rows]
    · rw [if_neg q,if_neg fun k => q (Subtype.ext k),Tr.rows]; rfl
  | (some w,e)::t, U, h => by cases h _ List.mem_cons_self

theorem blk_rows : ∀ (c : Cnf) (U : Pat), (∀ d ∈ c, d.1 = none ∧ d.2 ≠ omegaNote) → blkWS epsStep U c = rowsDs U (c.map fun d => d.2.1)
  | [], _, _ => by rw [blkWS]; rfl
  | (none,e)::t, U, h => by
    rw [blkWS,blk_rows t _ fun d m => h d (.tail _ m),List.map_cons,rowsDs,rowsD,if_neg fun k => (h _ List.mem_cons_self).2 (Subtype.ext k)]
  | (some w,e)::t, U, h => by cases (h _ List.mem_cons_self).1

variable {f : NONote} {c : List ONote} {g : ONote}

theorem tapeS_rows (h : Att (.low f)) : tapeS (.low f) = rowsDs (Product.advance atomRows) (expoL f.1) := by
  obtain ⟨p,q⟩ := noteC_expoL f.1 f.2
  unfold tapeS
  rw [tS]
  split
  · rw [tP_rows _ _ q,p,tA,Tr.rows]
  next k => rw [Tr.rows,tapeW]; change blkWS epsStep _ (noteC f.1) = _; rw [blk_rows _ _ (small_digits (low_digits h k)),p]

/-- The least length in the recursive class at `ε_f`. -/
theorem tapeS_good (h : Att (.low f)) : OrdZ (stem++tapeS (.low f)) ∧ Block (tapeS (.low f)) (ε_ f.repr) ∧
    (stem++tapeS (.low f)).length = 6+wN eC f.1 ∧ ∀ Q, TreeIn Q → HasRankRaw Q (ε_ f.repr) → 6+wN eC f.1 ≤ Q.length := by
  have ok : (Desc.low f).Ok := by simp [Desc.Ok]
  have d := tS_desc ok h
  have l : (stem++tapeS (.low f)).length = 6+wN eC f.1 := by
    rw [List.length_append,tapeS_len h,cD]; simp [stem,base,Above.leaf]; omega
  have b : Block (tapeS (.low f)) (ε_ f.repr) := ((tS (.low f)).reads d).block
  have k : canonS (stem ++ tapeS (.low f)) = some (stem ++ tapeS (.low f)) := canonS_some.mpr ⟨tS (.low f),.low f,rfl,d,rfl⟩
  exact ⟨.base ⟨tS (.low f),rfl,by rw [d]; rfl⟩,b,l,fun Q hQ r => l ▸ canonS_shortest k hQ b.rank r⟩

/-- **The joint class saves `d` rows at `ε_f`**: it has a stable tape of this rank, outside the recursive class, with `d` rows fewer than the
least number of rows of the recursive class, `6 + wN eC f`. -/
def Saves (f : NONote) (d : ℕ) : Prop :=
  (∃ P : Pat, OrdZ P ∧ Stable P ∧ HasRankRaw P (ε_ f.repr) ∧ ¬ TreeIn P ∧ P.length+d = 6+wN eC f.1) ∧
  (∃ Q : Pat, TreeIn Q ∧ HasRankRaw Q (ε_ f.repr) ∧ Q.length = 6+wN eC f.1) ∧
  ∀ Q, TreeIn Q → HasRankRaw Q (ε_ f.repr) → 6+wN eC f.1 ≤ Q.length

theorem Saves.of (h : Att (.low f)) {d : ℕ} (hd : 0 < d) {P : Pat} (o : OrdZ P) (s : Stable P) (r : HasRankRaw P (ε_ f.repr))
    (l : P.length+d = (stem++tapeS (.low f)).length) : Saves f d := by
  obtain ⟨_,b,e,low⟩ := tapeS_good h
  have d' := tS_desc (D:=.low f) (by simp [Desc.Ok]) h
  exact ⟨⟨P,o,s,r,fun t => by have := low P t r; omega,by omega⟩,⟨_,⟨_,rfl,tS (.low f),rfl,by rw [d']; rfl⟩,b.rank,e⟩,low⟩

/-- The shortest tape, cut before its last digits. -/
theorem tapeS_cut (h : Att (.low f)) {d : List ONote} (e : expoL f.1 = c++d) :
    ∃ U : Pat, 3 ≤ U.length ∧ stem++firstTwo <+: stem++U ∧ tapeS (.low f) = rowsDs U d := by
  refine ⟨rowsDs (Product.advance atomRows) c,?_,?_,by rw [tapeS_rows h,e,rowsDs_append]⟩
  · rw [rowsDs_len]; change 3 ≤ 3+_; omega
  · refine (List.prefix_append_right_inj _).mpr (List.IsPrefix.trans ?_ (rowsDs_pre c _))
    exact ⟨[limRow 5 6],by decide⟩

/-- **Equal last digits.** -/
theorem digits_save (h : Att (.low f)) {k m : ℕ} (hm : 0 < m) (hk : 2*m ≤ k) (e : expoL f.1 = c++List.replicate k g) :
    Saves f (m*eC g-1) := by
  obtain ⟨U,hU,_,t⟩ := tapeS_cut h e
  obtain ⟨o,b,_,_⟩ := tapeS_good h
  obtain ⟨j,rfl⟩ : ∃ j, k = j+m+m := ⟨k-2*m,by omega⟩
  rw [rowsDs_rep g U (by omega)] at t
  have two : 2 ≤ eC g := by unfold eC; split <;> omega
  rw [t] at b o
  obtain ⟨P,p,s,r,_,l⟩ := copies_joint hm (by rw [rowsD_len]; omega) b o
  rw [← t,rowsD_len,Nat.mul_comm] at l
  have : 2 ≤ m*eC g := by nlinarith
  exact .of h (by omega) p s r (by omega)

/-! ## Copies inside the last exponent -/

theorem copies_jump {p d a : ℕ} (ha : 4 ≤ a) (B : Pat) : ∀ k, relabel p d (RawTransientClosure.copies a B k) =
    RawTransientClosure.copies (a+d) (relabel p d B) k
  | 0 => rfl
  | k+1 => by
    rw [RawTransientClosure.copies,RawTransientClosure.copies,← copies_jump ha B k,relabel_len]
    unfold relabel
    rw [List.map_append,List.map_map,List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,jump,sh]
    split_ifs <;> omega

/-- The word ends in `k` copies of a segment of `w` rows. -/
def EndsIn (k w : ℕ) (X : Pat) : Prop := ∃ Y W : Pat, W.length = w ∧ X = Y++RawTransientClosure.copies (4+Y.length) W k

theorem EndsIn.place {k w : ℕ} {X : Pat} (h : EndsIn k w X) (U : Pat) (p : ℕ) : EndsIn k w (U++relabel p U.length X) := by
  obtain ⟨Y,W,l,rfl⟩ := h
  refine ⟨U++relabel p U.length Y,relabel p U.length W,by rw [relabel_len,l],?_⟩
  have e : relabel p U.length (Y++RawTransientClosure.copies (4+Y.length) W k) =
      relabel p U.length Y++relabel p U.length (RawTransientClosure.copies (4+Y.length) W k) := List.map_append ..
  rw [e,copies_jump (by omega),List.append_assoc]
  congr 3
  simp only [List.length_append,relabel_len]; omega

theorem product_place (U V : Pat) : product U V = U++relabel 0 U.length V := layer_mul.symm

theorem EndsIn.word {k w : ℕ} (e : ONote) (m : ℕ+) (h : EndsIn k w (cutW e)) : EndsIn k w (cutW (.oadd e m .zero)) := by
  obtain ⟨n,hn⟩ : ∃ n, (m:ℕ) = n+1 := ⟨m.natPred,(PNat.natPred_add_one m).symm⟩
  rw [cutW,hn,Compose.Tm.copies_step,cutW,product_place,product_place]
  simp only [relabel,List.map_nil,List.append_nil]
  exact .place (.place h _ _) _ _

/-- The last exponent, or an exponent in it reached by going to the last term again and again, ends in a term `ω^h·k`; `w = 1 + nN h`. -/
inductive LastTerm (k : ℕ) (w : ℕ) : ONote → Prop
  | here (h : ONote) (m : ℕ+) : (m:ℕ) = k → 1+nN h = w → LastTerm k w (.oadd h m .zero)
  | pow (g : ONote) (m : ℕ+) : LastTerm k w g → LastTerm k w (.oadd g m .zero)
  | tail (g : ONote) (m : ℕ+) (r : ONote) : LastTerm k w r → LastTerm k w (.oadd g m r)

theorem LastTerm.ends {k w : ℕ} (h : LastTerm k w g) : EndsIn k w (cutW g) := by
  induction h with
  | here h m e l =>
    refine ⟨[],layer 1 atomRows (cutW h),?_,?_⟩
    · rw [layer,List.length_append,relabel_len,nN_cut]; exact l
    · rw [cutW,cutW,product_place,e]; simp [relabel]
  | pow g m _ ih => exact .word g m ih
  | tail g m r _ ih => rw [cutW,product_place]; exact .place ih _ _

theorem rowsD_word (hg : g ≠ omegaNote.1) (U : Pat) :
    U++rowsD g (slot U) = (U++epsStep (slot U))++relabel (U.length+1) (U++epsStep (slot U)).length (cutW g) := by
  rw [rowsD,if_neg hg,Product.placed,List.append_assoc]
  have a : slot U-3 = U.length+1 := by rw [slot_eq]; omega
  have b : slot U-4+(epsStep (slot U)).length = (U++epsStep (slot U)).length := by rw [slot_eq,List.length_append]; omega
  rw [a,b]

theorem LastTerm.omega {k w : ℕ} (h : LastTerm k w omegaNote.1) : k = 1 := by
  change LastTerm k w (.oadd (.oadd .zero 1 .zero) 1 .zero) at h
  cases h with
  | here _ _ e _ => exact e.symm
  | pow _ _ h => cases h with
    | here _ _ e _ => exact e.symm
    | pow _ _ h => cases h
    | tail _ _ _ h => cases h
  | tail _ _ _ h => cases h

/-- **Equal terms at the end of the last exponent**, at any depth. -/
theorem terms_save (h : Att (.low f)) {k w m : ℕ} (hk : 2*m ≤ k) (hw : 2 ≤ m*w) (e : expoL f.1 = c++[g]) (l : LastTerm k w g) :
    Saves f (m*w-1) := by
  have hm : 0 < m := by rcases m with _|m; · omega
                        · omega
  have w0 : 0 < w := by rcases w with _|w; · omega
                        · omega
  obtain ⟨U,_,_,t⟩ := tapeS_cut h e
  obtain ⟨o,b,_,_⟩ := tapeS_good h
  have hg : g ≠ omegaNote.1 := by rintro rfl; have := l.omega; omega
  rw [rowsDs,rowsDs,rowsD_word hg] at t
  obtain ⟨Y,W,lw,q⟩ := l.ends.place (U++epsStep (slot U)) (U.length+1)
  obtain ⟨j,rfl⟩ : ∃ j, k = j+m+m := ⟨k-2*m,by omega⟩
  rw [q,← slot_eq] at t
  rw [t] at b o
  obtain ⟨P,p,s,r,_,l⟩ := copies_joint hm (by omega) b o
  rw [← t,lw,Nat.mul_comm] at l
  exact .of h (by omega) p s r (by omega)

/-! ## Last exponent finite: the row of the step counts as a copy -/

theorem copies_sh {a d : ℕ} (B : Pat) : ∀ k, (RawTransientClosure.copies a B k).map (mapRow (sh a d)) =
    RawTransientClosure.copies (a+d) (B.map (mapRow (sh a d))) k
  | 0 => rfl
  | k+1 => by
    rw [RawTransientClosure.copies,RawTransientClosure.copies,← copies_sh B k,List.length_map,
      List.map_append,List.map_map,List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro x _
    simp only [Function.comp_apply,sh]
    split_ifs <;> omega

theorem relabel_id (X : Pat) : relabel 0 0 X = X := by
  have e : jump 0 0 = id := by funext x; simp only [jump,sh,id]; split_ifs <;> omega
  unfold relabel
  have m : mapRow id = id := by funext r; simp [mapRow]
  rw [e,m,List.map_id]

theorem limRow_jump {s n p d : ℕ} (hn : 4 ≤ n) : mapRow (jump p d) (limRow s n) = limRow (jump p d s) (n+d) := by
  simp only [limRow,mapRow,List.map_cons,List.map_nil]
  rw [raised p d hn,raised p d (show 4 ≤ n+1 by omega),id_low p d (show 0 < 3 by decide),id_low p d (show 1 < 3 by decide),
    id_low p d (show 2 < 3 by decide),show n+1+d = n+d+1 by omega]

theorem finite_rows (n : ℕ+) (U : Pat) : U++rowsD (.oadd .zero n .zero) (slot U) =
    (U++[BOGainMultiplication.stub (slot U)])++
      RawTransientClosure.copies (slot (U++[BOGainMultiplication.stub (slot U)])) [limRow (slot U) (slot U+1)] (n+1) := by
  have hg : ONote.oadd .zero n .zero ≠ omegaNote.1 := by intro q; injection q with q; cases q
  have x : cutW (.oadd .zero n .zero) = RawTransientClosure.copies 4 atomRows n := by
    rw [cutW,cutW,product_place]; simp [layer,relabel]
  rw [rowsD_word hg,x,copies_jump (by decide),Nat.add_comm (n:ℕ) 1,copies_add _ _ 1 n,copies_sh]
  have y : relabel (U.length+1) (U++epsStep (slot U)).length atomRows = [limRow (slot U) (slot U+2)] := by
    have l : (U++epsStep (slot U)).length = U.length+2 := by rw [List.length_append]; rfl
    rw [l,slot_eq]
    change [mapRow (jump (U.length+1) (U.length+2)) (limRow 3 4)] = _
    rw [limRow_jump (by decide)]
    congr 2
    unfold jump; rw [if_pos rfl]; omega
  have z : ([limRow (slot U) (slot U+1)] : Pat).map (mapRow (sh (slot (U++[BOGainMultiplication.stub (slot U)])) ([limRow (slot U) (slot U+1)].length*1))) =
      [limRow (slot U) (slot U+2)] := by
    simp only [List.map_cons,List.map_nil,List.length_singleton,slot_eq,List.length_append]
    rw [limRow_shift (by omega)]
    simp only [limRow,sh,List.cons.injEq,Prod.mk.injEq,and_true,true_and]
    refine ⟨?_,?_,?_⟩ <;> split_ifs <;> omega
  rw [y,z]
  have o : RawTransientClosure.copies (slot (U++[BOGainMultiplication.stub (slot U)])) [limRow (slot U) (slot U+1)] 1 = [limRow (slot U) (slot U+1)] := by
    have i : ∀ a, sh a 0 = id := fun a => by funext x; simp [sh]
    simp [RawTransientClosure.copies,mapRow,i]
  rw [o]
  have s : 4+(U++epsStep (slot U)).length = slot (U++[BOGainMultiplication.stub (slot U)])+[limRow (slot U) (slot U+1)].length*1 := by
    simp only [slot_eq,List.length_append]; rfl
  rw [s]
  simp only [List.append_assoc]
  rfl

/-- **Last digit `ω^n`, `n` finite.** -/
theorem finite_save (h : Att (.low f)) {n : ℕ+} {m : ℕ} (h2 : 2 ≤ m) (hm : 2*m ≤ n+1) (e : expoL f.1 = c++[.oadd .zero n .zero]) :
    Saves f (m-1) := by
  obtain ⟨U,_,_,t⟩ := tapeS_cut h e
  obtain ⟨o,b,_,_⟩ := tapeS_good h
  obtain ⟨j,hj⟩ : ∃ j, (n:ℕ)+1 = j+m+m := ⟨n+1-2*m,by omega⟩
  rw [rowsDs,rowsDs,finite_rows,hj] at t
  rw [t] at b o
  obtain ⟨P,p,s,r,_,l⟩ := copies_joint (by omega) (by simp) b o
  rw [← t,List.length_singleton,Nat.one_mul] at l
  exact .of h (by omega) p s r (by omega)

/-! ## Chains: every row over the row before it -/

/-- `i` limit rows from position `n+1` on, each over the row before it. -/
def chainRun (n i : ℕ) : Pat := (List.range i).map fun k => limRow (n+k) (n+k+1)

theorem chainRun_len (n i : ℕ) : (chainRun n i).length = i := by simp [chainRun]

theorem chainRun_add (n i j : ℕ) : chainRun n (i+j) = chainRun n i++chainRun (n+i) j := by
  simp only [chainRun,List.range_add,List.map_append,List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply,Nat.add_assoc]

theorem chainRun_one (n : ℕ) : chainRun n 1 = [limRow n (n+1)] := rfl

theorem chainRun_jump {n p d : ℕ} (hn : 4 ≤ n) (i : ℕ) : relabel p d (chainRun n i) = chainRun (n+d) i := by
  unfold relabel chainRun
  rw [List.map_map]
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_apply]
  rw [limRow_jump (by omega),raised p d (show 4 ≤ n+k by omega)]
  congr 1 <;> omega

/-- The word ends in a limit row over some row from `b` on and `i` further rows, each over the row before it. -/
def ChainEnd (b i : ℕ) (X : Pat) : Prop := ∃ (Y : Pat) (s : ℕ), b ≤ s ∧ 3 ≤ s ∧ s ≤ Y.length+3 ∧ X = Y++(limRow s (Y.length+4)::chainRun (Y.length+4) i)

theorem ChainEnd.place {i : ℕ} {X : Pat} (h : ChainEnd 3 i X) (U : Pat) (p : ℕ) :
    ChainEnd (3+min p U.length) i (U++relabel p U.length X) := by
  obtain ⟨Y,s,_,a,b,rfl⟩ := h
  refine ⟨U++relabel p U.length Y,jump p U.length s,?_,?_,?_,?_⟩
  · unfold jump sh; split_ifs <;> omega
  · unfold jump sh; split_ifs <;> omega
  · simp only [List.length_append,relabel_len]; unfold jump sh; split_ifs <;> omega
  · have e : relabel p U.length (Y++(limRow s (Y.length+4)::chainRun (Y.length+4) i)) =
        relabel p U.length Y++(mapRow (jump p U.length) (limRow s (Y.length+4))::relabel p U.length (chainRun (Y.length+4) i)) := by
      simp [relabel]
    rw [e,limRow_jump (by omega),chainRun_jump (by omega),List.append_assoc]
    simp only [List.length_append,relabel_len]
    congr 3 <;> congr 1 <;> omega

theorem ChainEnd.low {b b' i : ℕ} {X : Pat} (h : ChainEnd b i X) (l : b' ≤ b) : ChainEnd b' i X := by
  obtain ⟨Y,s,a,r⟩ := h
  exact ⟨Y,s,l.trans a,r⟩

theorem ChainEnd.short {b i : ℕ} {X : Pat} (h : ChainEnd b (i+1) X) : ChainEnd b i X := by
  obtain ⟨Y,s,a,_,d,rfl⟩ := h
  refine ⟨Y++[limRow s (Y.length+4)],Y.length+4,by omega,by omega,by simp,?_⟩
  rw [Nat.add_comm i 1,chainRun_add,chainRun_one,List.append_assoc]
  simp only [List.length_append,List.length_singleton,List.singleton_append]

theorem ChainEnd.two {b : ℕ} {X : Pat} : ∀ {i : ℕ}, 0 < i → ChainEnd b i X → ChainEnd b 1 X
  | 1, _, h => h
  | i+2, _, h => .two (Nat.succ_pos i) h.short

/-- The towers `0, 1, ω, ω^ω, …` -/
def towE : ℕ → ONote
  | 0 => .zero
  | i+1 => .oadd (towE i) 1 .zero

theorem towE_rows : ∀ i, cutW (towE (i+1)) = limRow 3 4::chainRun 4 i
  | 0 => by decide
  | i+1 => by
    have one : ((1:ℕ+):ℕ) = 0+1 := rfl
    rw [towE,cutW,one,Compose.Tm.copies_step,cutW,product_place,product_place,towE_rows i]
    have a : relabel 1 atomRows.length (limRow 3 4::chainRun 4 i) = limRow 4 5::chainRun 5 i := by
      change mapRow (jump 1 1) (limRow 3 4)::relabel 1 1 (chainRun 4 i) = _
      rw [chainRun_jump (by decide)]; rfl
    rw [layer,a,Nat.add_comm i 1,chainRun_add,chainRun_one]
    simp only [RawTransientClosure.copies,List.length_nil,List.nil_append,relabel,List.map_nil,List.append_nil]
    have z := relabel_id (atomRows++limRow 4 5::chainRun 5 i)
    unfold relabel at z
    rw [z]; rfl

theorem ChainEnd.word {i : ℕ} (e : ONote) (m : ℕ+) (h : ChainEnd 3 i (layer 1 atomRows (cutW e))) : ChainEnd 3 i (cutW (.oadd e m .zero)) := by
  obtain ⟨n,hn⟩ : ∃ n, (m:ℕ) = n+1 := ⟨m.natPred,(PNat.natPred_add_one m).symm⟩
  rw [cutW,hn,Compose.Tm.copies_step,cutW,product_place,product_place]
  simp only [relabel,List.map_nil,List.append_nil]
  exact (h.place _ 0).low (by omega)

/-- The last exponent, or an exponent in it reached by going to the last term again and again, ends in a term `ω^h·m` with `h` the tower of height `i`. -/
inductive LastTower (i : ℕ) : ONote → Prop
  | here (m : ℕ+) : LastTower i (.oadd (towE i) m .zero)
  | pow (g : ONote) (m : ℕ+) : LastTower i g → LastTower i (.oadd g m .zero)
  | tail (g : ONote) (m : ℕ+) (r : ONote) : LastTower i r → LastTower i (.oadd g m r)

theorem LastTower.ends {i : ℕ} (h : LastTower i g) : ChainEnd 3 i (cutW g) := by
  induction h with
  | here m =>
    refine .word _ m ⟨[],3,le_rfl,le_rfl,le_rfl,?_⟩
    have q := towE_rows i
    have one : ((1:ℕ+):ℕ) = 0+1 := rfl
    rw [towE,cutW,one,Compose.Tm.copies_step,cutW,product_place,product_place] at q
    simp only [RawTransientClosure.copies,List.length_nil,List.nil_append,relabel,List.map_nil,List.append_nil] at q
    have z := relabel_id (layer 1 atomRows (cutW (towE i)))
    unfold relabel at z
    rw [z] at q
    exact q
  | pow g m _ ih => exact .word g m ((ih.place atomRows 1).low (by omega))
  | tail g m r _ ih => rw [cutW,product_place]; exact (ih.place _ _).low (by omega)

/-- The shortest tape ends in the chain of the last exponent. -/
theorem chain_tape (h : Att (.low f)) {i : ℕ} (e : expoL f.1 = c++[g]) (hg : g ≠ omegaNote.1) (l : LastTower i g) :
    ∃ U : Pat, stem++firstTwo <+: stem++U ∧ ChainEnd 7 i (tapeS (.low f)) := by
  obtain ⟨U,hU,p,t⟩ := tapeS_cut h e
  refine ⟨U,p,?_⟩
  rw [t,rowsDs,rowsDs,rowsD_word hg]
  refine (l.ends.place _ _).low ?_
  have : (epsStep (slot U)).length = 2 := rfl
  rw [List.length_append]; omega

/-- A last digit `ω^ω` also ends in a chain of two rows. -/
theorem omega_tape (h : Att (.low f)) (e : expoL f.1 = c++[omegaNote.1]) : ChainEnd 7 1 (tapeS (.low f)) := by
  obtain ⟨U,hU,_,t⟩ := tapeS_cut h e
  rw [t,rowsDs,rowsDs,rowsD,if_pos rfl]
  refine ⟨U++[BOGainMultiplication.stub (slot U)],slot U,by rw [slot_eq]; omega,by rw [slot_eq]; omega,by simp [slot_eq]; try omega,?_⟩
  rw [chainRun_one,List.append_assoc]
  simp only [List.length_append,List.length_singleton,slot_eq,List.singleton_append]
  rw [show 4+U.length+1 = U.length+1+4 by omega,show 4+U.length+2 = U.length+1+4+1 by omega]

theorem tape_first (h : Att (.low f)) : stem++firstTwo <+: stem++tapeS (.low f) := by
  obtain ⟨U,_,p,t⟩ := tapeS_cut (c:=expoL f.1) (d:=[]) h (by simp)
  rw [t]; exact p

/-- **One row for the last two**, when the second is over the first. -/
theorem pair_save (h : Att (.low f)) (l : ChainEnd 7 1 (tapeS (.low f))) : Saves f 1 := by
  obtain ⟨o,b,_,_⟩ := tapeS_good h
  have p := tape_first h
  obtain ⟨Y,s,a,_,d,e⟩ := l
  rw [chainRun_one] at e
  have n : (stem++Y).length = Y.length+3 := by simp [stem,base,Above.leaf]
  have q : stem++tapeS (.low f) = (stem++Y)++[limRow s ((stem++Y).length+1),limRow ((stem++Y).length+1) ((stem++Y).length+2)] := by
    rw [e,n,List.append_assoc]
  have r := b.rank
  have st := b.root.stable
  rw [q] at o r st
  have pre : stem++firstTwo <+: stem++Y := by
    refine List.prefix_of_prefix_length_le p (by rw [q]; exact List.prefix_append ..) ?_
    rw [n]; change 5 ≤ _; omega
  obtain ⟨o',s',r',_⟩ := pair_joint pre (by omega) (by omega) o st r
  exact .of h Nat.one_pos o' s' r' (by rw [q]; simp; try omega)

/-- **The second half of a chain.** A chain of `q+k` rows after its first row needs `q+1` rows, `k < q`. -/
theorem chain_save (h : Att (.low f)) {q k : ℕ} (hk : 2 ≤ k) (hq : k < q) (l : ChainEnd 7 (q+k) (tapeS (.low f))) : Saves f (k-1) := by
  obtain ⟨o,b,_,_⟩ := tapeS_good h
  obtain ⟨Y,s,a,_,d,e⟩ := l
  have n : (stem++Y).length = Y.length+3 := by simp [stem,base,Above.leaf]
  obtain ⟨N,hN⟩ : ∃ N, Y.length+4 = N := ⟨_,rfl⟩
  rw [hN] at e
  obtain ⟨i,rfl⟩ : ∃ i, k = i+1 := ⟨k-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j, q = i+j := ⟨q-i,by omega⟩
  have hB : (limRow s N::chainRun N i).length = i+1 := by simp [chainRun_len]
  have hK : (chainRun (N+i) j).length = j := chainRun_len ..
  have im : (limRow s N::chainRun N i).map (mapRow (moveAt s ((stem++Y).length+1) (N+(i+j)) ((limRow s N::chainRun N i).length+(chainRun (N+i) j).length))) =
      chainRun (N+(i+j)) (i+1) := by
    rw [hB,hK,n,show Y.length+3+1 = N by omega,Nat.add_comm i 1,chainRun_add,chainRun_one,List.map_cons,List.singleton_append]
    congr 1
    · simp only [limRow,mapRow,moveAt,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> split_ifs <;> omega
    · unfold chainRun
      rw [List.map_map]
      apply List.map_congr_left
      intro x _
      simp only [Function.comp_apply,limRow,mapRow,moveAt,List.map_cons,List.map_nil,List.cons.injEq,Prod.mk.injEq,and_true]
      refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> split_ifs <;> omega
  have t : stem++tapeS (.low f) = (stem++Y)++(limRow s N::chainRun N i)++chainRun (N+i) j++chainRun (N+(i+j)) (i+1) := by
    rw [e,chainRun_add N (i+j) (i+1),chainRun_add N i j]; simp only [List.append_assoc,List.cons_append]
  have r := b.rank
  have st := b.root.stable
  have len := congrArg List.length t
  rw [t,← im] at o r st
  simp only [List.length_append,hB,hK,chainRun_len] at len
  obtain ⟨o',s',r',_⟩ := move_joint (H:=stem++Y) (B:=limRow s N::chainRun N i) (K:=chainRun (N+i) j) (s:=s) (u:=N+(i+j)) (by omega) (by simp) (by omega)
    (by omega) (by rw [List.length_append,hB]; omega) (by simp only [List.length_append,hB,hK] at n ⊢; omega) (by
      intro r m x hx
      rw [n]
      rcases List.mem_cons.mp m with rfl|m
      · simp only [limRow,List.mem_cons,List.not_mem_nil,or_false] at hx; omega
      · obtain ⟨y,_,rfl⟩ := List.mem_map.mp m
        simp only [limRow,List.mem_cons,List.not_mem_nil,or_false] at hx; omega) o st r
  refine .of h (by omega) o' s' r' ?_
  simp only [List.length_append,hB,hK,List.length_singleton,List.length_append] at len ⊢
  omega

theorem towE_nf : ∀ i, (towE i).NF
  | 0 => .zero
  | i+1 => @ONote.NF.oadd_zero _ _ (towE_nf i)

/-- The tower `ω^ω^…` as a notation: `0, 1, ω, ω^ω, …`. -/
def towF (i : ℕ) : NONote := ⟨towE i,towE_nf i⟩

theorem towF_zero : (towF 0).repr = 0 := rfl
theorem towF_succ (i : ℕ) : (towF (i+1)).repr = (ω:O)^(towF i).repr := by
  change ONote.repr (.oadd (towE i) 1 .zero) = _
  simp [ONote.repr]; rfl

theorem towF_att (i : ℕ) : Att (.low (towF (i+2))) := by
  refine .inr ?_
  rw [towF_succ]
  refine isSuccLimit_opow_left isSuccLimit_omega0 ?_
  rw [towF_succ]; exact (opow_pos _ omega0_pos).ne'

theorem towE_len (i : ℕ) : nN (towE (i+1)) = i+1 := by rw [← nN_cut,towE_rows]; simp [chainRun_len]

theorem tow_cost {i : ℕ} (hi : i ≠ 1) : wN eC (towF (i+2)).1 = i+3 := by
  change (1:ℕ)*eC (towE (i+1))+0 = _
  have : towE (i+1) ≠ omegaNote.1 := by
    intro q
    have := congrArg nN q
    rw [towE_len] at this
    exact hi (by change i+1 = 2 at this; omega)
  rw [eC,if_neg this,towE_len]; omega

theorem tow_chain {i : ℕ} (hi : i ≠ 1) : ChainEnd 7 i (tapeS (.low (towF (i+2)))) := by
  have : towE (i+1) ≠ omegaNote.1 := by
    intro q
    have := congrArg nN q
    rw [towE_len] at this
    exact hi (by change i+1 = 2 at this; omega)
  obtain ⟨_,_,l⟩ := chain_tape (towF_att i) (c:=[]) (g:=towE (i+1)) rfl this (.here 1)
  exact l

/-- **Rank `ε_(ω^ω)`**: 8 rows in the joint class, 9 in the recursive class. -/
theorem omega_joint : Saves (towF 3) 1 ∧ 6+wN eC (towF 3).1 = 9 :=
  ⟨pair_save (towF_att 1) (omega_tape (towF_att 1) (c:=[]) rfl),by decide⟩

/-- **Towers**: at `ε_f`, `f = ω^(ω^(…))` a tower of `i+1` letters `ω`, `i ≥ 2`, the class needs `i+9` rows. The joint class has a tape with `i+8` rows, and
one with `q+10` rows for `i = q+k`, `2 ≤ k < q`. -/
theorem tower_joint {i : ℕ} (hi : 2 ≤ i) : 6+wN eC (towF (i+2)).1 = i+9 ∧ Saves (towF (i+2)) 1 ∧
    ∀ q k, 2 ≤ k → k < q → i = q+k → Saves (towF (i+2)) (k-1) := by
  have l := tow_chain (i:=i) (by omega)
  refine ⟨by rw [tow_cost (by omega)]; omega,pair_save (towF_att i) (l.two (by omega)),fun q k a b e => ?_⟩
  subst e
  exact chain_save (towF_att _) a b l

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.digits_save
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.terms_save
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.finite_save
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.pair_save
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.chain_save
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.omega_joint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.tower_joint
