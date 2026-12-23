import LogicUnity.CrossRepo.RoadCrossRootUniqFar
import LogicUnity.CrossRepo.RoadCrossRootOpsArith

/-!
# CROSS-ROOT: the joint class has shorter tapes than the recursive class

A row `againRow` copies everything from a given row on. If a tape ends in `k` copies of a segment `W`, the last `m` copies can be replaced by such a row,
`2m ≤ k`; one unary call leads back to the long tape. So the short tape lies in `OrdZ` whenever the long one does.

* **`copies_joint`**: this step, for every block that ends in copies.
* **`digit_joint`**: if `f < ω^ω` and the last digit of `f` is `(X, k)`, `2m ≤ k`, `m > 0`, there is a stable tape of `OrdZ` of rank `ε_f`, outside the
  recursive class, with `m(2+|X|) - 1` rows fewer than the shortest tape of the recursive class. (`half_tape` has `k = 2m` and does not speak about `OrdZ`.)
* **`eps_joint`**: rank `ε_n`, `n ≥ 1`: `2n+7-2m` rows in `OrdZ` for every `m > 0` with `2m ≤ n+1`; the recursive class needs `2n+6`. With the largest `m` this
  is `2m+5` rows for `n = 2m-1` and `2m+7` rows for `n = 2m`.
* **`seed_joint`**: rank `ε₀`: 5 rows in `OrdZ`; the recursive class needs 6.
* **`joint_gap`**: a tape of `OrdZ` at least `n` rows shorter than every tape of the recursive class of its rank; that the class has one is not stated (true for `eps_joint`, by `class_ranks`).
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

/-- The copying row is one unary call away from the tape with the second copy written out. -/
theorem again_unary {H B : Pat} (v : Valid (H++B)) (s : Stable (H++B)) (hH : 2 ≤ H.length) (pos : 0 < B.length) :
    Unary (H++B++[againRow (H.length+1) (H++B).length]) (H++B++liftAt (H.length+1) B.length B) := by
  have cp := again_copy v hH pos
  exact .inr (.inl ⟨short_case v (show 3 ≤ 4 by decide) (by rw [cp]; exact Option.some_ne_none _),
    stable_M (RawTransientClosure.valid_concat v v) (RawTransientClosure.stable_concat v s s) cp⟩)

/-- The in-place tape of every rank `ω^(val t)`, `val t < ε_(ω^ω)`, lies in `OrdZ`. -/
theorem place_joint {t : Compose.Tm} (h : Compose.Tm.Nf t) (l : Compose.Tm.val t < powerLimit) :
    OrdZ (stem++Compose.Tm.pTape t) := by
  have b := Compose.Tm.pTape_block h l
  exact .block (Assembled.path b.linked (least_reached epsilon_jump 0 h l) b.rank (powerLimit_omega l))

theorem shift_copies (a : ℕ) (B : Pat) (j m : ℕ) :
    (RawTransientClosure.copies a B m).map (mapRow (sh a (B.length*(j+m)))) =
      ((RawTransientClosure.copies a B m).map (mapRow (sh a (B.length*j)))).map (mapRow (sh (a+B.length*j) (B.length*m))) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro r _
  simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply,sh,Nat.mul_add]
  split_ifs <;> omega

/-- **The step.** The last `m` of `j+m+m` copies are replaced by one row. -/
theorem copies_joint {U W : Pat} {j m : ℕ} {a : O} (hm : 0 < m) (hW : 0 < W.length)
    (b : Block (U++RawTransientClosure.copies (slot U) W (j+m+m)) a)
    (o : OrdZ (stem++(U++RawTransientClosure.copies (slot U) W (j+m+m)))) :
    ∃ P : Pat, OrdZ P ∧ Stable P ∧ HasRankRaw P a ∧ stem <+: P ∧
      P.length+W.length*m = (stem++(U++RawTransientClosure.copies (slot U) W (j+m+m))).length+1 := by
  have r := b.rank
  have v := b.root.valid
  have s := b.root.stable
  have len := RawTransientClosure.copies_len (slot U) W (j+m+m)
  rw [copies_add (slot U) W (j+m) m,copies_add (slot U) W j m,shift_copies] at r v s o
  have cl : ((RawTransientClosure.copies (slot U) W m).map (mapRow (sh (slot U) (W.length*j)))).length = W.length*m := by
    rw [List.length_map,RawTransientClosure.copies_len]
  have cj := RawTransientClosure.copies_len (slot U) W j
  rw [← cl] at r v s o
  generalize (RawTransientClosure.copies (slot U) W m).map (mapRow (sh (slot U) (W.length*j))) = B at r v s o cl
  generalize RawTransientClosure.copies (slot U) W j = V at r v s o cj
  have h : slot U+W.length*j = (stem++(U++V)).length+1 := by
    simp only [List.length_append,cj,slot,stem,base,Above.leaf]; simp; omega
  have e : stem++(U++(V++B++B.map (mapRow (sh (slot U+W.length*j) B.length)))) =
      (stem++(U++V))++B++liftAt ((stem++(U++V)).length+1) B.length B := by
    rw [h]; simp only [List.append_assoc]; rfl
  rw [e] at r v s o
  have hB : 0 < B.length := by rw [cl]; positivity
  have vP : Valid ((stem++(U++V))++B) := v.prefix ((List.prefix_append base _).trans (by simp only [stem,List.append_assoc]; exact List.prefix_refl _)) (List.prefix_append ..)
  have sP : Stable ((stem++(U++V))++B) := stable_prefix v s (List.prefix_append ..)
  have hH : 2 ≤ (stem++(U++V)).length := by simp [stem,base]
  obtain ⟨x,y,z⟩ := again_rank vP sP hH hB r
  refine ⟨_,.back o x (again_unary vP sP hH hB),y,z,⟨_,by simp only [List.append_assoc]; rfl⟩,?_⟩
  simp only [List.length_append,List.length_singleton,len,cl,cj,Nat.mul_add]
  omega

/-- No tape of the recursive class of rank `ε_f`, `f < ω^ω`, is shorter than `stem ++ tapeS (.low f)`. -/
theorem class_floor {f : NONote} (l : f.repr < (ω:O)^(ω:O)) {Q : Pat} (h : TreeIn Q) (r : HasRankRaw Q (ε_ f.repr)) :
    (stem++tapeS (.low f)).length ≤ Q.length := not_lt.mp fun k => short_not_class l r k h

/-- **The last digit.** -/
theorem digit_joint {f : NONote} (l : f.repr < (ω:O)^(ω:O)) {ds : Digits} {X : Pat} {k m : ℕ} (hm : 0 < m) (hk : 2*m ≤ k)
    (e : Compose.Tm.epsDig f.1 = ds++[(X,k)]) :
    ∃ P : Pat, OrdZ P ∧ Stable P ∧ HasRankRaw P (ε_ f.repr) ∧ stem <+: P ∧ ¬ TreeIn P ∧
      P.length+m*(2+X.length) = (stem++tapeS (.low f)).length+1 := by
  have hv : Compose.Tm.val (.ep f .z) < powerLimit := by
    rw [Compose.Tm.val_atom]; exact epsilon_jump.normal.strictMono l
  have o := place_joint (Compose.Tm.nf_atom f) hv
  have b := Compose.Tm.pTape_block (Compose.Tm.nf_atom f) hv
  rw [Compose.Tm.val_atom,Compose.Tm.eps_fix] at b
  have len := place_class l
  have w : Compose.Tm.pTape (.ep f .z) = epsilonBody (Compose.Tm.epsDig f.1) := atom_tape f
  obtain ⟨j,rfl⟩ : ∃ j, k = j+m+m := ⟨k-2*m,by omega⟩
  rw [w,e,epsilonBody,emit_append] at b len o
  generalize emitDigits epsStep rootZero ds = U at b len o
  have wl : (Product.placed epsStep X (slot U)).length = 2+X.length := by
    rw [Product.placed,List.length_append,relabel_len]; rfl
  obtain ⟨P,p,s,r,q,c⟩ := copies_joint (U:=U) (W:=Product.placed epsStep X (slot U)) hm (by rw [wl]; omega) b o
  have c' : P.length+m*(2+X.length) = (stem++tapeS (.low f)).length+1 := by
    rw [List.length_append (as:=stem) (bs:=tapeS _),← len,← List.length_append,Nat.mul_comm,← wl]
    exact c
  have two : 2 ≤ m*(2+X.length) := by nlinarith
  exact ⟨P,p,s,r,q,short_not_class l r (by omega),c'⟩

/-- The in-place tape of `ε_n` with `n+1` equal steps after its first row. -/
def stepsT (n : ℕ) : Pat := [nodeRow 3 4]++RawTransientClosure.copies (slot [nodeRow 3 4]) (epsStep 5) (n+1)

theorem stepsT_succ (n : ℕ) : stepsT (n+1) = stepsT n++placed epsStep [] (slot (stepsT n)) := by
  have e : slot (stepsT n) = 5+2*(n+1) := by
    simp only [slot,stepsT,List.length_append,RawTransientClosure.copies_len]; simp [epsStep]; omega
  rw [e]
  unfold stepsT
  rw [RawTransientClosure.copies,List.append_assoc]
  congr 2
  simp [epsStep,Product.placed,relabel,BOGainMultiplication.stub,nodeRow,mapRow,sh,slot]; omega

theorem stepsT_asm : ∀ n : ℕ, Assembled (stepsT n) (ε_ (n:O))
  | 0 => by
    have h := first_asm
    have e : Product.advance atomRows = stepsT 0 := by decide
    rw [e] at h; exact_mod_cast h
  | n+1 => by
    have h := (stepsT_asm n).index unit_asm (one_lt_omega0.trans_le (left_le_opow _ omega0_pos))
    rw [← stepsT_succ] at h
    exact_mod_cast h

/-- **Rank `ε_n`, `n ≥ 1`**: the joint class has a tape with `2n+7-2m` rows for every `m > 0` with `2m ≤ n+1`; every tape of the recursive class of
this rank has at least `2n+6` rows. -/
theorem eps_joint {n m : ℕ} (hm : 0 < m) (hn : 2*m ≤ n+1) :
    (∃ P : Pat, OrdZ P ∧ Stable P ∧ HasRankRaw P (ε_ (n:O)) ∧ P.length+2*m = 2*n+7 ∧ ¬ TreeIn P) ∧
    ∀ Q, TreeIn Q → HasRankRaw Q (ε_ (n:O)) → 2*n+6 ≤ Q.length := by
  obtain ⟨j,hj⟩ : ∃ j, n+1 = j+m+m := ⟨n+1-2*m,by omega⟩
  have rp : (NONote.ofNat n).repr = (n:O) := nat_repr _
  have l : (NONote.ofNat n).repr < (ω:O)^(ω:O) := by rw [rp]; exact nat_low _
  have low : ∀ Q, TreeIn Q → HasRankRaw Q (ε_ (n:O)) → 2*n+6 ≤ Q.length := by
    intro Q hQ rQ
    have q := class_floor l hQ (by rwa [rp])
    have c : (stem++tapeS (.low (NONote.ofNat n))).length = 2*n+6 := by
      rcases n with _|n
      · exact seed_shorter.2.2.2.2.2
      · rw [List.length_append,← place_class l,atom_tape]
        have dg : Compose.Tm.epsDig (NONote.ofNat (n+1)).1 = [([],n+1)] := rfl
        rw [dg,epsilonBody,emit_len epsStep 2 (fun _ => rfl)]
        have z : rootZero.length = 3 := by decide
        simp [stem,base,Above.leaf,z]; omega
    omega
  have a := stepsT_asm n
  have b := a.block
  have o : OrdZ (stem++stepsT n) := .block a
  unfold stepsT at b o
  rw [hj] at b o
  obtain ⟨P,p,s,r,_,c⟩ := copies_joint (W:=epsStep 5) hm (by decide) b o
  have c' : P.length+2*m = 2*n+7 := by
    simp only [List.length_append,RawTransientClosure.copies_len] at c
    simp [stem,base,Above.leaf,epsStep] at c
    omega
  exact ⟨⟨P,p,s,r,c',fun h => by have := low P h r; omega⟩,low⟩

/-- For every `n` a tape of `OrdZ` at least `n` rows shorter than every tape of the recursive class of its rank. That there is such a tape is not stated. -/
theorem joint_gap (n : ℕ) : ∃ (P : Pat) (x : O), OrdZ P ∧ Stable P ∧ HasRankRaw P x ∧
    ∀ Q, TreeIn Q → HasRankRaw Q x → P.length+n ≤ Q.length := by
  obtain ⟨⟨P,o,s,r,e,_⟩,b⟩ := eps_joint (n:=2*(n+1)) (m:=n+1) (Nat.succ_pos n) (by omega)
  exact ⟨P,_,o,s,r,fun Q h q => by have := b Q h q; omega⟩

/-- **Rank `ε₀`**: 5 rows in the joint class, at least 6 in the recursive class. -/
theorem seed_joint : OrdZ RankWidth.seed ∧ HasRankRaw RankWidth.seed ε₀ ∧ RankWidth.seed.length = 5 ∧ ¬ TreeIn RankWidth.seed ∧
    ∀ Q, TreeIn Q → HasRankRaw Q ε₀ → 6 ≤ Q.length := by
  obtain ⟨_,_,r,_,a,b⟩ := seed_shorter
  refine ⟨?_,r,a,seed_not_class,fun Q hQ rQ => ?_⟩
  · have h : ((askF 8 RankWidth.seed).bind id).isSome = true := by decide +kernel
    cases e : askF 8 RankWidth.seed with
    | none => rw [e] at h; exact absurd h (by simp)
    | some u => cases u with
      | none => rw [e] at h; exact absurd h (by simp)
      | some t => exact ordL_iff.mp (askF_in 8 e)
  · rw [← b]
    exact not_lt.mp fun k => short_not_class (f:=0) (opow_pos _ omega0_pos) rQ k hQ

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.digit_joint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.eps_joint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.joint_gap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seed_joint
