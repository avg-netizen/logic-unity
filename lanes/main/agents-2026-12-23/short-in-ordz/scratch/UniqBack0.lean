import LogicUnity.CrossRepo.RoadCrossRootUniqFar
import LogicUnity.CrossRepo.RoadCrossRootOpsArith

/-!
# CROSS-ROOT: the joint class has shorter tapes than the recursive class

The copying row of `half_tape` leads by one unary call to the in-place tape of rank `ε_f`, which is over an assembled block. So the short tapes lie in `OrdZ`.

* **`half_joint`**: if `f < ω^ω` and the last digit of `f` is `(X, 2m)`, `m > 0`, there is a stable tape of `OrdZ` of rank `ε_f`, outside the recursive
  class, with `m(2+|X|) - 1` rows fewer than every tape of the recursive class of this rank can have at least.
* **`half_nat_joint`**: rank `ε_(2m)`, `m > 0`: `2m+7` rows in `OrdZ`; every tape of the recursive class of this rank has `4m+6` rows or more.
* **`seed_joint`**: rank `ε₀`: 5 rows in `OrdZ`; every tape of the recursive class of this rank has 6 rows or more.
* **`joint_gap`**: the difference has no bound.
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

/-- **The short tapes of `half_tape` lie in the joint class.** -/
theorem half_joint {f : NONote} (l : f.repr < (ω:O)^(ω:O)) {ds : Digits} {X : Pat} {m : ℕ} (hm : 0 < m)
    (e : Compose.Tm.epsDig f.1 = ds++[(X,2*m)]) :
    ∃ P : Pat, OrdZ P ∧ Stable P ∧ HasRankRaw P (ε_ f.repr) ∧ stem <+: P ∧ ¬ TreeIn P ∧
      P.length+m*(2+X.length) = (stem++tapeS (.low f)).length+1 ∧
      ∀ Q, TreeIn Q → HasRankRaw Q (ε_ f.repr) → P.length+m*(2+X.length) ≤ Q.length+1 := by
  have hv : Compose.Tm.val (.ep f .z) < powerLimit := by
    rw [Compose.Tm.val_atom]; exact epsilon_jump.normal.strictMono l
  have o := place_joint (Compose.Tm.nf_atom f) hv
  have b := Compose.Tm.pTape_block (Compose.Tm.nf_atom f) hv
  rw [Compose.Tm.val_atom,Compose.Tm.eps_fix] at b
  have len := place_len l
  have w : Compose.Tm.pTape (.ep f .z) = epsilonBody (Compose.Tm.epsDig f.1) := atom_tape f
  rw [w,e,epsilonBody,emit_append] at b len o
  generalize emitDigits epsStep rootZero ds = U at b len o
  change Block (U++RawTransientClosure.copies (slot U) (Product.placed epsStep X (slot U)) (2*m)) _ at b
  change (U++RawTransientClosure.copies (slot U) (Product.placed epsStep X (slot U)) (2*m)).length = _ at len
  change OrdZ (stem++(U++RawTransientClosure.copies (slot U) (Product.placed epsStep X (slot U)) (2*m))) at o
  have wl : (Product.placed epsStep X (slot U)).length = 2+X.length := by
    rw [Product.placed,List.length_append,relabel_len]; rfl
  generalize Product.placed epsStep X (slot U) = W at b len wl o
  rw [Nat.two_mul,copies_add] at b len o
  have cl := RawTransientClosure.copies_len (slot U) W m
  rw [← cl] at b len o
  generalize RawTransientClosure.copies (slot U) W m = B at b len cl o
  have a : stem++(U++(B++B.map (mapRow (sh (slot U) B.length)))) =
      (stem++U)++B++liftAt ((stem++U).length+1) B.length B := by
    simp only [List.append_assoc]; rfl
  have r := b.rank
  have v := b.root.valid
  have s := b.root.stable
  rw [a] at r v s o
  have hB : 0 < B.length := by rw [cl,wl]; positivity
  have vP : Valid ((stem++U)++B) := v.prefix ((List.prefix_append base _).trans (by simp only [stem,List.append_assoc]; exact List.prefix_refl _)) (List.prefix_append ..)
  have sP : Stable ((stem++U)++B) := stable_prefix v s (List.prefix_append ..)
  have hH : 2 ≤ (stem++U).length := by simp [stem,base]
  obtain ⟨x,y,z⟩ := again_rank vP sP hH hB r
  have c : ((stem++U)++B++[againRow ((stem++U).length+1) ((stem++U)++B).length]).length+m*(2+X.length) =
      (stem++tapeS (.low f)).length+1 := by
    rw [List.length_append (as:=stem) (bs:=tapeS _),← place_class l,place_len l]
    simp only [List.length_append,List.length_map,List.length_singleton] at len ⊢
    rw [cl,wl,Nat.mul_comm] at len ⊢
    omega
  have two : 2 ≤ m*(2+X.length) := by nlinarith
  refine ⟨_,.back o x (again_unary vP sP hH hB),y,z,⟨_,by simp only [List.append_assoc]; rfl⟩,short_not_class l z (by omega),c,?_⟩
  intro Q hQ rQ
  have := not_lt.mp fun k => short_not_class l rQ k hQ
  omega

/-- **Rank `ε_(2m)`**: a tape of the joint class with `2m+7` rows; the tapes of the recursive class of this rank have at least `4m+6`. -/
theorem half_nat_joint {m : ℕ} (hm : 0 < m) :
    (∃ P : Pat, OrdZ P ∧ Stable P ∧ HasRankRaw P (ε_ ((2*m : ℕ):O)) ∧ P.length = 2*m+7 ∧ ¬ TreeIn P) ∧
    ∀ Q, TreeIn Q → HasRankRaw Q (ε_ ((2*m : ℕ):O)) → 4*m+6 ≤ Q.length := by
  obtain ⟨k,hk⟩ : ∃ k, 2*m = k+1 := ⟨2*m-1,by omega⟩
  have rp : (NONote.ofNat (2*m)).repr = ((2*m : ℕ):O) := nat_repr _
  have l : (NONote.ofNat (2*m)).repr < (ω:O)^(ω:O) := by
    rw [rp]
    exact nat_low _
  have dg : Compose.Tm.epsDig (NONote.ofNat (2*m)).1 = []++[(([]:Pat),2*m)] := by
    rw [hk]; rfl
  obtain ⟨P,o,s,r,_,n,c,_⟩ := half_joint l hm dg
  have q := (half_nat hm).2
  rw [rp] at r
  rw [q] at c
  refine ⟨⟨P,o,s,r,by simp at c; omega,n⟩,fun Q hQ rQ => ?_⟩
  rw [← q]
  exact not_lt.mp fun k => short_not_class l (by rwa [rp]) k hQ

/-- The difference between the two classes has no bound. -/
theorem joint_gap (n : ℕ) : ∃ (P : Pat) (x : O), OrdZ P ∧ Stable P ∧ HasRankRaw P x ∧
    ∀ Q, TreeIn Q → HasRankRaw Q x → P.length+n ≤ Q.length := by
  obtain ⟨⟨P,o,s,r,e,_⟩,b⟩ := half_nat_joint (Nat.succ_pos n)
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
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.half_joint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.half_nat_joint
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.joint_gap
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.seed_joint
