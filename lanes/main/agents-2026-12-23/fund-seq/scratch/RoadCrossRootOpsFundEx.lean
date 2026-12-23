import LogicUnity.CrossRepo.RoadCrossRootOpsHardy

/-!
# CROSS-ROOT: the sequence at ω^ω, and outside the chain cones

* `towT`: the limit tape of rank ω^ω in the chain cones (`towT_reach`, `towT_rank`). **`fs_omW`**: `(ω^ω)[n] = ω^(2^(n+1))`. `hardy_omW`: `H_(ω^ω) n = H_(ω^(2^(n+1))) n`.
* **`two_seqs`**: two limit tapes of `OrdK`, both of rank ω, with different sequences `2^(n+1)` and `1+2^(n+1)`. The second is in no chain cone. So `fs_any` needs its cone hypothesis.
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
open RawFrozenSuffixCopy RawIsolatedProduct LogicUnity.Lanes.AstraA6.BlockAmplification RawTransientClosure
variable {i j k m n : ℕ}

/-- The rows of ω^k over `stem`. -/
def chainN (k : ℕ) : Pat := RawTransientClosure.copies 4 [nodeRow 3 4] k
/-- The limit tape of rank ω^ω in the chain cones. -/
def towT : Pat := stem ++ [nodeRow 3 4,nodeRow 4 5]

theorem chainN_succ (k : ℕ) : chainN (k+1) = chainN k ++ [nodeRow 3 (4+k)] := by
  have : mapRow (sh 4 (1*k)) (nodeRow 3 4) = nodeRow 3 (4+k) := by simp [mapRow,nodeRow,sh]; omega
  rw [chainN,RawTransientClosure.copies]; rw [List.length_singleton,List.map_singleton,this]; rfl
theorem chainN_len (k : ℕ) : (chainN k).length = k := by rw [chainN,copies_len]; simp

theorem towT_reach (n : ℕ) : Reaches (family epsStep n) towT := by
  have a : Reaches (family epsStep n) (stem++factorRows.take 2) := by
    refine reach_pre (rootAt epsilon_jump n).1 ?_ (by decide)
    refine List.IsPrefix.trans (l₂:=stem++factorRows) (by decide) ?_
    exact ⟨largeRows (lifted epsStep n) (slot factorRows),by rw [List.append_assoc]; rfl⟩
  exact a.trans (.call ⟨0,by decide⟩)

theorem towT_call (n : ℕ) : rawStep towT n = some (stem ++ chainN (2^(n+1))) := by
  have bd : ∀ r ∈ [nodeRow 3 4], ∀ x ∈ r.1, x ≤ 4+[nodeRow 3 4].length := by decide
  have e := E_suffix (h:=4) (U:=stem) (B:=[nodeRow 3 4]) rfl (by decide) (by decide) bd 5 (n+1)
  rw [layout_copies] at e
  have c : Raw.case towT = .limit := by decide
  simp only [rawStep,c]; exact e

theorem chain_root (k : ℕ) : Root (stem ++ chainN k) := by
  have h := ((rootAt epsilon_jump 0).1.reached (towT_reach 0)).child (towT_call k)
  have pre : ∀ d, chainN k <+: chainN (k+d) := fun d => by
    induction d with
    | zero => exact List.prefix_rfl
    | succ d ih => rw [← Nat.add_assoc,chainN_succ]; exact ih.trans (List.prefix_append _ _)
  obtain ⟨d,e⟩ := Nat.exists_eq_add_of_le ((Nat.lt_succ_self k).trans (Nat.lt_two_pow_self (n:=k+1))).le
  rw [e] at h
  exact h.reached (reach_pre h ((List.prefix_append_right_inj _).mpr (pre d)) (by rw [List.length_append]; exact le_add_right (by decide)))

theorem chain_iso (k : ℕ) : Isolated (Above.leaf++chainN k) := by
  induction k with
  | zero => exact BOPath.Above.leaf_solid.iso
  | succ k ih =>
    rw [chainN_succ,← List.append_assoc]
    refine isolated_append ih fun r m => ?_
    rw [List.mem_singleton] at m; subst m; exact BOPath.Above.Marker.node le_rfl (by omega)

theorem chain_rank (k : ℕ) : HasRankRaw (stem ++ chainN k) ((ω:O)^(k:O)) := by
  induction k with
  | zero => rw [Nat.cast_zero,opow_zero]; exact stem_rank
  | succ k ih =>
    have e : stem ++ chainN (k+1) = omegaPointer (Above.leaf++chainN k) := by
      have l : slot (chainN k) = 4+k := by rw [slot,List.length_append,chainN_len,show stem.length = 3 from rfl]; omega
      rw [← CNam.initial_omega,chainN_succ,initial,l]
    rw [e,Nat.cast_succ,opow_add_one]
    have h := chain_root k
    exact omega_pointer_rank (by simp [Above.leaf]) h.valid h.stable (chain_iso k) ih

theorem towT_rank : HasRankRaw towT ((ω:O)^(ω:O)) := by
  have c : Raw.case towT = .limit := by decide
  have e : (⨆ m : ℕ, (ω:O)^((2^(m+1):ℕ):O)) = (ω:O)^(ω:O) := by
    refine le_antisymm (Ordinal.iSup_le fun m => opow_le_opow_right omega0_pos (natCast_lt_omega0 _).le) (le_of_not_gt fun l => ?_)
    obtain ⟨z,lz,h⟩ := (lt_opow_of_isSuccLimit omega0_ne_zero isSuccLimit_omega0).mp l
    obtain ⟨k,rfl⟩ := lt_omega0.mp lz
    have a : (ω:O)^(k:O) ≤ (ω:O)^((2^(k+1):ℕ):O) :=
      opow_le_opow_right omega0_pos (by exact_mod_cast ((Nat.lt_succ_self k).trans (Nat.lt_two_pow_self (n:=k+1))).le)
    exact absurd (h.trans_le a) (not_lt.mpr (Ordinal.le_iSup (fun m : ℕ => (ω:O)^((2^(m+1):ℕ):O)) k))
  rw [← e]
  exact .lim _ _ c (fun m => by have := towT_call m; simp only [rawStep,c] at this; exact this) fun m => chain_rank _

namespace CNam
/-- **`(ω^ω)[n] = ω^(2^(n+1))`.** -/
theorem fs_omW (n : ℕ) : fs omW n = powW (2^(n+1)) := by
  have h := fs_any (u:=omW) ⟨0,towT_reach 0⟩ (by decide) (by rw [ord_omW]; exact towT_rank) (towT_call n)
  exact ord_inj ((hasRankRaw_unique h (chain_rank _)).trans (ord_powW _).symm)

/-- `H_(ω^ω) n = H_(ω^(2^(n+1))) n`, by the recursion on numbers. -/
theorem hardy_omW (n : ℕ) : hardy omW n = hPow (2^(n+1)) n := by
  have k : omW.kindC = .limit := by
    rw [kindC_spec,ord_omW]; exact isSuccLimit_opow_left isSuccLimit_omega0 omega0_pos.ne'
  rw [hardy_limit k,fs_omW,hardy_powW]
end CNam

/-! ## Outside the chain cones -/

/-- The tape of `1+ω`: `stem` and the ω-pointer, as an isolated sum. -/
def shiftT : Pat := inflate stem (Above.leaf++[nodeRow 3 4])

/-- **The sequence is not a function of the rank on all tapes of `OrdK`.** Two limit tapes of rank ω: call `n` of the first has rank `2^(n+1)`, of the second `1+2^(n+1)`.
The second lies in no chain cone. -/
theorem two_seqs : (OrdK (omegaPointer Above.leaf) ∧ Raw.case (omegaPointer Above.leaf) = .limit ∧ HasRankRaw (omegaPointer Above.leaf) ω ∧
      ∀ n, ∃ A, rawStep (omegaPointer Above.leaf) n = some A ∧ HasRankRaw A ((2^(n+1):ℕ):O)) ∧
    (OrdK shiftT ∧ Raw.case shiftT = .limit ∧ HasRankRaw shiftT ω ∧
      ∀ n, ∃ A, rawStep shiftT n = some A ∧ HasRankRaw A ((1+2^(n+1):ℕ):O)) ∧
    ¬ ∃ m, Reaches (family epsStep m) shiftT := by
  have b := Body.ofBlock BOPath.Above.Product.unit
  rw [List.append_nil] at b
  have eD : base++(Above.leaf++[nodeRow 3 4]) = omegaPointer Above.leaf := by decide
  have eC : stem ++ chainN 1 = omegaPointer Above.leaf := by decide
  have h := chain_root 1
  rw [eC] at h
  have r : HasRankRaw (omegaPointer Above.leaf) ω := by simpa using omega_pointer_rank (by decide) b.valid b.stable b.isolated b.rank
  have c : Raw.case (omegaPointer Above.leaf) = .limit := by decide
  have rc : ∃ m, Reaches (family epsStep m) (omegaPointer Above.leaf) :=
    ⟨0,reach_pre (rootAt epsilon_jump 0).1 (List.IsPrefix.trans (l₂:=stem++factorRows) (by decide)
      ⟨largeRows (lifted epsStep 0) (slot factorRows),by rw [List.append_assoc]; rfl⟩) (by decide)⟩
  have calls (n : ℕ) : ∃ A, rawStep (omegaPointer Above.leaf) n = some A ∧ HasRankRaw A ((2^(n+1):ℕ):O) := by
    refine ⟨_,?_,by simpa using (repeated_isolated b.valid b.stable b.isolated b.rank (2^(n+1))).2.2⟩
    simp only [rawStep,c]; exact omega_children (by decide) b.valid n
  have iD : Isolated (Above.leaf++[nodeRow 3 4]) := chain_iso 1
  have vD : Valid (base++(Above.leaf++[nodeRow 3 4])) := eD ▸ h.valid
  have rs : HasRankRaw shiftT ω := by
    have := add_isolated b.valid b.stable vD iD b.rank (eD ▸ r)
    rwa [one_add_omega0] at this
  have cs : Raw.case shiftT = .limit := by decide
  have calls2 (n : ℕ) : ∃ A, rawStep shiftT n = some A ∧ HasRankRaw A ((1+2^(n+1):ℕ):O) := by
    obtain ⟨A,e,ra⟩ := calls n
    rw [← eD] at e
    obtain ⟨Z,rfl,ez,iz⟩ := lift_call b.valid b.stable vD iD e
    refine ⟨_,ez,?_⟩
    rw [Nat.cast_add,Nat.cast_one]
    exact add_isolated b.valid b.stable (raw_call_valid vD e) iz b.rank ra
  refine ⟨⟨.path rc.choose_spec,c,r,calls⟩,⟨?_,cs,rs,calls2⟩,fun p => ?_⟩
  · exact .add CNam.stemK_in (eD ▸ .path rc.choose_spec) b.stable iD
  · obtain ⟨m,w,z⟩ := CNam.cone_two p rc
    have := limit_unique (rootAt epsilon_jump m).1 w z cs c rs r
    exact absurd this (by decide)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.CNam.fs_omW
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.two_seqs
