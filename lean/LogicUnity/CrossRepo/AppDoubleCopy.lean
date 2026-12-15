import LogicUnity.CrossRepo.AppTopChart

/-! The next copy gate is not an isolated successor above one cut:
it copies whole two-row blocks, each containing its own limit gate. -/
namespace LogicUnity.CrossRepo.AppDoubleCopy

open Ordinal AppRank AppTopFinite
open LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder RawTransientClosure

def pairRows : Pat := [nodeRow 0 3, nodeRow 3 4]
def band (k : ℕ) : Pat := base ++ copies 3 pairRows k
def spill (k n : ℕ) : Pat :=
  band k ++ copies (3+2*k) [nodeRow 0 (3+2*k)] n

def doubleLimit : Pat := firstLimit ++ [nodeRow 3 5]

theorem band_succ (k : ℕ) :
    band (k+1) = band k ++ [nodeRow 0 (3+2*k), nodeRow (3+2*k) (4+2*k)] := by
  simp [band, copies, pairRows, nodeRow, mapRow, sh, List.append_assoc]; omega

theorem length_band (k : ℕ) : (band k).length = 2 + 2*k := by
  simp [band, copies_len, pairRows, base]; omega

theorem spill_succ (k n : ℕ) :
    spill k (n+1) = spill k n ++ [nodeRow 0 (3+2*k+n)] := by
  have h4 : ¬ 3+2*k+1 < 3+2*k := by omega
  have hh : 3+2*k+1+n = 3+2*k+n+1 := by omega
  simp [spill, copies, nodeRow, mapRow, sh, h4, hh, List.append_assoc]; omega

theorem length_spill (k n : ℕ) : (spill k n).length = 2+2*k+n := by
  simp [spill, copies_len, length_band]

theorem band_first : band 1 = firstLimit := by decide

theorem band_valid : ∀ k, Valid (band k)
  | 0 => valid_iff_syntax.mpr (by decide)
  | k+1 => by
    have v : Valid (base ++ pairRows) := valid_iff_syntax.mpr (by decide)
    have e := valid_concat (band_valid k) v
    simpa [band, copies, copies_len, pairRows, base, List.append_assoc] using e

theorem spill_one (k : ℕ) : spill k 1 = band k ++ [nodeRow 0 (3+2*k)] := by
  rw [spill_succ]; simp [spill, copies]

theorem band_split (k : ℕ) :
    band (k+1) = spill k 1 ++ [nodeRow (3+2*k) (4+2*k)] := by
  rw [spill_one, band_succ]; simp [List.append_assoc]

theorem band_kind (k : ℕ) : LogicUnity.TrackA.Raw.case (band (k+1)) = .limit := by
  have e := (band_valid k).starts
  obtain ⟨T, e⟩ := e
  rw [band_split, spill_one, ← e]
  rw [List.append_assoc base T _, case_node]
  simp

theorem spill_call (k n : ℕ) : rawStep (spill k (n+1)) 0 = some (spill k n) := by
  have pref : base <+: spill k n := (band_valid k).starts.trans (List.prefix_append ..)
  obtain ⟨T,e⟩ := pref
  rw [spill_succ]
  have hc : LogicUnity.TrackA.Raw.case ((spill k n) ++ [nodeRow 0 (3+2*k+n)]) = .successor := by
    rw [← e, case_node, if_pos rfl]
  rw [rawStep, hc, if_pos rfl, List.dropLast_concat]

theorem band_call (k m : ℕ) :
    rawStep (band (k+1)) m = some (spill k (2^(m+1))) := by
  have hv := band_valid (k+1)
  rw [band_split] at hv ⊢
  have hlen : (spill k 1).length+1 = 4+2*k := by rw [length_spill]; omega
  have he := node_step (Y := spill k 1) (a := 3+2*k)
    (by rwa [hlen]) (by omega) (by rw [length_spill]; omega) m
  rw [hlen, spill_one] at he
  have htake : ((band k) ++ [nodeRow 0 (3+2*k)]).take (3+2*k-1) = band k := by
    rw [show 3+2*k-1=(band k).length by rw [length_band]; omega]
    simp
  have hdrop : ((band k) ++ [nodeRow 0 (3+2*k)]).drop (3+2*k-1) =
      [nodeRow 0 (3+2*k)] := by
    rw [show 3+2*k-1=(band k).length by rw [length_band]; omega]
    simp
  rw [htake,hdrop] at he
  rw [spill_one]
  exact he

theorem double_literal :
    doubleLimit = firstLimit ++ [([0,1,2,3,5,6],3)] := by decide

theorem double_kind : LogicUnity.TrackA.Raw.case doubleLimit = .limit := by decide

theorem double_call (m : ℕ) : rawStep doubleLimit m = some (band (2^(m+1))) := by
  have v : Valid doubleLimit := valid_iff_syntax.mpr (by decide)
  have e := node_step (Y := firstLimit) (a := 3) v (by decide) (by decide) m
  exact e

theorem spill_kind (k n : ℕ) :
    LogicUnity.TrackA.Raw.case (spill k (n+1)) = .successor := by
  obtain ⟨T,e⟩ := (band_valid k).starts.trans
    (List.prefix_append (band k) (copies (3+2*k) [nodeRow 0 (3+2*k)] n))
  change base ++ T = spill k n at e
  rw [spill_succ, ← e, case_node, if_pos rfl]

theorem spill_rank_of (k : ℕ) {o : Ordinal.{0}} (r : HasRankRaw (band k) o) :
    ∀ n, HasRankRaw (spill k n) (o + (n : Ordinal.{0}))
  | 0 => by simpa [spill,copies] using r
  | n+1 => by
    have d : (spill k (n+1)).dropLast = spill k n := by rw [spill_succ, List.dropLast_concat]
    have h := HasRankRaw.succ (spill_kind k n) (d.symm ▸ spill_rank_of k r n)
    simpa [Nat.cast_succ, add_assoc] using h

theorem supremum_dyadic : (⨆ m : ℕ, ((2^(m+1) : ℕ) : Ordinal.{0})) = Ordinal.omega0 := by
  apply le_antisymm (Ordinal.iSup_le (fun _ => (Ordinal.natCast_lt_omega0 _).le))
  apply le_of_forall_lt
  intro o ho
  obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp ho
  have h : n < 2^(n+1) := by have := Nat.lt_two_pow_self (n := n+1); omega
  exact (show (n : Ordinal.{0}) < ((2^(n+1) : ℕ) : Ordinal.{0}) by exact_mod_cast h).trans_le
    (Ordinal.le_iSup (fun m : ℕ => ((2^(m+1) : ℕ) : Ordinal.{0})) n)

theorem band_rank : ∀ k, HasRankRaw (band k) (Ordinal.omega0 * (k : Ordinal.{0}))
  | 0 => by simpa using HasRankRaw.zero (p := band 0) (by decide)
  | k+1 => by
    have r := HasRankRaw.lim
      (fun m : ℕ => Ordinal.omega0 * (k : Ordinal.{0}) + ((2^(m+1) : ℕ) : Ordinal.{0}))
      (fun m => spill k (2^(m+1))) (band_kind k) (fun m => by simpa [rawStep, band_kind] using band_call k m)
      (fun m => spill_rank_of k (band_rank k) _)
    rw [← (Ordinal.isNormal_add_right _).map_iSup Ordinal.bddAbove_of_small,
      supremum_dyadic] at r
    simpa [Nat.cast_succ, mul_add] using r

theorem double_rank : HasRankRaw doubleLimit (Ordinal.omega0 * Ordinal.omega0) := by
  have r := HasRankRaw.lim
    (fun m : ℕ => Ordinal.omega0 * ((2^(m+1) : ℕ) : Ordinal.{0}))
    (fun m => band (2^(m+1))) double_kind (fun m => by simpa [rawStep, double_kind] using double_call m) (fun m => band_rank _)
  rwa [← (Ordinal.isNormal_mul_right (a := Ordinal.omega0) Ordinal.omega0_pos).map_iSup
    Ordinal.bddAbove_of_small, supremum_dyadic] at r

/-- Chart conjugate to the actual two-row copies. Each pair uses a copy
of a finite head and then crosses to the next ω-block. -/
noncomputable def bandChart (j : ℕ) : Ordinal.{0} :=
  if j < 3 then j else Ordinal.omega0 * (((j-3)/2 : ℕ) : Ordinal.{0}) +
    (((j-3)%2+3 : ℕ) : Ordinal.{0})

noncomputable def spillChart (k j : ℕ) : Ordinal.{0} :=
  if j ≤ 3+2*k then bandChart j else
    Ordinal.omega0 * (k : Ordinal.{0}) + ((j-2*k : ℕ) : Ordinal.{0})

noncomputable def doubleChart (j : ℕ) : Ordinal.{0} :=
  if j ≤ 5 then bandChart j else
    Ordinal.omega0 * Ordinal.omega0 + ((j-6 : ℕ) : Ordinal.{0})

theorem band_at_even (k : ℕ) :
    bandChart (3+2*k) = Ordinal.omega0 * (k : Ordinal.{0}) + 3 := by
  simp [bandChart]

theorem band_at_odd (k : ℕ) :
    bandChart (4+2*k) = Ordinal.omega0 * (k : Ordinal.{0}) + 4 := by
  have hd : (4+2*k-3)/2=k := by omega
  have hm : (4+2*k-3)%2+3=4 := by omega
  simp [bandChart, if_neg (show ¬ 4+2*k<3 by omega),hd,hm]

theorem finite_before_next (k n : ℕ) :
    Ordinal.omega0 * (k : Ordinal.{0}) + (n : Ordinal.{0}) <
      Ordinal.omega0 * ((k+1 : ℕ) : Ordinal.{0}) := by
  rw [Nat.cast_succ, mul_add, mul_one, add_lt_add_iff_left]
  exact Ordinal.natCast_lt_omega0 n

theorem bandChart_mono : StrictMono bandChart := by
  apply strictMono_nat_of_lt_succ
  intro j
  by_cases hj : j < 3
  · interval_cases j <;> norm_num [bandChart]
  · let k := (j-3)/2
    by_cases h : (j-3)%2=0
    · have h0 : j=3+2*k := by dsimp [k]; omega
      have h1 : j+1=4+2*k := by omega
      rw [h0, show 3+2*k+1=4+2*k by omega,band_at_even,band_at_odd,add_lt_add_iff_left]
      norm_num
    · have h0 : j=4+2*k := by dsimp [k]; omega
      rw [h0, show 4+2*k+1=3+2*(k+1) by omega,band_at_even,band_at_odd]
      exact (finite_before_next k 4).trans_le le_self_add

theorem spill_from_pin (k j : ℕ) (h : 3+2*k ≤ j) :
    spillChart k j = Ordinal.omega0 * (k : Ordinal.{0}) + ((j-2*k : ℕ) : Ordinal.{0}) := by
  by_cases he : j=3+2*k
  · subst j
    simp [spillChart, band_at_even, show 3+2*k-2*k=3 by omega]
  · exact if_neg (by omega)

theorem spillChart_mono (k : ℕ) : StrictMono (spillChart k) := by
  apply strictMono_nat_of_lt_succ
  intro j
  by_cases h : j < 3+2*k
  · rw [spillChart, if_pos (by omega), spillChart, if_pos (by omega)]
    exact bandChart_mono (Nat.lt_succ_self j)
  · rw [spill_from_pin _ _ (by omega), spill_from_pin _ _ (by omega), add_lt_add_iff_left]
    exact_mod_cast (show j-2*k < (j+1)-2*k by omega)

theorem bandChart_lt_omega_sq (j : ℕ) :
    bandChart j < Ordinal.omega0 * Ordinal.omega0 := by
  by_cases h : j<3
  · rw [bandChart,if_pos h]
    exact (Ordinal.natCast_lt_omega0 j).trans_le (by
      simpa using (Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono.monotone
        (one_lt_omega0.le))
  · rw [bandChart,if_neg h]
    exact (finite_before_next _ _).trans
      ((Ordinal.isNormal_mul_right Ordinal.omega0_pos).strictMono (Ordinal.natCast_lt_omega0 _))

theorem doubleChart_mono : StrictMono doubleChart := by
  apply strictMono_nat_of_lt_succ
  intro n
  by_cases h : n<5
  · rw [doubleChart, if_pos (by omega), doubleChart, if_pos (by omega)]
    exact bandChart_mono (Nat.lt_succ_self n)
  · rcases eq_or_lt_of_le (show 5 ≤ n by omega) with rfl | h'
    · simpa [doubleChart] using bandChart_lt_omega_sq 5
    · rw [doubleChart, if_neg (by omega),doubleChart,if_neg (by omega),add_lt_add_iff_left]
      exact_mod_cast (show n-6 < n+1-6 by omega)

/-- The actual raw shift on a copied occurrence is represented by ordinal
translation on the moved names; lower old pins are fixed by the raw shift. -/
theorem chart_shift_moved (k j : ℕ) (h : 3 ≤ j) :
    bandChart (sh 3 (2*k) j) = Ordinal.omega0 * (k : Ordinal.{0}) + bandChart j := by
  rw [sh, if_neg (by omega),bandChart,if_neg (by omega),bandChart,if_neg (by omega)]
  have hd : (j+2*k-3)/2=k+(j-3)/2 := by omega
  have hm : (j+2*k-3)%2=(j-3)%2 := by omega
  rw [hd,hm,Nat.cast_add,mul_add,add_assoc]

theorem chart_shift_fixed (k j : ℕ) (h : j < 3) :
    bandChart (sh 3 (2*k) j) = bandChart j := by rw [sh, if_pos h]

theorem local_chart_pins (k j : ℕ) (h : j ≤ 4+2*k) :
    spillChart k j = bandChart j := by
  by_cases h' : j≤3+2*k
  · exact if_pos h'
  · have e : j=4+2*k := by omega
    rw [e,spill_from_pin _ _ (by omega),band_at_odd,show 4+2*k-2*k=4 by omega]
    rfl

theorem outer_chart_pins (j : ℕ) (h : j ≤ 5) : doubleChart j = bandChart j :=
  if_pos h

theorem band_top (k : ℕ) : topName (band k) = 3+2*k := by
  cases k with
  | zero => decide
  | succ k =>
    rw [band_split, topName, lastRow_concat]
    simp [nodeRow]
    omega

theorem spill_top (k n : ℕ) : topName (spill k n) = 3+2*k+n := by
  cases n with
  | zero => simpa [spill,copies] using band_top k
  | succ n =>
    rw [spill_succ, topName, lastRow_concat]
    simp [nodeRow]
    omega

theorem double_top : topName doubleLimit = 6 := by decide

/-- Order-only last-cardinal comparison mirrors all three kinds of actual
calls in the double nesting, with coherent shared pins at both copy gates. -/
theorem copied_caps :
    (∀ k n, spillChart k (topName (spill k n)) < spillChart k (topName (spill k (n+1)))) ∧
    (∀ k m, spillChart k (topName (spill k (2^(m+1)))) <
      bandChart (topName (band (k+1)))) ∧
    (∀ m, bandChart (topName (band (2^(m+1)))) < doubleChart (topName doubleLimit)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k n
    apply spillChart_mono
    rw [spill_top,spill_top]; omega
  · intro k m
    have hle : 3+2*k ≤ 3+2*k+2^(m+1) := Nat.le_add_right _ _
    rw [spill_top, band_top, spill_from_pin _ _ hle,band_at_even]
    exact (finite_before_next _ _).trans_le le_self_add
  · intro m
    rw [double_top]
    simpa [doubleChart] using bandChart_lt_omega_sq (topName (band (2^(m+1))))

end LogicUnity.CrossRepo.AppDoubleCopy

#print axioms LogicUnity.CrossRepo.AppDoubleCopy.double_call
#print axioms LogicUnity.CrossRepo.AppDoubleCopy.band_call
#print axioms LogicUnity.CrossRepo.AppDoubleCopy.spill_call
#print axioms LogicUnity.CrossRepo.AppDoubleCopy.double_rank
#print axioms LogicUnity.CrossRepo.AppDoubleCopy.bandChart_mono
#print axioms LogicUnity.CrossRepo.AppDoubleCopy.spillChart_mono
#print axioms LogicUnity.CrossRepo.AppDoubleCopy.doubleChart_mono
#print axioms LogicUnity.CrossRepo.AppDoubleCopy.local_chart_pins
#print axioms LogicUnity.CrossRepo.AppDoubleCopy.copied_caps

#print axioms LogicUnity.CrossRepo.AppDoubleCopy.chart_shift_moved

#print axioms LogicUnity.CrossRepo.AppDoubleCopy.double_literal
