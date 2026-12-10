import LogicUnity.Lanes.AstraA2.Blocks
import LogicUnity.Lanes.AstraA2.Descent

namespace LogicUnity.Lanes.AstraA2
open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA

/-- The six rows of the double-copy block in expanded form. -/
private theorem block_rows {a : ℕ} (h : 3 ≤ a) : doubleBlock a =
  [([0,1,2,a,a+1],2),([0,1,2,a,a+1,a+2],3),([a,a+1,a+2,a+3],1),
   ([a,a+1,a+2,a+3,a+4],2),([a,a+1,a+2,a+3,a+4,a+5],3),
   ([a,a+1,a+2,a+3,a+5,a+6],3)] := by
  simp [doubleBlock,headBlock,startBlock,enc5,AstraA.markers,size5,nodeRow,Outer.request,
    show a ≠ 0 by omega]

def copies (a : ℕ) : ℕ → Pat
  | 0 => []
  | n+1 => copies a n ++ doubleBlock (a+6*n)

theorem length_copies {a : ℕ} (ha : 3 ≤ a) : ∀ n, (copies a n).length = 6*n
  | 0 => rfl
  | n+1 => by simp [copies,length_copies ha n,block_rows (show 3 ≤ a+6*n by omega)]; omega

private theorem copies_add (a i : ℕ) : ∀ j, copies a i ++ copies (a+6*i) j = copies a (i+j)
  | 0 => by simp [copies]
  | j+1 => by
    change copies a i ++ (copies (a+6*i) j ++ doubleBlock _) = copies a (i+j) ++ doubleBlock _
    rw [← List.append_assoc,copies_add a i j]
    rw [show a+6*i+6*j = a+6*(i+j) by omega]
    rfl

private theorem bound_copies {a : ℕ} (ha : 3 ≤ a) {n : ℕ} :
    ∀ r ∈ copies a n, ∀ v ∈ r.1, v ≤ a+6*n := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    intro r hr v hv
    rcases List.mem_append.1 hr with hm | hm
    · have := ih r hm v hv; omega
    · rw [block_rows (by omega)] at hm
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
      rcases hm with rfl|rfl|rfl|rfl|rfl|rfl <;> simp at hv <;> omega

private theorem shift_copies {j a : ℕ} (ha : 3 ≤ a) (hj : a ≤ j) (d n : ℕ) :
    (copies j n).map (mapRow (sh a d)) = copies (j+d) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [copies,copies,List.map_append,ih,block_rows (by omega),block_rows (by omega)]
    have shift (k : ℕ) : sh a d (j+6*n+k) = j+d+6*n+k := by
      rw [sh,if_neg (by omega)]; omega
    have first : sh a d (j+6*n) = j+d+6*n := shift 0
    have s0 : sh a d 0 = 0 := if_pos (by omega)
    have s1 : sh a d 1 = 1 := if_pos (by omega)
    have s2 : sh a d 2 = 2 := if_pos (by omega)
    simp only [mapRow,List.map_cons,List.map_nil,first,s0,s1,s2,shift]

theorem iter_copies {P : Pat} {a : ℕ} (ha : P.length+1 = a) (h3 : 3 ≤ a) (m n : ℕ) :
    Eiter a m (P ++ copies a n) = some (P ++ copies a (n*2^m)) := by
  induction m generalizing n with
  | zero => simp [Eiter]
  | succ m ih =>
    have step : Estep a (P ++ copies a n) = some (P ++ copies a (n+n)) := by
      unfold Estep
      rw [← copies_add,← List.append_assoc]
      apply copied_snoc ha (by simp) (by simp [length_copies h3]; omega)
      rw [← shift_copies h3 le_rfl (6*n) n]
      apply optMap_eq_map
      intro r hr
      rw [show (P ++ copies a n).length+1 = a+6*n by simp [length_copies h3]; omega,
        show (P ++ copies a n).length+2 = a+6*n+1 by simp [length_copies h3]; omega,
        ap_shift (by omega) (bound_copies h3 r hr)]
      rfl
    rw [Eiter,step,Option.bind_some,ih]
    congr 3
    ring

theorem ranked_copies {R : Pat} {α : O} (hs : Stable (base ++ R)) (hr : HasRankRaw (base ++ R) α)
    {a : ℕ} (ha : (base ++ R).length+1 = a) (n : ℕ) :
    Stable ((base ++ R) ++ copies a n) ∧
      HasRankRaw ((base ++ R) ++ copies a n) (α+siblingOrdinal*n) := by
  have h3 : 3 ≤ a := by simp [base] at ha; omega
  induction n with
  | zero => simpa [copies] using And.intro hs hr
  | succ n ih =>
    rw [List.append_assoc base R] at ih
    have len : (base ++ (R ++ copies a n)).length+1 = a+6*n := by
      simp [length_copies h3] at *; omega
    rw [copies,← List.append_assoc,List.append_assoc base R,Nat.cast_succ,mul_add_one,← add_assoc]
    exact ⟨stable_double ih.1 len,rank_doubleBlock ih.1 ih.2 len⟩

/-- A leaf on the root after its complete double-copy subtree. -/
def crowned (a : ℕ) := doubleBlock a ++ [nodeRow a (a+6)]

theorem rank_crowned {R : Pat} {α : O} (hs : Stable (base ++ R)) (hr : HasRankRaw (base ++ R) α)
    {a : ℕ} (ha : (base ++ R).length+1 = a) :
    HasRankRaw ((base ++ R) ++ crowned a) (α+siblingOrdinal*ω) := by
  have h3 : 3 ≤ a := by simp [base] at ha; omega
  have E_c (m : ℕ) : E ((base ++ R) ++ crowned a) m =
      some ((base ++ R) ++ copies a (2^m)) := by
    rw [crowned,← List.append_assoc,E_concat,fromEnd_nodeRow (by omega)]
    have one : copies a 1 = doubleBlock a := by simp [copies]
    rw [← one,iter_copies ha h3,one_mul]
  let f := fun m : ℕ => α+siblingOrdinal*(2^(m+1) : ℕ)
  have eq : (⨆ m, f m) = α+siblingOrdinal*ω := by
    rw [← iSup_mul_natCast,Ordinal.add_iSup]
    apply le_antisymm
    · exact Ordinal.iSup_le fun m => Ordinal.le_iSup (fun n : ℕ => α+siblingOrdinal*n) _
    · apply Ordinal.iSup_le
      intro n
      apply le_trans _ (Ordinal.le_iSup f n)
      have hn : (n : O) ≤ ((2^(n+1) : ℕ) : O) := by
        exact_mod_cast Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_succ n))
      exact (add_le_add_iff_left α).2 (mul_le_mul_right hn siblingOrdinal)
  rw [← eq]
  apply HasRankRaw.lim f _ _ (fun m => E_c (m+1)) (fun m => (ranked_copies hs hr ha _).2)
  rw [crowned,← List.append_assoc,List.append_assoc base R,case_node,if_neg (by omega)]

end LogicUnity.Lanes.AstraA2

#print axioms LogicUnity.Lanes.AstraA2.iter_copies
#print axioms LogicUnity.Lanes.AstraA2.ranked_copies
#print axioms LogicUnity.Lanes.AstraA2.rank_crowned
