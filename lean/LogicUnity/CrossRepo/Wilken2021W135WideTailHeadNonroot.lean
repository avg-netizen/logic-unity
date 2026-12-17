import LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace

namespace LogicUnity.CrossRepo.Wilken2021W135WideTailHeadNonroot
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W121FreshVirtualFloor (max_root)
open LogicUnity.CrossRepo.Wilken2021W122NoNamedDestination
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
noncomputable section

theorem segment_indices_mono {a b : Segment} (L : b.1=0 ∨ IsSuccLimit b.1)
    (H : segLE a b) : a.1+(a.2:O) ≤ b.1+(b.2:O) := by
  rcases Prod.Lex.toLex_le_toLex.1 H with e | ⟨e,n⟩
  · have lim := L.resolve_left (fun z => (not_lt_zero (z ▸ e)))
    have aux : ∀ n : ℕ, a.1+(n:O) < b.1 := by
      intro n
      induction n with
      | zero => simpa using e
      | succ n ih => rw [Nat.cast_succ,← add_assoc,← Order.succ_eq_add_one]; exact lim.succ_lt ih
    exact (aux _).le.trans le_self_add
  · change a.1=b.1 at e
    change a.2 ≤ b.2 at n
    rw [e]
    exact add_le_add_right (Nat.cast_le.2 n) _

theorem root_index (i : O) : (upsilonSeg (upsilon i)).1+((upsilonSeg (upsilon i)).2:O)=i := by
  obtain ⟨_,lo,hi⟩ := upsilonSeg_spec (upsilon i)
  exact le_antisymm (upsilon_strictMono.le_iff_le.1 lo) (Order.lt_add_one_iff.1
    (upsilon_strictMono.lt_iff_lt.1 hi))

theorem root_le_of_segment {i x : O} (H : segLE (upsilonSeg (upsilon i)) (upsilonSeg x)) :
    upsilon i ≤ upsilon ((upsilonSeg x).1+((upsilonSeg x).2:O)) :=
  upsilon_strictMono.monotone ((root_index i).symm.trans_le (segment_indices_mono (upsilonSeg_spec x).1 H))

private theorem head_map_end (row : List O) (ne : row ≠ []) :
    headVal (row.map tEnd)=tEnd (headVal row) := by
  cases row with
  | nil => exact (ne rfl).elim
  | cons => rfl

private theorem assoc_tail_pos (c : IndexChain) {i : ℕ} (P : 2 ≤ i) (I : i ≤ c.rows.length) :
    (headSegments (assoc c.rows).tail)[i-2]?=some (upsilonSeg (endpoint c.rows i 1)) := by
  have R := row_lookup (by omega : 1 ≤ i) I
  have e : i-1=(i-2)+1 := by omega
  have H : (headSegments (assoc c.rows).tail)[i-2]? =
      (c.rows[(i-2)+1]?).map (fun r => upsilonSeg (headVal (r.map tEnd))) := by
    cases c.rows with
    | nil => simp [assoc,headSegments]
    | cons a b => simp [assoc,headSegments,List.map_map,Function.comp_def]
  rw [H,← e,R,Option.map_some,head_map_end _ (c.nonemptyRow _ (List.mem_of_getElem? R)),endpoint,nth_head]

theorem tail_head_segment_mono {c : IndexChain} (K : KappaNuUpsilon c)
    {k i : ℕ} (P : 2 ≤ k) (L : k ≤ i) (I : i ≤ c.rows.length) :
    segLE (upsilonSeg (endpoint c.rows i 1)) (upsilonSeg (endpoint c.rows k 1)) := by
  rcases L.eq_or_lt with z | lt
  · subst i; exact le_rfl
  · have W := (List.pairwise_cons.1 K.2.1.2.2.2.2.2).2
    obtain ⟨a,E⟩ := List.getElem?_eq_some_iff.1 (assoc_tail_pos c P (L.trans I))
    obtain ⟨b,F⟩ := List.getElem?_eq_some_iff.1 (assoc_tail_pos c (by omega : 2 ≤ i) I)
    have H := List.pairwise_iff_getElem.1 W (k-2) (i-2) a b (by omega)
    rwa [E,F] at H

theorem nonfinal_mono {c : IndexChain} (K : KappaNuUpsilon c) {i j t : ℕ}
    (P : 1 ≤ i) (I : i ≤ c.rows.length) (J : 1 ≤ j) (L : j ≤ t)
    (T : t < (rowAt c.rows i).length) : endpoint c.rows i j≤endpoint c.rows i t := by
  rcases L.eq_or_lt with rfl | lt
  · exact le_rfl
  · have R := row_lookup P I
    have H := (K.1 _ (List.mem_of_getElem? R)).1
    have J' : j-1 < (rowAt c.rows i).dropLast.length := by rw [List.length_dropLast]; omega
    have T' : t-1 < (rowAt c.rows i).dropLast.length := by rw [List.length_dropLast]; omega
    have E := List.pairwise_iff_getElem.1 H (j-1) (t-1) J' T' (by omega)
    rw [List.getElem_dropLast,List.getElem_dropLast] at E
    rw [endpoint,endpoint,nth_current P I J (by omega),nth_current P I (by omega) T.le]
    exact E.le

private theorem unit_first_nonhigh {c : IndexChain} {i : O}
    (A : upsilon (initialSegment c.rows).1 < upsilon i) (E : endpoint c.rows 1 1=upsilon i) :
    (unit c.rows 1).value < upsilon i := by
  have ne : ¬(candidates c.rows 1).Nonempty := by
    rintro ⟨a,h⟩
    obtain ⟨_,_,h,_,_⟩ := candidate_exact.1 h
    omega
  rw [unit_virtual ne]
  obtain ⟨r,t,R⟩ := List.exists_cons_of_ne_nil c.nonempty
  have rn := c.nonemptyRow r (by simp [R])
  have F : fallback c.rows 1=fallback [r] 1 := by rw [R]; exact fallback_append (g := [r]) (by simp) t (by simp)
  have l : (initialSegment [r]).1=(initialSegment c.rows).1 := by rw [R]; rfl
  have a : headVal (r.map tEnd)=upsilon i := by
    rw [head_map_end r rn,← E,endpoint,nth_head,R]
    rfl
  have sig : signature [r]=[] := by
    unfold signature
    change scan (initialSegment [r]).1 1 none [headVal (r.map tEnd)]=[]
    rw [a,l,scan,if_neg A.not_gt]
    rfl
  rw [F,fallback,sig]
  change 1+upsilon (initialSegment [r]).1 < upsilon i
  rw [← max_root,l]
  exact max_lt A (one_lt_of_eps (upsilon_eps i (by intro z; simp [z,upsilon_zero] at A)))

theorem later_wide_head_nonroot (c : IndexChain) (K : KappaNuUpsilon c)
    (md : MuDefinedOnRows c.rows) (nz : c.rows ≠ [[0]]) {i : ℕ}
    (P : 1 < i) (I : i ≤ c.rows.length) (W : 1 < (rowAt c.rows i).length) :
    endpoint c.rows i 1 ∉ range upsilon := by
  let g := c.rows
  have Ig : i ≤ g.length := I
  rintro ⟨root,E⟩
  have strict := K.2.2.1 i (by omega) I W
  have h0 (k : ℕ) (kl : 2 ≤ k) (kp : k ≤ i) : upsilon root ≤ endpoint g k 1 := by
    have s := tail_head_segment_mono K kl kp I
    rw [← E] at s
    exact (root_le_of_segment s).trans (upsilonSeg_spec _).2.1
  have large {b : Pos} (B : Eligible g i b) (q : 0 < b.1) :
      upsilon root ≤ endpoint g (b.1+1) (b.2+1) := by
    obtain ⟨r,R,lt,col,_⟩ := B
    have rr : rowAt g (b.1+1)=r := by simp [rowAt,R]
    exact (h0 (b.1+1) (by omega) lt.le).trans
      (nonfinal_mono K (by omega) (lt.le.trans I) (by decide : 1 ≤ 1) (by omega) (rr.symm ▸ col))
  by_cases first : endpoint g 1 1 < upsilon root
  · have arr : upsilon root ≤ nth g i 1 := by
      have Q := good_regular c K nz
      have lt : 0 < (rowAt g i).length := (List.length_pos_iff.2
        (Q.rows _ (List.mem_of_getElem? (row_lookup (by omega) I))))
      have ne : nth g i 1 ≠ 0 := by
        rw [nth_current (by omega) I le_rfl (by omega)]
        exact Q.pos _ (List.mem_of_getElem? (row_lookup (by omega) I)) _ (List.getElem_mem _)
      exact E.trans_le (tEnd_le ne)
    obtain ⟨k,j,kl,ki,jl,jh,R⟩ := root_arrival_trace c K md nz P I root first arr
    let a : Pos := (k-1,j-1)
    have aK : a.1+1=k := Nat.sub_add_cancel kl
    have aJ : a.2+1=j := Nat.sub_add_cancel jl
    have A : Eligible g i a := by
      refine ⟨rowAt g k,row_lookup kl (ki.le.trans I),by rwa [aK],by rwa [aJ],?_⟩
      rw [aK,aJ,R,E]
    obtain ⟨b,B,max,_,V⟩ := unit_max ⟨toLex a,candidate_exact.2 A⟩
    have lower : upsilon root ≤ endpoint g (b.1+1) (b.2+1) := by
      by_cases zero : b.1=0
      · have z : a.1=0 ∧ a.2 ≤ b.2 := by
          rcases Prod.Lex.toLex_le_toLex.1 (max a A) with h | ⟨q,q'⟩
          · omega
          · exact ⟨q.trans zero,q'⟩
        obtain ⟨row,r,bi,bj,_⟩ := B
        have Q : rowAt g (b.1+1)=row := by simp [rowAt,r]
        have e : b.1+1=k := by omega
        rw [← R,← e,← aJ]
        exact nonfinal_mono K (by omega) (bi.le.trans I) (by omega) (by omega) (Q.symm ▸ bj)
      · exact large B (Nat.pos_of_ne_zero zero)
    rw [V,← E] at strict
    exact strict.not_ge lower
  · by_cases names : (candidates g i).Nonempty
    · obtain ⟨b,B,_,_,V⟩ := unit_max names
      have lo : upsilon root ≤ endpoint g (b.1+1) (b.2+1) := by
        by_cases z : b.1=0
        · obtain ⟨row,R,lt,cj,_⟩ := B
          have J : rowAt g (b.1+1)=row := by simp [rowAt,R]
          have h : upsilon root ≤ endpoint g (b.1+1) 1 := by simpa [z] using le_of_not_gt first
          exact h.trans (nonfinal_mono K (by omega) (lt.le.trans I) (by decide : 1 ≤ 1)
            (by omega) (J.symm ▸ cj))
        · exact large B (Nat.pos_of_ne_zero z)
      rw [V,← E] at strict
      exact strict.not_ge lo
    · rw [unit_virtual names,fallback] at strict
      split at strict
      · rename_i m mL
        have mm := List.mem_filter.1 (List.mem_of_getLast? mL)
        have mi : m.1 ≤ i := of_decide_eq_true mm.2
        have mp := (signature_in_domain g mm.1).1
        obtain ⟨r,R,D⟩ := signature_actual_endpoint g mm.1
        have rn : r ≠ [] := c.nonemptyRow _ (List.mem_of_getElem? R)
        have e : m.2=upsilonSeg (endpoint g m.1 1) := by
          rw [endpoint,nth_head,rowAt,R]
          exact D.trans (congrArg upsilonSeg (head_map_end _ rn))
        have B : upsilon root ≤ endpoint g m.1 1 := by
          by_cases Z : m.1=1
          · simpa [Z] using le_of_not_gt first
          · exact h0 _ (by omega) mi
        rw [e,← max_root,← E] at strict
        exact strict.not_ge ((root_le_of_segment (upsilonSeg_mono B)).trans (le_max_left _ _))
      · change 1+upsilon (initialSegment g).1 < endpoint g i 1 at strict
        rw [← E,← max_root] at strict
        let l := (initialSegment g).1
        have H : upsilon l < upsilon root := (le_max_left _ _).trans_lt strict
        have ec : endpoint g 1 1=tEnd (firstVal g) := by
          rw [endpoint,nth_head]
          cases g <;> rfl
        have fc : endpoint g 1 1 ≤ upsilon (l+1) := ec.symm ▸ (good_regular c K nz).firstCap
        have bound : upsilon root ≤ upsilon (l+1) := (le_of_not_gt first).trans fc
        have firstEq : endpoint g 1 1=upsilon root := by
          have eq : root=l+1 := le_antisymm (upsilon_strictMono.le_iff_le.1 bound)
            (Order.add_one_le_iff.2 (upsilon_strictMono.lt_iff_lt.1 H))
          exact le_antisymm (fc.trans_eq (congrArg upsilon eq).symm) (le_of_not_gt first)
        have W₁ : ¬1 < (rowAt g 1).length := by
          intro w
          have A : Eligible g i (0,0) := ⟨rowAt g 1,row_lookup le_rfl (by omega),by omega,w,
            by rw [firstEq,← E]⟩
          exact names ⟨toLex (0,0),candidate_exact.2 A⟩
        have W₁' : (rowAt g 1).length ≤ 1 := le_of_not_gt W₁
        have U : (unit g 1).value < upsilon root := unit_first_nonhigh H firstEq
        have Z := K.2.2.2 1 le_rfl (by omega : 1 < g.length)
        have eps : IsEps (upsilon root) := upsilon_eps root (fun z=>by simp [z,upsilon_zero] at H)
        have L : lastEnd g 1=endpoint g 1 1 := by
          have q : (rowAt g 1).length=1 := le_antisymm W₁'
            (List.length_pos_iff.2 (c.nonemptyRow _ (List.mem_of_getElem? (row_lookup le_rfl (by omega : 1 ≤ g.length)))))
          obtain ⟨x,e⟩ := List.length_eq_one_iff.1 q
          rw [lastEnd,endpoint,nth_head,e]; rfl
        have M : maxBase g 1=unit g 1 := by
          change baseAt g 1 (rowAt g 1).length=_
          exact if_pos W₁'
        rw [critical,if_pos W₁',M,L,firstEq] at Z
        have le : nth g 2 1 ≤ upsilon root :=
          (Order.lt_add_one_iff.1 Z.1).trans ((log_le_self _ _).trans (Ordinal.div_le_of_le_mul
            (le_mul_of_one_le_left bot_le (unit_one_le K.1 (by omega : 1 ≤ g.length)))))
        have lt := le.lt_of_ne (Z.2 U eps)
        have Q := good_regular c K nz
        have r : rowAt g 2∈g := List.mem_of_getElem? (row_lookup (by omega) (by omega))
        have positive : nth g 2 1 ≠ 0 := by
          rw [nth_current (by omega) (by omega) (by omega) (List.length_pos_iff.2 (Q.rows _ r))]
          exact Q.pos _ r _ (List.getElem_mem _)
        exact (h0 2 le_rfl (by omega)).not_gt ((tEnd_le positive).trans_lt lt)
end
end LogicUnity.CrossRepo.Wilken2021W135WideTailHeadNonroot
open LogicUnity.CrossRepo.Wilken2021W135WideTailHeadNonroot
#print axioms later_wide_head_nonroot
