import LogicUnity.CrossRepo.Wilken2021W136KappaTailSegment

namespace LogicUnity.CrossRepo.Wilken2021W137FirstRowKappaSegment
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints
open LogicUnity.CrossRepo.Wilken2021W77NamedUnitGlobalCap
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W131NuRegularityPreservation (nth_head)
open LogicUnity.CrossRepo.Wilken2021W132KappaRegularityPreservation
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
noncomputable section

theorem segprefix_get (l : O) (n : ℕ) {k : ℕ} (H : k < n) :
    (segPrefix l n)[k]'(by rwa [Wilken2021W48IndexSegmentation.segPrefix_length])=upsilon (l+(k:O)+1) := by
  induction n with
  | zero => omega
  | succ n ih =>
    change (segPrefix l n++[upsilon (l+(n:O)+1)])[k]'(by
      rw [List.length_append,Wilken2021W48IndexSegmentation.segPrefix_length]; simpa using H) = _
    by_cases kN : k < n
    · rw [List.getElem_append_left (by rwa [Wilken2021W48IndexSegmentation.segPrefix_length])]
      exact ih kN
    · have kEq : k=n := by omega
      subst k
      rw [List.getElem_append_right (by rw [Wilken2021W48IndexSegmentation.segPrefix_length])]
      simp [Wilken2021W48IndexSegmentation.segPrefix_length]

theorem firstRow_at (g : Grid) : firstRow g=rowAt g 1 := by cases g <;> rfl

theorem nonfinal_strict {c : IndexChain} (K : KappaNuUpsilon c) {i j k : ℕ}
    (P : 1 ≤ i) (I : i ≤ c.rows.length) (J : 1 ≤ j) (L : j < k)
    (H : k < (rowAt c.rows i).length) : endpoint c.rows i j<endpoint c.rows i k := by
  have R := row_lookup P I
  have E := (K.1 _ (List.mem_of_getElem? R)).1
  have A : j-1 < (rowAt c.rows i).dropLast.length := by rw [List.length_dropLast]; omega
  have B : k-1 < (rowAt c.rows i).dropLast.length := by rw [List.length_dropLast]; omega
  have V := List.pairwise_iff_getElem.1 E (j-1) (k-1) A B (by omega)
  rw [List.getElem_dropLast,List.getElem_dropLast] at V
  rw [endpoint,endpoint,nth_current P I J (by omega),nth_current P I (by omega) H.le]
  exact V

def initialRoof (g : Grid) : O := upsilon ((initialSegment g).1+((initialSegment g).2:O)+1)

theorem first_row_raw_below (c : IndexChain) (K : KappaNuUpsilon c) (md : MuDefinedOnRows c.rows)
    (nz : c.rows ≠ [[0]]) : ∀ j,1 ≤ j → j ≤ (rowAt c.rows 1).length → nth c.rows 1 j < initialRoof c.rows := by
  let g := c.rows
  let r := rowAt g 1
  let l := (initialSegment g).1
  let m := prefixLen l r
  let top := upsilon (l+(m:O)+1)
  let floor := upsilon (l+(m:O))
  have gi : 1 ≤ g.length := List.length_pos_iff.2 c.nonempty
  have G := good_regular c K nz
  have rr : r∈g := List.mem_of_getElem? (row_lookup le_rfl gi)
  have n : r ≠ [] := c.nonemptyRow r rr
  obtain ⟨tail,eq⟩ := (prefixLen_spec l r).1
  change segPrefix l m++tail=r at eq
  have len : r.length=m+tail.length := by rw [← eq,List.length_append,Wilken2021W48IndexSegmentation.segPrefix_length]
  have topEq : initialRoof g=top := by
    have E : (initialSegment g).2=m := by change prefixLen l (firstRow g)=m; rw [firstRow_at]
    unfold initialRoof
    rw [E]
  have rootAt (k : ℕ) (k0 : 1 ≤ k) (km : k ≤ m) :
      nth g 1 k=upsilon (l+(k:O)) := by
    have W : k ≤ r.length := by omega
    rw [nth_current le_rfl gi k0 W]
    have Q : r[k-1]?=some (upsilon (l+(k:O))) := by
      rw [← eq,List.getElem?_append_left (by rw [Wilken2021W48IndexSegmentation.segPrefix_length]; omega),
        List.getElem?_eq_getElem (by rw [Wilken2021W48IndexSegmentation.segPrefix_length]; omega),segprefix_get _ _ (by omega)]
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
      simp [Nat.cast_succ,← add_assoc]
    rw [List.getElem?_eq_getElem (by omega)] at Q
    exact Option.some.inj Q
  have firstBound : nth g 1 1 < top := by
    by_cases p : 1 ≤ m
    · exact (rootAt 1 le_rfl p).trans_lt (upsilon_strictMono
        ((add_le_add_right (Nat.cast_le.2 p) l).trans_lt (lt_add_one _)))
    · have Z : m=0 := by omega
      have R : r=tail := by simpa [Z,segPrefix] using eq.symm
      cases tail with
      | nil => exact (n R).elim
      | cons u us =>
        have F : headVal r ≤ upsilon (l+1) := by change headVal (rowAt g 1) ≤ _; rw [← firstRow_at]; exact K.2.1.2.1
        have A : r=segPrefix l (prefixLen l r)++u::us := eq.symm
        exact ((nth_head g 1).trans (by change headVal r=u; rw [R]; rfl)).trans_lt (first_row_after_prefix (K.1 r rr).2 F A)
  have rootAtEnd (k : ℕ) (k0 : 1 ≤ k) (km : k ≤ m) :
      endpoint g 1 k=upsilon (l+(k:O)) := by
    have ko : ((1:ℕ):O) ≤ (k:O) := Nat.cast_le.2 k0
    have kp : (0:O) < (k:O) := zero_lt_one.trans_le (by simpa using ko)
    have q : l+(k:O) ≠ 0 := (kp.trans_le (le_add_self : (k:O) ≤ l+(k:O))).ne'
    have e := upsilon_eps _ q
    rw [endpoint,rootAt k k0 km,tEnd_of_principal (epsP₁₉ e).1 (epsP₁₉ e).2]
  have within : ∀ j,1 ≤ j → j ≤ r.length → nth g 1 j<top := by
    intro j p h
    induction j,p using Nat.le_induction with
    | base => exact firstBound
    | succ j jl ih =>
      have jh : j < r.length := by omega
      obtain ⟨e,edge⟩ := edge_current G.nu le_rfl gi jl jh
      let a := endpoint g 1 j
      have jn : nth g 1 j ≠ 0 := by
        rw [nth_current le_rfl gi jl jh.le]
        exact G.pos _ rr _ (List.getElem_mem _)
      have ab : a < top := (tEnd_le jn).trans_lt (ih jh.le)
      rcases lt_trichotomy a floor with lo | same | high
      · exact edge.trans_lt ((segmentMu_le_inf e (md 1 j le_rfl gi jl jh)).trans_lt
          ((infinity_below_root (.inr e) lo).trans_lt (upsilon_strictMono (lt_add_one _))))
      · have J : j=m := by
          by_cases m0 : m=0
          · have vl := (upsilonSeg_spec (firstVal g)).1
            have E : a=upsilon l := by simpa [floor,m0] using same
            rcases vl with z | L
            · exact False.elim ((epsP₁₉ e).2 (by rw [show endpoint g 1 j=a from rfl,E,show l=0 from z,upsilon_zero]))
            · exact False.elim (md 1 j le_rfl gi jl jh ⟨l,L,E⟩)
          · have m1 : 1 ≤ m := by omega
            rcases lt_trichotomy j m with lt | z | gt
            · have E := (rootAtEnd j jl lt.le).trans_lt
                (upsilon_strictMono (add_lt_add_right (Nat.cast_lt.2 lt) l))
              exact False.elim (E.ne same)
            · exact z
            · have E := nonfinal_strict K le_rfl gi m1 gt jh
              rw [rootAtEnd m m1 le_rfl] at E
              exact False.elim (E.ne' same)
        have B : nth g 1 (j+1)≤top := by
          change nth g 1 (j+1) ≤ segmentMu a at edge
          have mPos : 1≤m := by omega
          have mEq : (m:O)=((m-1:ℕ):O)+1 := by
            simpa only [Nat.cast_succ] using congrArg (fun n : ℕ => (n:O)) (Nat.sub_add_cancel mPos).symm
          have fw : floor=upsilon (l+((m-1:ℕ):O)+1) := by
            simp only [floor,add_assoc]
            rw [← mEq]
          have mm : segmentMu floor=top := by
            rw [fw,segmentMu_endpoint]
            change upsilon ((l+((m-1:ℕ):O)+1)+1)=_
            rw [add_assoc l ((m-1:ℕ):O) 1,← mEq]
          rwa [same,mm] at edge
        apply B.lt_of_ne
        intro E
        cases tail with
        | nil => simp at len; omega
        | cons x xs =>
          have re : r=segPrefix l m++x::xs := eq.symm
          have chosen : nth g 1 (j+1)=x := by
            have V : r[j]?=some x := by
              rw [re,J,List.getElem?_append_right (by rw [Wilken2021W48IndexSegmentation.segPrefix_length]),Wilken2021W48IndexSegmentation.segPrefix_length,Nat.sub_self]
              rfl
            unfold nth entryAt
            rw [row_lookup le_rfl gi,Nat.add_sub_cancel]
            change (r[j]?).getD 0=x
            rw [V]
            rfl
          exact no_extend_prefix re (chosen.symm.trans E)
      · have aNR : a∉range upsilon := by
          rintro ⟨k,E⟩
          have P := upsilon_strictMono.lt_iff_lt.1 (E.symm ▸ high)
          have U := upsilon_strictMono.lt_iff_lt.1 (E.symm ▸ ab)
          exact P.not_ge (Order.lt_add_one_iff.1 U)
        exact edge.trans_lt ((interior_mu_lambda_lt e aNR).1.trans_le (infinity_below_root (.inr e) ab))
  intro j J H
  rw [topEq]
  exact within j J H

theorem initial_upper_segment {g : Grid} {x : O} (h : x < initialRoof g) :
    segLE (upsilonSeg x) (initialSegment g) := by
  let l := (initialSegment g).1
  let m := (initialSegment g).2
  have L : l=0 ∨ IsSuccLimit l := (upsilonSeg_spec (firstVal g)).1
  have E : upsilonSeg (upsilon (l+(m:O)))=initialSegment g :=
    (upsilonSeg_unique L le_rfl (upsilon_strictMono (lt_add_one _))).trans (Prod.eta _)
  by_cases z : upsilon (l+(m:O))≤x
  · have X := upsilonSeg_unique L z h
    exact le_of_eq (congrArg toLex (X.trans (Prod.eta _)))
  · rw [← E]
    exact upsilonSeg_mono (lt_of_not_ge z).le

theorem first_kappa_segments (c : IndexChain) (K : KappaNuUpsilon c)
    (md : MuDefinedOnRows c.rows) (nz : c.rows ≠ [[0]]) (one : c.rows.length=1)
    {y : O} (step : indexOf c=some (.kappa y)) (yn : y ≠ 0) :
    segLE (upsilonSeg y) (initialSegment c.rows) ∧ segLE (upsilonSeg (tEnd y)) (initialSegment c.rows) := by
  let g := c.rows
  let w := (rowAt g 1).length
  have R := row_lookup (g := g) (i := 1) le_rfl (one.symm ▸ le_rfl)
  have N := c.nonemptyRow _ (List.mem_of_getElem? R)
  have Hp : choose (rowAt g g.length).length (maxBase g g.length).value (lastEnd g g.length)=some (.kappa y) := step
  have one' : g.length=1 := one
  have Re : (rowAt g g.length)≠[] := by rw [one']; exact N
  obtain ⟨B,E⟩ := last_critical_choice Re (fun h =>
    (epsP₁₉ (wide_base_eps K.1 (by rw [one']) le_rfl h)).2.bot_lt) Hp
  rw [one'] at B E
  have bound : y < initialRoof g := by
    by_cases small : w ≤ 1
    · rw [critical,if_pos small] at B
      have le : endpoint g 1 1 / (unit g 1).value ≤ endpoint g 1 1 :=
        Ordinal.div_le_of_le_mul (le_mul_of_one_le_left bot_le (unit_one_le K.1 (one.symm ▸ le_rfl)))
      have first := first_row_raw_below c K md nz 1 le_rfl (List.length_pos_iff.2 N)
      have raw := (good_regular c K nz).pos _ (List.mem_of_getElem? R)
        (nth g 1 1) (by rw [nth_current le_rfl (one.symm ▸ le_rfl) le_rfl (List.length_pos_iff.2 N)]; exact List.getElem_mem _)
      exact ((Order.lt_add_one_iff.1 B).trans ((log_le_self _ _).trans le)).trans_lt
        ((tEnd_le raw).trans_lt first)
    · let j := w-1
      have J : 1 ≤ j := by omega
      have jh : j<(rowAt g 1).length := by change j < w; omega
      have jw : j+1 ≤ (rowAt g 1).length := by change j+1 ≤ w; omega
      have M : (maxBase g 1).value=endpoint g 1 j := by
        change (baseAt g 1 w).value=_
        rw [base_previous_column _ _ _ (by omega : 1 < w)]
      have last : lastEnd g 1=endpoint g 1 (j+1) := by
        rw [lastEnd,endpoint,nth_current le_rfl (one.symm ▸ le_rfl) (by omega) jw]
        rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast N]
        simp [List.getLast_eq_getElem,j,w]
      obtain ⟨ep,n⟩ := edge_current K.1 le_rfl (one.symm ▸ le_rfl) J jh
      have pos (k : ℕ) (p : 1 ≤ k) (l : k ≤ w) : nth g 1 k ≠ 0 := by
        rw [nth_current le_rfl (one.symm ▸ le_rfl) p l]
        exact (good_regular c K nz).pos _ (List.mem_of_getElem? R) _ (List.getElem_mem _)
      have below : endpoint g 1 j < initialRoof g :=
        (tEnd_le (pos j J jh.le)).trans_lt (first_row_raw_below c K md nz j J jh.le)
      rw [critical,if_neg small,M,last] at B
      rw [M,last] at E
      exact wide_root_barrier ep (md 1 j le_rfl (one.symm ▸ le_rfl) J jh) below
        ((tEnd_le (pos (j+1) (by omega) jw)).trans n) B E
  exact ⟨initial_upper_segment bound,(upsilonSeg_mono (tEnd_le yn)).trans (initial_upper_segment bound)⟩
end
end LogicUnity.CrossRepo.Wilken2021W137FirstRowKappaSegment
open LogicUnity.CrossRepo.Wilken2021W137FirstRowKappaSegment
#print axioms first_row_raw_below
#print axioms first_kappa_segments
