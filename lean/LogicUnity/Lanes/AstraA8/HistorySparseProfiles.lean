import LogicUnity.Lanes.AstraA8.HistorySparseDebt
import LogicUnity.CrossRepo.RawCompletionPrefix

/-! Only genuinely moved named inputs can open a completion in a stable
literal read. Every row using the same input reads a cutoff of the same
descending predecessor profile in the uncompleted old tape. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawStableCopy RawCompletionPrefix
open LogicUnity.Lanes.AstraA8.Wide
variable {W P : Pat} {q r : R} {lo hi x n : ℕ}

def Profile (P : Pat) (hi : ℕ) : Row := (chainXs P 0 hi hi).drop 1

theorem chain_dropLast_cut (v : Valid P) (b : x≤P.length) (fuel : x≤n) :
    (chainXs P lo n x).dropLast=(chainXs P 0 n x).takeWhile (fun y=>decide (lo<y)) := by
  induction n generalizing x with
  | zero =>
    have : x=0 := by omega
    subst x
    simp [chainXs]
  | succ n ih =>
    by_cases h : lo<x
    · have p : 0<x := by omega
      have down := predecessor_lt v p b
      have ne := chain_nonempty P lo n (predecessor P x)
      simp only [chainXs,if_pos h,if_pos p,List.takeWhile_cons,decide_eq_true h,if_true]
      change (x::chainXs P lo n (predecessor P x)).dropLast =
        x::(chainXs P 0 n (predecessor P x)).takeWhile (fun y=>decide (lo<y))
      rw [List.dropLast_cons_of_ne_nil ne,ih (x:=predecessor P x) (by omega) (by omega)]
    rw [chainXs,if_neg h,List.dropLast_singleton]
    by_cases big : 0<x <;> simp [chainXs,big,h]

theorem insertion_profile (v : Valid P) (h : lo<hi) (b : hi≤P.length) :
    inserted P lo hi=(Profile P hi).takeWhile (fun y=>decide (lo<y)) := by
  unfold inserted Profile
  rw [chain_head P h,chain_head P (show 0<hi by omega)]
  simp only [List.drop_succ_cons,List.drop_zero]
  have down := predecessor_lt v (by omega : 0<hi) b
  exact chain_dropLast_cut v (by omega) (by omega)

theorem inputs_between (row : RowAt n q) (h : x∈inputs q) : hd q≤x ∧ x<cutLo q := by
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem h
  have ar : j<arity q := by rwa [(lengths row).1] at hj
  have jf : j<q.1.length := by unfold arity at ar;omega
  have z : x=q.1.getD j 0 := by
    rw [←e]
    unfold inputs
    rw [List.getElem_take,List.getD_eq_getElem _ _ jf]
  rw [z]
  exact ⟨(named row ar).1,(named row ar).2.1⟩

theorem literal_profile (valid : Valid (W++[q])) (stable : Stable W)
    (high : 3≤hd q) (fits : Fits q (spanRows W q))
    (mr : r∈spanRows W q) (suit : suitable r.1=true) :
    let C := W++(spanRows W q).map (mapRow (act q))
    names C (mapRow (act q) r) =
      if gapHi r∈inputs q then
        ((Profile W (act q (gapHi r))).takeWhile (fun y=>decide (act q (gapLo r)<y))).reverse
      else [] := by
  intro C
  let H := W.take (cutLo q-1)
  let B := spanRows W q
  have row := rowAt_last valid
  have bound := cuts row
  have a : 3≤cutLo q := high.trans (head_le_cut row.increasing row.step_fits)
  have len : H.length=cutLo q-1 := by unfold H;rw [List.length_take];omega
  have pre : H++B<+:W := by
    unfold H B spanRows
    rw [←List.take_add]
    exact List.take_prefix ..
  have cp := copied_of_fits valid high fits
  have cw := copied_valid valid cp
  have bw : base<+:W := List.prefix_of_prefix_length_le valid.starts (List.prefix_append ..)
    (by change 2≤W.length;omega)
  have vw := valid.prefix bw (List.prefix_append ..)
  have b : base<+:H++B := List.prefix_of_prefix_length_le bw pre
    (by change 2≤(H++B).length;rw [List.length_append];omega)
  have vv := vw.prefix b pre
  have ss := RawStableFrontier.stable_prefix vw stable pre
  have fr : Ren H.length W.length (Dom q) (act q) := by rw [len];exact act_ren row high
  obtain ⟨j,hj,e⟩ := List.getElem_of_mem (List.mem_append_right H mr)
  have mrow := vv.rows j hj
  rw [e] at mrow
  have gaps := gap_bounds mrow suit
  have gapBound : gapHi r≤(H++B).length := by
    change j<(H++B).length at hj
    omega
  have sz := suitable_size mrow suit
  have loMem : gapLo r∈r.1 := by
    unfold gapLo
    rw [List.getD_eq_getElem _ _ (by omega : r.2-1<r.1.length)]
    exact List.getElem_mem _
  have hiMem : gapHi r∈r.1 := by
    unfold gapHi
    rw [List.getD_eq_getElem _ _ (by omega : r.2<r.1.length)]
    exact List.getElem_mem _
  have lh := fits.dom _ mr _ loMem
  have hh := fits.dom _ mr _ hiMem
  have gapL : gapLo (mapRow (act q) r)=act q (gapLo r) := by simp only [gapLo,mapRow,fr.get]
  have gapH : gapHi (mapRow (act q) r)=act q (gapHi r) := by simp only [gapHi,mapRow,fr.get]
  by_cases member : gapHi r∈inputs q
  · have p := (inputs_between row member).2
    have old : gapHi r≤H.length := by rw [len];omega
    have hl : act q (gapHi r) ≤ W.length := fr.low hh old
    rw [if_pos member,names,gapL,gapH,←inserted_prefix vw (List.prefix_append ..) hl,
      insertion_profile vw (fr.lt lh hh gaps.1) hl]
  rw [if_neg member]
  by_contra notEmpty
  have older := (open_at_seam fr vv cw ss fits.dom mr suit).mp notEmpty
  have xOld : gapHi r<cutLo q := by omega
  obtain ⟨y,img⟩ := hh xOld
  rcases ((dispatch row).mp img).1.2 with fixed|listed|inside
  · have xFixed := Loose.fix row fixed
    have lFixed := Loose.fix row (gaps.1.trans fixed)
    have ready : Triv (H++B) r := by
      simpa only [List.append_nil] using ss [] _ (List.mem_append_right H mr) suit
    apply notEmpty
    rw [names,gapL,gapH,xFixed,lFixed,←inserted_prefix vv (pre.trans (List.prefix_append ..)) gapBound]
    change inserted (H++B) (gapLo r) (gapHi r)=[] at ready
    rw [ready,List.reverse_nil]
  · exact member listed
  omega

theorem profile_prefix (l1 l2 : ℕ) (ord : l1≤l2) :
    ((Profile P hi).takeWhile (fun y=>decide (l2<y))) <+:
      ((Profile P hi).takeWhile (fun y=>decide (l1<y))) := by
  let T := Profile P hi
  change T.takeWhile _ <+: T.takeWhile _
  induction T with
  | nil => exact List.prefix_refl _
  | cons x T ih =>
    by_cases big : l2<x
    · have small : l1<x := ord.trans_lt big
      obtain ⟨E,eq⟩ := ih
      simp only [List.takeWhile_cons,decide_eq_true big,decide_eq_true small,if_true]
      exact ⟨E,by rw [List.cons_append,eq]⟩
    simp only [List.takeWhile_cons,decide_eq_false_iff_not.mpr big,Bool.false_eq_true,if_false]
    exact List.nil_prefix

#print axioms chain_dropLast_cut
#print axioms insertion_profile
#print axioms literal_profile
#print axioms profile_prefix
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
