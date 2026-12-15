import LogicUnity.CrossRepo.ReflectionAfterFirstLong
import LogicUnity.CrossRepo.ReflectionRelocatedLong

/-! The second long wave, with the first long wave retained in the
common frozen prefix. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SecondLong

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary AfterFirstLong
open FirstLongWave (target below_target cutoff_pos)
open FirstLongExact (small_power rho_aligned terminal_cap_of_length)
open PostLongBand (source_after_first_long)
open TransfiniteWaveInduction (rho cutoff D D_normal D_mono Formula CorrectAt band_or_limit)
open TransfiniteNames
open OrdinalSplitGame (unit unit_pos)

abbrev O := Ordinal.{0}
noncomputable def middle : O := rho*3
noncomputable def endIndex : O := rho*4
noncomputable def fourth : O := D endIndex

theorem middle_add : origin+rho=middle := by
  rw [origin,middle,show (3:O)=2+1 by norm_num,mul_add,mul_one]

theorem end_add : middle+rho=endIndex := by
  rw [middle,endIndex,show (4:O)=3+1 by norm_num,mul_add,mul_one]

theorem originEnd : origin+rho*2=endIndex := by
  rw [show (2:O)=1+1 by norm_num,mul_add,mul_one,←add_assoc,middle_add,end_add]

theorem middle_lt : origin < middle := by rw [←middle_add]; exact lt_add_of_pos_right _ WaveGeometry.rho_pos

theorem end_lt : middle < endIndex := by rw [←end_add]; exact lt_add_of_pos_right _ WaveGeometry.rho_pos

theorem multiple_aligned (q : O) (k : ℕ) : unit k∣rho*q := by
  obtain ⟨s,hs⟩ := rho_aligned k
  exact ⟨s*q,by rw [hs,mul_assoc]⟩

theorem missing_level {a i : O} (al : ∀ k, unit k∣a)
    (ai : a < i) (it : i < a+rho) : ∃ k, ¬ unit k∣i := by
  let r := i-a
  have sum : a+r=i := Ordinal.add_sub_cancel_of_le ai.le
  have pos : 0 < r := (isNormal_add_right a).strictMono.lt_iff_lt.mp (by rwa [add_zero,sum])
  have small : r < rho := (isNormal_add_right a).strictMono.lt_iff_lt.mp (by rwa [sum])
  obtain ⟨k,h⟩ := small_power small
  refine ⟨k,fun d => ?_⟩
  have dr : unit k∣r := (Ordinal.dvd_add_iff (al k)).mp (sum.symm ▸ d)
  obtain ⟨q,qr⟩ := dr
  have qp : 0 < q := by
    by_contra! no
    rw [le_antisymm no zero_le,mul_zero] at qr
    exact (ne_of_gt pos) qr
  have le := (isNormal_mul_right (unit_pos k)).strictMono.monotone (one_le_iff_pos.mpr qp)
  rw [mul_one,←qr] at le
  exact not_lt_of_ge le h

theorem at_patched_limit {i : O} (il : IsSuccLimit i) (old : ∀ z < D i, PatchedAt z) :
    LimitRoof (D i) := by
  intro q qi
  obtain ⟨j,ji,qj⟩ := (D_normal.lt_iff_exists_lt il).mp qi
  have sj : j+1 < i := by rw [←succ_eq_add_one]; exact il.isSuccPrelimit.succ_lt ji
  exact ⟨D (j+1),qj.trans (D_mono (lt_add_one j)),D_mono sj,successor_roof (D_mono sj) old⟩

theorem enum_patched_limit {i : O} (il : IsSuccLimit i) (old : ∀ z < D i, PatchedAt z) :
    ∀ z ≤ D i, ClosedRoof z ↔ ∃ j ≤ i, D j=z := by
  intro z zi
  rcases lt_or_eq_of_le zi with lt|rfl
  · obtain ⟨j,ji,zj⟩ := (D_normal.lt_iff_exists_lt il).mp lt
    constructor
    · intro h
      obtain ⟨k,kj,eq⟩ := (enum_grid (D_mono ji) old _ zj.le).mp h
      exact ⟨k,kj.trans ji.le,eq⟩
    · rintro ⟨k,_,rfl⟩
      exact (enum_grid (D_mono ji) old _ zj.le).mpr
        ⟨k,(D_mono.lt_iff_lt.mp zj).le,rfl⟩
  · exact iff_of_true (Or.inr (at_patched_limit il old)) ⟨i,le_rfl,rfl⟩

theorem overtaken_from_aligned {a j i e : O} (al : ∀ k, unit k∣a)
    (ae : D a < e) (ej : e < D j) (ji : j < i) (jr : j < a+rho)
    (old : ∀ z < D i, PatchedAt z) (g : Map Fact e (D i) true)
    (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=D i)
    (fix : ∀ x : Point e, x.val < e → (g.fn x).val=x.val) : False := by
  have aj : a < j := D_mono.lt_iff_lt.mp (ae.trans ej)
  let r := j-a
  have eq : a+r=j := Ordinal.add_sub_cancel_of_le aj.le
  have short : r < rho := (isNormal_add_right a).strictMono.lt_iff_lt.mp (by rwa [eq])
  let P : O → Prop := fun x => ∃ xe : x ≤ e, (g.fn ⟨x,xe⟩).val=x
  have start : P (D a) := ⟨ae.le,fix _ ae⟩
  have step : ∀ (k : ℕ) {x y}, P x → x < y → y < D i → RoofIndexLevel k y →
      (∀ z, x < z → z < y → ¬ RoofIndexLevel k z) → P y := by
    intro k x y h xy yc mark min
    obtain ⟨xe,xf⟩ := h
    obtain ⟨ye,yf⟩ := next_level_fixed g cap xe xf xy yc mark min (k := k)
    exact ⟨ye.le,yf⟩
  have out : P (D (a+r)) := relative_index_run D_mono (enum_grid (D_mono ji) old)
    (D_mono ji) step al short (by rw [eq]) start
  obtain ⟨le,_⟩ := out
  rw [eq] at le
  exact not_lt_of_ge le ej

theorem source_at_next_long_limit {i e : O} (mi : middle < i) (it : i ≤ endIndex)
    (lim : IsSuccLimit i) (old : ∀ z < D i, PatchedAt z) (ec : e < D i)
    (g : Map Fact e (D i) true) (cap : (g.fn ⟨e,(show e ≤ e from le_rfl)⟩).val=D i)
    (fix : ∀ x : Point e, x.val < e → (g.fn x).val=x.val) : e=third := by
  have tc : target < D i := D_mono (middle_lt.trans mi)
  have te := source_after_first_long tc g
  rcases lt_trichotomy e third with lt|eq|gt
  · have mlim : IsSuccLimit middle := by rw [←middle_add]; exact isSuccLimit_add _ WaveGeometry.rho_limit
    obtain ⟨j,jm,ej⟩ := (D_normal.lt_iff_exists_lt mlim).mp lt
    have jr : j < origin+rho := middle_add.symm ▸ jm
    exact (overtaken_from_aligned origin_aligned te ej (jm.trans mi) jr old g cap fix).elim
  · exact eq
  · obtain ⟨j,ji,ej⟩ := (D_normal.lt_iff_exists_lt lim).mp ec
    have jr : j < middle+rho := end_add.symm ▸ ji.trans_le it
    exact (overtaken_from_aligned (multiple_aligned 3) gt ej ji jr old g cap fix).elim

theorem no_middle_limit {i : O} (mi : middle < i) (it : i < endIndex)
    (lim : IsSuccLimit i) (old : ∀ z < D i, PatchedAt z) {xs : List O} {l : ℕ}
    (last : xs.getLast?=some (D i)) : ¬ Fact xs l := by
  intro f
  have len := not_nonterminal_of_unique_earlier_heads f last (fun zc => unique_of_patched (old _ zc))
  obtain ⟨e,_,_,_,ec,g,cap,fix⟩ := terminal_cap_of_length len last f
  have eq := source_at_next_long_limit mi it.le lim old ec g cap fix
  subst e
  obtain ⟨k,fail⟩ := missing_level (multiple_aligned 3) mi (end_add.symm ▸ it)
  have mlim : IsSuccLimit middle := by rw [←middle_add]; exact isSuccLimit_add _ WaveGeometry.rho_limit
  have sm : ∀ z < D middle, PatchedAt z := fun z h => exact_through_third z h.le
  have atM := at_patched_limit mlim sm
  have levM := (level_on_index D_mono (enum_patched_limit mlim sm) le_rfl k).mpr (multiple_aligned 3 k)
  have levI : RoofIndexLevel k (D i) := by
    have pull := map_test g (boundaryLevel k) ⟨third,(show third ≤ third from le_rfl)⟩
    have pt : g.fn ⟨third,(show third ≤ third from le_rfl)⟩ =
        (⟨D i,(show D i ≤ D i from le_rfl)⟩ : Point (D i)) := Subtype.ext cap
    rw [pt] at pull
    exact (boundaryLevel_at_limit true le_rfl (at_patched_limit lim old) k).mp
      (pull.mpr ((boundaryLevel_at_limit true le_rfl atM k).mpr levM))
  exact fail ((level_on_index D_mono (enum_patched_limit lim old) le_rfl k).mp levI)

theorem exact_before_fourth (c : O) (top : c < fourth) : PatchedAt c := by
  induction c using (wellFounded_lt (α:=O)).induction with
  | h c ih =>
    by_cases b : c ≤ third
    · exact exact_through_third c b
    · have tc := lt_of_not_ge b
      have ft : target < c := (D_mono middle_lt).trans tc
      have old : ∀ z < c, PatchedAt z := fun z zc => ih z zc (zc.trans top)
      rcases band_or_limit (cutoff_pos.trans (below_target.trans ft)) (show c ≤ D endIndex from top.le) with
        ⟨j,_,lo,hi⟩|⟨i,_,lim,eq⟩
      · exact next_band lo hi ft old
      · subst c
        have mi : middle < i := D_mono.lt_iff_lt.mp tc
        have it : i < endIndex := D_mono.lt_iff_lt.mp top
        intro xs l last
        simp only [PatchedFormula,ne_of_gt ft,if_false]
        constructor
        · exact fun f => (no_middle_limit mi it lim old last f).elim
        · rintro ⟨_,_,_,j,e,_⟩
          have e' : i=j+1 := D_mono.injective e
          have ht : j < i := e'.symm ▸ lt_add_one j
          have h' := lim.isSuccPrelimit.succ_lt ht
          rw [succ_eq_add_one,←e'] at h'
          exact ((lt_irrefl _) h').elim

theorem end_limit : IsSuccLimit endIndex := by
  rw [←end_add]
  exact isSuccLimit_add _ WaveGeometry.rho_limit

theorem exact_fourth {xs : List O} {l : ℕ} (last : xs.getLast?=some fourth) :
    Fact xs l ↔ xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2 ≤ l ∧ xs.head?=some third := by
  have st : third < fourth := D_mono end_lt
  have regular : ∀ z, D origin < z → z < RelocatedLong.dst origin → CorrectAt z := by
    intro z lo hi
    have b : z < fourth := by simpa only [RelocatedLong.dst,originEnd,fourth] using hi
    change target < z at lo
    have h := exact_before_fourth z b
    intro ys k endp
    simpa [PatchedFormula,ne_of_gt lo] using h ys k endp
  have skipS : ∀ ys, ys.getLast?=some (RelocatedLong.src origin) → ¬ Fact ys 1 := by
    have eq : RelocatedLong.src origin=third := by rw [RelocatedLong.src,middle_add]; rfl
    rw [eq]
    exact fun ys h f => no_roof_at_third h f
  have skipT : ∀ ys, ys.getLast?=some (RelocatedLong.dst origin) → ¬ Fact ys 1 := by
    have eq : RelocatedLong.dst origin=fourth := by rw [RelocatedLong.dst,originEnd]; rfl
    rw [eq]
    intro ys h f
    have len := not_nonterminal_of_unique_earlier_heads f h
      (fun zc => unique_of_patched (exact_before_fourth _ zc))
    obtain ⟨_,_,_,step,_,_,_,_⟩ := terminal_cap_of_length len h f
    omega
  constructor
  · intro f
    have len := not_nonterminal_of_unique_earlier_heads f last
      (fun zc => unique_of_patched (exact_before_fourth _ zc))
    obtain ⟨e,head,_,step,ec,g,cap,fix⟩ := terminal_cap_of_length len last f
    have eq := source_at_next_long_limit end_lt le_rfl end_limit exact_before_fourth ec g cap fix
    exact ⟨(fact_shape f).1.1,len,step,head.trans (congrArg some eq)⟩
  · rintro ⟨inc,len,l2,head⟩
    exact RelocatedLong.relocated_fact regular skipS skipT
      (by rw [RelocatedLong.src,middle_add]; exact head)
      (by simpa only [RelocatedLong.dst,originEnd,fourth] using last) inc len l2

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SecondLong

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SecondLong.exact_before_fourth
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.SecondLong.exact_fourth
