-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightPowerLinked; 140 of 164 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightCommonOffset
import LogicUnity.CrossRepo.DotWilkenHeightLinkedReturn
import LogicUnity.CrossRepo.DotWilkenHeightWidthPrep

/-! # DotWilkenHeightPowerLinked

3 of the 3 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`shifted_rowone_to_cap_linked`, `nu_reflects_to_earlier_power_linked`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon)

open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence

open RnKappaIndex (laws)

open RnSerialCalibration (rows_refl)

open RnCarlson2016BasicLemmasDeferred (rows2_imp_rel2Down)

open RnCarlson2016BasicLemmas (SetCoversFixed)

open Alexander313.Carlson (coreBound)

theorem shifted_rowone_to_cap_linked {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ ζ t d : O} (aa : α<A) (ep : (ω:O)^α=α)
    (ξμ : ξ≤muVal rows α) (ζμ : ζ≤muVal rows α) (td : t<d)
    (lim : Order.IsSuccLimit d)
    (B : ∀ x<d,nuVal rows α ξ+x∈blockJBar rows α ξ ∧ nuVal rows α ζ+x∈blockJBar rows α ζ)
    (r : rows 1 (nuVal rows α ξ+t) (nuVal rows α ξ+d)) :
    rows 1 (nuVal rows α ζ+t) (nuVal rows α ζ+d) := by
  let v := nuVal rows α ξ
  let w := nuVal rows α ζ
  let S := {y : O | ∃ x, t≤x ∧ x<d ∧ y=w+x}
  have ne : S.Nonempty := ⟨w+t,t,le_rfl,td,rfl⟩
  have upper : ∀ y∈S,y≤w+d := by
    rintro _ ⟨x,_,xd,rfl⟩
    exact (add_le_add_iff_left _).2 xd.le
  have bd : BddAbove S := ⟨w+d,upper⟩
  have eq : sSup S=w+d := by
    apply le_antisymm (csSup_le ne upper)
    apply le_of_forall_lt
    intro z zd
    rcases lt_or_ge z w with zw|zw
    · exact (zw.trans_le le_self_add).trans_le (le_csSup bd ⟨t,le_rfl,td,rfl⟩ : w+t≤sSup S)
    · have l : z-w<d := (add_lt_add_iff_left w).1 ((Ordinal.add_sub_cancel_of_le zw).trans_lt zd)
      let x := max t (z-w+1)
      have xd : x<d := max_lt td (lim.add_one_lt l)
      have zx : z<w+x := (Ordinal.add_sub_cancel_of_le zw).symm.trans_lt
        ((add_lt_add_iff_left _).2 ((lt_add_one _).trans_le (le_max_right _ _)))
      exact zx.trans_le (le_csSup bd ⟨x,le_max_left _ _,xd,rfl⟩)
  have rr := RnCarlson2016BasicLemmas.lemma_3_8_2 hR ne bd (by
    rintro _ ⟨x,tx,xd,rfl⟩
    rcases tx.lt_or_eq with l|e
    · exact (common_offset_rows hR aa ep ξμ ζμ l (B x xd).1 (B x xd).2).1.1
        ((laws hR).between r ((add_le_add_iff_left _).2 tx) ((add_le_add_iff_left _).2 xd.le))
    · subst x
      exact rows_refl hR (by decide) (by decide) _)
  rwa [eq] at rr

private theorem exists_last_power (ξ : O) : 0 < ξ → ∃ ζ η : O, ξ = ζ + ω ^ η ∧ ω ^ η ≤ ξ := by
  induction ξ using WellFoundedLT.induction with
  | ind ξ ih =>
    intro hξ
    set e := Ordinal.log ω ξ
    have he_le : ω ^ e ≤ ξ := Ordinal.opow_log_le_self ω hξ.ne'
    have he_pos : 0 < ω ^ e := Ordinal.opow_pos e Ordinal.omega0_pos
    set q := ξ / ω ^ e
    set r := ξ % ω ^ e
    have hξ_eq : ω ^ e * q + r = ξ := Ordinal.div_add_mod ξ (ω ^ e)
    have hr_lt_e : r < ω ^ e := Ordinal.mod_lt ξ he_pos.ne'
    have hq_pos : 0 < q := by
      rw [pos_iff_ne_zero]; intro hq0
      have : ξ = r := by rw [← hξ_eq, hq0, mul_zero, zero_add]
      exact hr_lt_e.not_ge (this ▸ he_le)
    have hq_lt_ω : q < ω := by
      have h1 : ξ < ω ^ (e + 1) := Ordinal.lt_opow_succ_log_self Ordinal.one_lt_omega0 ξ
      rw [← Order.succ_eq_add_one, Ordinal.opow_succ] at h1
      exact (Ordinal.lt_mul_iff_div_lt he_pos.ne').1 h1
    by_cases hr : r = 0
    · obtain ⟨n, hn⟩ := Ordinal.lt_omega0.1 hq_lt_ω
      cases n with
      | zero => exact absurd (hn ▸ hq_pos) (lt_irrefl 0)
      | succ k =>
        refine ⟨ω ^ e * (k : O), e, ?_, he_le⟩
        rw [← hξ_eq, hr, add_zero, hn, Nat.cast_succ, mul_add_one]
    · have hr_pos : 0 < r := pos_iff_ne_zero.2 hr
      have hr_lt : r < ξ := hr_lt_e.trans_le he_le
      obtain ⟨ζ', η, hr_eq, hle'⟩ := ih r hr_lt hr_pos
      refine ⟨ω ^ e * q + ζ', η, ?_, hle'.trans hr_lt.le⟩
      rw [add_assoc, ← hr_eq, hξ_eq]

theorem nu_reflects_to_earlier_power_linked {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ t : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (proper : nuVal rows α ξ<t) (r : rows 2 (nuVal rows α ξ) t)
    (Y : Finset O) (base : nuVal rows α ξ∈Y)
    (byY : ∀ y∈Y,nuVal rows α ξ≤y ∧ y<t) :
    ∃ η : O, (ω:O)^η<ξ ∧ ∃ h : O→O, IsCovering rows Y h ∧
      h (nuVal rows α ξ)=nuVal rows α ((ω:O)^η) ∧
      (∀ y∈Y,h y∈blockJBar rows α ((ω:O)^η)) ∧
      ∀ y∈Y, rows 1 y t → rows 1 (h y) (nuVal rows α ((ω:O)^η+1)) := by
  classical
  obtain ⟨ι,i0,iξ,h,H,hv,hI,hlink⟩ :=
    nu_reflects_to_earlier_block_linked hR aa ep ξμ proper r Y base byY
  obtain ⟨ζ,η,he,hq⟩ := exists_last_power ι i0
  let p := (ω:O)^η
  let u := nuVal rows α ι
  let w := nuVal rows α p
  let d := nuWidth rows α p
  have p0 : 0<p := Ordinal.opow_pos η Ordinal.omega0_pos
  have iμ := iξ.trans_le ξμ
  have pμ := hq.trans_lt iμ
  have zw : nuWidth rows α ι = d := by
    rw [he]
    exact nuWidth_shift hR aa ep p0 (he ▸ iμ)
  have ud : u+d=nuVal rows α (ι+1) := by
    rw [←zw]
    exact nuWidth_endpoint hR aa ep iμ
  have wd : w+d=nuVal rows α (p+1) := nuWidth_endpoint hR aa ep pμ
  have B (x : O) (hx : x<d) :
      u+x∈blockJBar rows α ι ∧ w+x∈blockJBar rows α p := by
    unfold blockJBar
    rw [if_pos iμ,if_pos pμ,←ud,←wd]
    exact ⟨⟨le_self_add,(add_lt_add_iff_left _).2 hx⟩,
      ⟨le_self_add,(add_lt_add_iff_left _).2 hx⟩⟩
  let f : O→O := fun y=>w+(y-u)
  have pIn (y : O) (hy : y∈Y.image h) : y∈blockJBar rows α ι := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
    exact hI z hz
  have subE (y : O) (hy : y∈Y.image h) : u+(y-u)=y :=
    Ordinal.add_sub_cancel_of_le (bar_left (pIn y hy))
  have less (y : O) (hy : y∈Y.image h) : y-u<d := by
    have z := pIn y hy
    unfold blockJBar at z
    rw [if_pos iμ,←ud] at z
    exact (add_lt_add_iff_left _).1 ((subE _ hy).trans_lt z.2)
  have cover : IsCovering rows (Y.image h) f := by
    have neg (x y : O) (hx : x∈Y.image h) (hy : y∈Y.image h) (xy : x<y) : x-u<y-u :=
      (add_lt_add_iff_left u).1 ((subE _ hx).trans_lt (xy.trans_eq (subE _ hy).symm))
    refine ⟨fun x hx y hy xy=>(add_lt_add_iff_left w).2 (neg _ _ hx hy xy),?_,?_⟩
    · intro x hx y hy r
      rcases (RnSerialCalibration.rows_le hR (by decide) r).lt_or_eq with xy|rfl
      · have h := (common_offset_rows hR aa ep iμ.le pμ.le (neg _ _ hx hy xy)
          (B _ (less _ hy)).1 (B _ (less _ hy)).2).1
        rw [subE _ hx,subE _ hy] at h
        exact h.1 r
      · exact rows_refl hR (by decide) (by decide) _
    · intro x hx y hy r
      rcases (RnSerialCalibration.rows_le hR (by decide) r).lt_or_eq with xy|rfl
      · have h := (common_offset_rows hR aa ep iμ.le pμ.le (neg _ _ hx hy xy)
          (B _ (less _ hy)).1 (B _ (less _ hy)).2).2
        rw [subE _ hx,subE _ hy] at h
        exact h.1 r
      · exact rows_refl hR (by decide) (by decide) _
  refine ⟨η,hq.trans_lt iξ,f ∘ h,H.comp cover,?_,?_,?_⟩
  · change w+(h (nuVal rows α ξ)-u)=w
    rw [hv,Ordinal.sub_self,add_zero]
  · intro y hy
    exact (B _ (less _ (Finset.mem_image_of_mem _ hy))).2
  · intro y hy r
    have hy' := Finset.mem_image_of_mem h hy
    have z := hlink y hy r
    rw [←ud,←subE _ hy'] at z
    have rr := shifted_rowone_to_cap_linked hR aa ep iμ.le pμ.le (less _ hy')
      (nuWidth_limit hR aa ep pμ) B z
    exact wd ▸ rr

end LogicUnity.CrossRepo.DotWilkenHeight
