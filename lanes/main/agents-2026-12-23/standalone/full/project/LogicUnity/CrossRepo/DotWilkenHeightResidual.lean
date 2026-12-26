-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightResidual; 158 of 183 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotAnswerCoreWallLimitTag
import LogicUnity.CrossRepo.RnCarlsonIncompressible
import LogicUnity.CrossRepo.RnCarlsonRow2Recurrence

/-! # DotWilkenHeightResidual

5 of the 5 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`no_dvd_in_cell`, `residue_witness`, `residue_witness_rigid`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open Proofs.N61 (canonicalAnswer)

open RnCarlsonIncompressible RnKappaRecursion RnCarlsonRow2Recurrence

open RnKappaIndex (laws)

open RnSerialCalibration (rows_le rows_refl rows2_rows1)

open RnCarlsonRecurrence (smallInterval_recurrence nat_lt_canonicalAnswer_two)

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid grid_mono)

open Alexander313.Carlson (coreBound)

private theorem zero_no_rowOne {rows : Rows} (hR : presents (·≤2) false rows)
    {x : O} (p : 0<x) : ¬ rows 1 0 x := by
  have z := kappaVal_spec hR (nat_lt_canonicalAnswer_two 0)
  rw [Nat.cast_zero,kappaVal_zero hR,lhVal_zero] at z
  exact fun h=>p.not_ge (z.2.1.2 h)

theorem no_dvd_in_cell {k v x : O} (kp : 0<k) (vd : k∣v)
    (vx : v<x) (xk : x<v+k) : ¬k∣x := by
  intro xd
  obtain ⟨q,e⟩ := on_grid kp vd xd vx.le
  have ql : q<1 := (grid_mono kp v).lt_iff_lt.mp (by simpa only [e,mul_one] using xk)
  have qz : q=0 := Ordinal.lt_one_iff_zero.mp ql
  exact vx.ne (by simp [e,qz])

theorem cell_residual_cover {rows : Rows} (hR : presents (·≤2) false rows)
    {α u u' : O} (aa : α<A) (eα : (ω:O)^α=α) {T : Finset O} {f : O→O}
    (ud : kappaVal rows α∣u) (u'd : kappaVal rows α∣u')
    (Tl : ∀ t∈T,t<kappaVal rows α)
    (lo : ∀ t∈T,u'≤ f (u+t))
    (hi : ∀ t∈T,f (u+t)<u'+kappaVal rows α)
    (po : ∀ t∈T,0<t → u'<f (u+t))
    (fc : IsCovering rows (T.image (u+·)) f) :
    IsCovering rows T (fun t => f (u+t)-u') := by
  obtain ⟨a1,ai⟩ := admissible_epsilon eα
  let g : O→O := fun t => f (u+t)-u'
  have eg (t : O) (ht : t∈T) : u'+g t=f (u+t) :=
    Ordinal.add_sub_cancel_of_le (lo t ht)
  have gl (t : O) (ht : t∈T) : g t<kappaVal rows α :=
    (add_lt_add_iff_left _).mp ((eg t ht).symm ▸ hi t ht)
  have gp (t : O) (ht : t∈T) (tp : 0<t) : 0<g t := by
    apply (add_lt_add_iff_left u').mp
    rw [add_zero,eg t ht]
    exact po t ht tp
  have gm (s t : O) (hs : s∈T) (ht : t∈T) (st : s<t) : g s<g t := by
    have c := fc.1 _ (Finset.mem_image_of_mem _ hs) _ (Finset.mem_image_of_mem _ ht)
      ((add_lt_add_iff_left u).mpr st)
    exact (add_lt_add_iff_left u').mp (by simpa only [eg s hs,eg t ht] using c)
  obtain ⟨a,ea⟩ := ud
  obtain ⟨b,eb⟩ := u'd
  have rp (i : ℕ) (oi : i=1 ∨ i=2)
      (s : O) (hs : s∈T) (t : O) (ht : t∈T) (r : rows i s t) : rows i (g s) (g t) := by
    have ile : i≤2 := by rcases oi with rfl|rfl <;> decide
    rcases (rows_le hR ile r).lt_or_eq with st|rfl
    · rcases eq_zero_or_pos s with rfl|sp
      · have r1 : rows 1 0 t := by
          rcases oi with rfl|rfl
          · exact r
          · exact rows2_rows1 hR r
        exact (zero_no_rowOne hR st r1).elim
      · have src := smallInterval_recurrence hR a1 aa ai a s t sp st.le (Tl _ ht).le
        have dst := smallInterval_recurrence hR a1 aa ai b (g s) (g t) (gp _ hs sp)
          (gm _ _ hs ht st).le (gl _ ht).le
        rcases oi with rfl|rfl
        · have c := fc.2.1 _ (Finset.mem_image_of_mem _ hs) _ (Finset.mem_image_of_mem _ ht)
            (ea.symm ▸ src.1.mpr r)
          rw [←eg s hs,←eg t ht,eb] at c
          exact dst.1.mp c
        · have c := fc.2.2 _ (Finset.mem_image_of_mem _ hs) _ (Finset.mem_image_of_mem _ ht)
            (ea.symm ▸ src.2.mpr r)
          rw [←eg s hs,←eg t ht,eb] at c
          exact dst.2.mp c
    · exact rows_refl hR (by rcases oi with rfl|rfl <;> decide) ile _
  exact ⟨fun x hx y hy e=>gm x y hx hy e,rp 1 (.inl rfl),rp 2 (.inr rfl)⟩

theorem residue_witness {rows : Rows} (hR : presents (·≤2) false rows)
    {α r : O} (aa : α<A) (rk : r<kappaVal rows α) :
    ∃ T : Finset O, IsIncompressible rows T ∧ r∈T ∧ kappaVal rows (kIndex r)∈T ∧
      ∀ t∈T,kIndex t≤kIndex r ∧ t<kappaVal rows α := by
  classical
  let q := kIndex r
  have qa := (lt_kappaVal_iff_kIndex_lt hR aa).mp rk
  have qA := qa.trans aa
  let X : Finset O := {r,kappaVal rows q}
  have xn : X.Nonempty := ⟨r,by simp [X]⟩
  have xlt : ∀ x∈X,x<coreBound := by
    intro x hx
    simp only [X,Finset.mem_insert,Finset.mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact rk.trans (kappaVal_lt_coreBound hR aa)
    · exact kappaVal_lt_coreBound hR qA
  obtain ⟨T,Tinc,Tsub,Tb⟩ := lemma_6_7 hR xn xlt
  have em : (X.image kIndex).max' (xn.image _) = q := by
    apply le_antisymm
    · apply Finset.max'_le
      intro x hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hx
      simp only [X,Finset.mem_insert,Finset.mem_singleton] at hy
      rcases hy with rfl|rfl
      · exact le_rfl
      · rw [kIndex_kappaVal hR qA]
    · exact Finset.le_max' _ _ (Finset.mem_image_of_mem kIndex (show r∈X from Finset.mem_insert_self _ _))
  refine ⟨T,Tinc,Tsub (by simp [X]),Tsub (show kappaVal rows q∈X from Finset.mem_insert_of_mem (Finset.mem_singleton_self _)),?_⟩
  intro t ht
  have e : kIndex t ≤ q := em ▸ Tb _ ht
  exact ⟨e,(lt_kappaVal_iff_kIndex_lt hR aa).mpr (e.trans_lt qa)⟩

theorem residue_witness_rigid {rows : Rows} (hR : presents (·≤2) false rows)
    {α r u : O} (aa : α<A) (eα : (ω:O)^α=α)
    {T : Finset O} (Tinc : IsIncompressible rows T) (tr : r∈T)
    (tp : kappaVal rows (kIndex r)∈T)
    (Tdom : ∀ t∈T,kIndex t≤kIndex r ∧ t<kappaVal rows α)
    (ud : kappaVal rows α∣u)
    {f : O→O} (fd : kappaVal rows α∣f u)
    (fc : IsCovering rows (insert u (T.image (u+·))) f) :
    f u + kappaVal rows (kIndex r) ≤ f (u+r) := by
  classical
  obtain ⟨a1,ai⟩ := admissible_epsilon eα
  let k := kappaVal rows α
  let q := kIndex r
  let w := kappaVal rows q
  have qp := (lt_kappaVal_iff_kIndex_lt hR aa).mp (Tdom r tr).2
  have qA := qp.trans aa
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR aa eα)
  let U := insert u (T.image (u+·))
  have mu : u∈U := Finset.mem_insert_self _ _
  have mt (t : O) (ht : t∈T) : u+t∈U :=
    Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht)
  have fm (s t : O) (hs : s∈T) (ht : t∈T) (lt : s<t) : f (u+s)<f (u+t) :=
    fc.1 _ (mt _ hs) _ (mt _ ht) ((add_lt_add_iff_left _).mpr lt)
  have low (t : O) (ht : t∈T) : f u≤f (u+t) := by
    rcases eq_zero_or_pos t with rfl|pos
    · simp
    · exact (fc.1 _ mu _ (mt _ ht) (lt_add_of_pos_right _ pos)).le
  have pos (t : O) (ht : t∈T) (p : 0<t) : f u<f (u+t) :=
    fc.1 _ mu _ (mt _ ht) (lt_add_of_pos_right _ p)
  rcases eq_zero_or_pos q with qz|qpos
  · change f u + kappaVal rows q ≤ _
    simpa [qz,kappaVal_zero hR] using low r tr
  have wp : 0<w := (kappaVal_strictMono hR qpos qA).trans_le' (zero_le (a:=kappaVal rows 0))
  have wr : w≤r := kappaVal_le_of_kIndex_eq hR qA rfl
  have fw : f (u+w) ≤ f (u+r) := by
    rcases wr.lt_or_eq with h|h
    · exact (fm _ _ tp tr h).le
    · rw [h]
  by_contra! fail
  have fwa : f (u+w)<f u+k := (fw.trans_lt fail).trans
    ((add_lt_add_iff_left _).mpr (kappaVal_strictMono hR qp aa))
  have notdvd : ¬ k∣f (u+w) := no_dvd_in_cell kp fd (pos w tp wp) fwa
  have hi (t : O) (ht : t∈T) : f (u+t) < f u+k := by
    by_cases tw : t<w
    · exact (fm _ _ ht tp tw).trans fwa
    have wt : w≤t := not_lt.mp tw
    have qi : kIndex t=q := le_antisymm (Tdom t ht).1
      (by by_contra! n; exact wt.not_gt ((lt_kappaVal_iff_kIndex_lt hR qA).2 n))
    have r1 : rows 1 w t := (laws hR).between (kappaVal_spec hR qA).2.1.1 wt
      (le_lhVal_of_kIndex_eq hR qA qi)
    obtain ⟨a,ea⟩ := ud
    have rt : rows 1 (u+w) (u+t) :=
      ea.symm ▸ (smallInterval_recurrence hR a1 aa ai a w t wp wt (Tdom t ht).2.le).1.mpr r1
    have im := fc.2.1 _ (mt _ tp) _ (mt _ ht) rt
    by_contra! e
    have rd := (laws hR).between im fwa.le e
    exact notdvd (dvd_of_rowOne_dvd hR a1 aa ai (dvd_add fd (dvd_refl _)) rd)
  let g : O→O := fun t=>f (u+t)-f u
  have C : IsCovering rows T g := cell_residual_cover hR aa eα ud fd
    (fun t h=>(Tdom t h).2) low hi pos (fc.mono_set (Finset.subset_insert _ _))
  have le := Tinc.2 g C w tp
  have key : w ≤ g w := kappaVal_le_of_le_kIndex hR qA
    (by change kIndex (kappaVal rows q) ≤ kIndex (g w) at le; rwa [kIndex_kappaVal hR qA] at le)
  have c := (add_le_add_iff_left (f u)).mpr key
  rw [Ordinal.add_sub_cancel_of_le (low w tp)] at c
  exact fail.not_ge (c.trans fw)

end LogicUnity.CrossRepo.DotWilkenHeight
