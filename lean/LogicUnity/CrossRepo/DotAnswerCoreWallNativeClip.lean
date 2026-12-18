import LogicUnity.CrossRepo.DotAnswerCoreWallLimitTag
import LogicUnity.CrossRepo.RnCarlsonIncompressible

/-! Native clipping via an actual least wall witness. For an internal
κ-multiple with coefficient q<α, the tail g(q) belongs to the preceding
core. A witness forcing that exact offset cannot be compressed past an
earlier grid point whose reach has already been bounded. -/
namespace LogicUnity.CrossRepo.DotAnswerCoreWall

open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open Proofs.N61 (canonicalAnswer)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnKappaIndex (laws)
open RnCarlsonRecurrence (smallInterval_recurrence nat_lt_canonicalAnswer_two)
open RnCarlson2016BasicLemmasDeferred (rows1_imp_rel1)
open RnSerialCalibration (rows2_rows1 rows_le rows_refl)

theorem wall_witness {rows : Rows} (hR : presents (·≤2) false rows)
    {q : O} (hq : q<A) :
    ∃ T : Finset O, lhVal q∈T ∧ (∀ x∈T,x≤lhVal q) ∧
      ∀ f, IsCovering rows T f → lhVal q≤f (lhVal q) := by
  classical
  let X : Finset O := {lhVal q}
  have ne : X.Nonempty := ⟨lhVal q,by simp [X]⟩
  have lt : ∀ x∈X,x<Alexander313.Carlson.coreBound := by
    simpa [X] using lhVal_lt_coreBound hq
  obtain ⟨T,hT,hsub,Tbound⟩ := lemma_6_7 hR ne lt
  have tm : lhVal q∈T := hsub (by simp [X])
  have kb : ∀ x∈T,kIndex x≤q := by
    intro x hx
    have h := Tbound x hx
    have e : (X.image kIndex).max' (ne.image _) = q := by simp [X,kIndex_lhVal hR hq]
    rwa [e] at h
  have tv : ∀ x∈T,x≤lhVal q := by
    intro x hx
    have z := incompressibleCovering_lt_coreBound hR hT hx
    have ki := kIndex_lt_canonicalAnswer_iff.mpr z
    have le := le_lhVal_of_kIndex_eq hR ki (show kIndex x=kIndex x from rfl)
    rcases (kb x hx).lt_or_eq with lt|e
    · exact le.trans (lhVal_strictMono lt hq).le
    · exact le.trans_eq (congrArg lhVal e)
  have Tne : T.Nonempty := ⟨_,tm⟩
  have mx : T.max' Tne=lhVal q := (tv _ (Finset.max'_mem _ _)).antisymm (Finset.le_max' _ _ tm)
  have inc := (incompressibleCovering_max_eq_lhVal hR Tne hT).2.2
  refine ⟨T,tm,tv,?_⟩
  simpa [mx] using inc

/-- Clip each genuine internal κ-multiple with coefficient below the
epsilon index. This is a native, absolute upper bound, not another
conditional relative-context theorem. -/
theorem native_clip_small_coefficient {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ : O} (ha : α<A) (he : (ω:O)^α=α) (hξ : ξ≤muVal rows α) :
    ∀ q < α, 0<q → nuVal rows α ξ+kappaVal rows α*q∈blockJ rows α ξ →
      ¬ rows 1 (nuVal rows α ξ+kappaVal rows α*q)
        (nuVal rows α ξ+kappaVal rows α*q+lhVal q+1) := by
  classical
  obtain ⟨a1,ai⟩ := admissible_epsilon he
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  have kp : 0<k := zero_lt_one.trans (native_kappa_gt_one hR ha he)
  have vd : k∣v := (nuVal_mem_nuSet hR a1 ha ai hξ).2.1
  intro q
  induction q using WellFoundedLT.induction with
  | ind q ih =>
    intro qa qp wJ cross
    let w := v+k*q
    change rows 1 w (w+lhVal q+1) at cross
    have vw : v<w := by
      have h := grid_mono kp v qp
      simpa [w] using h
    have wd : k∣w := dvd_add vd (dvd_mul_right _ _)
    have vw2 := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 ha ai hξ).mpr ⟨wJ,wd⟩
    have qA := qa.trans ha
    obtain ⟨T,Ttop,Tle,Tforce⟩ := wall_witness hR qA
    let X : Finset O := {v}
    let Y : Finset O := insert w (T.image (w+·))
    have wm : w∈Y := Finset.mem_insert_self _ _
    have ym (t : O) (ht : t∈T) : w+t∈Y :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ht)
    have yB : ∀ y∈Y,w≤y ∧ y<w+lhVal q+1 := by
      intro y hy
      rcases Finset.mem_insert.mp hy with rfl|hy
      · exact ⟨le_rfl,le_self_add.trans_lt (lt_add_one _)⟩
      · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
        exact ⟨le_self_add,((add_le_add_iff_left _).mpr (Tle t ht)).trans_lt (lt_add_one _)⟩
    obtain ⟨f,hf,gap,below⟩ := (rows1_imp_rel1 hR cross).2 X Y (by simpa [X] using vw) yB
    let u := f w
    have vu : v<u := gap v (by simp [X]) w wm
    have uw : u<w := below w wm
    have r : rows 2 v u := by
      have h := hf.1.2.2 v (Finset.mem_union_left _ (by simp [X])) w (Finset.mem_union_right _ wm) vw2
      simpa only [hf.2 v (by simp [X])] using h
    have ud : k∣u := dvd_of_rowTwo_dvd hR a1 ha ai vd r
    obtain ⟨j,e⟩ := on_grid kp vd ud vu.le
    have jq : j<q := (grid_mono kp v).lt_iff_lt.mp (e ▸ uw)
    have jp : 0<j := by
      by_contra no
      have e0 : j=0 := le_antisymm (not_lt.mp no) zero_le
      simp [e0] at e
      exact vu.ne' e
    have uj : u∈blockJ rows α ξ := ⟨vu.le,uw.le.trans wJ.2⟩
    have stop := ih j jq (jq.trans qa) jp (e ▸ uj)
    have stop' : ¬ rows 1 u (u+lhVal j+1) := by
      rw [e]
      exact stop
    have fmono {s t : O} (hs:s∈Y) (ht:t∈Y) (st:s<t) : f s<f t :=
      hf.1.1 _ (Finset.mem_union_right _ hs) _ (Finset.mem_union_right _ ht) st
    have reached (t : O) (ht : t∈T) : rows 1 u (f (w+t)) :=
      hf.1.2.1 w (Finset.mem_union_right _ wm) _ (Finset.mem_union_right _ (ym t ht))
        ((laws hR).between cross le_self_add (yB _ (ym t ht)).2.le)
    have ub (t : O) (ht : t∈T) : f (w+t)≤u+lhVal j := by
      apply Order.lt_add_one_iff.mp
      by_contra bad
      exact stop' ((laws hR).between (reached t ht) (le_self_add.trans le_self_add) (le_of_not_gt bad))
    have ul (t : O) (ht : t∈T) : u≤f (w+t) := (laws hR).le (reached t ht)
    let g : O→O := fun t => f (w+t)-u
    have eg (t : O) (ht : t∈T) : u+g t=f (w+t) := Ordinal.add_sub_cancel_of_le (ul t ht)
    have gt (t : O) (ht : t∈T) : g t≤lhVal j :=
      (add_le_add_iff_left _).mp ((eg t ht).symm ▸ ub t ht)
    have gl (t : O) (ht : t∈T) : g t<k :=
      (gt t ht).trans_lt (lhVal_lt_kappaVal_of_lt hR (jq.trans qa) ha)
    have tl (t : O) (ht : t∈T) : t<k :=
      (Tle t ht).trans_lt (lhVal_lt_kappaVal_of_lt hR qa ha)
    have g0 : g 0=0 := by simp [g,u,w]
    have gg (s t : O) (hs : s∈T) (ht:t∈T) (lt:s<t) : g s<g t := by
      have hh := fmono (ym _ hs) (ym _ ht) ((add_lt_add_iff_left _).mpr lt)
      rw [←eg s hs,←eg t ht] at hh
      exact (add_lt_add_iff_left _).mp hh
    have gp (t : O) (ht : t∈T) (tp : 0<t) : 0<g t := by
      have hf := fmono wm (ym _ ht) (lt_add_of_pos_right _ tp)
      have hf' : u+0 < u+g t := by simpa only [add_zero,eg t ht] using hf
      exact (add_lt_add_iff_left _).mp hf'
    obtain ⟨m,hm⟩ := wd
    obtain ⟨n,hn⟩ := ud
    have preserving (i : ℕ) (oi : i=1 ∨ i=2)
        (s t : O) (hs : s∈T) (ht : t∈T) (sr : rows i s t) : rows i (g s) (g t) := by
      have st : s≤t := rows_le hR (by rcases oi with rfl|rfl <;> decide) sr
      rcases st.lt_or_eq with st|rfl
      · rcases eq_zero_or_pos s with rfl|sp
        · have r1 : rows 1 0 t := by
            rcases oi with rfl|rfl
            · exact sr
            · exact rows2_rows1 hR sr
          have h0 := kappaVal_spec hR (nat_lt_canonicalAnswer_two 0)
          rw [Nat.cast_zero,kappaVal_zero hR,lhVal_zero] at h0
          exact (st.not_ge (h0.2.1.2 r1)).elim
        · have a := smallInterval_recurrence hR a1 ha ai m s t sp st.le (tl t ht).le
          have z := smallInterval_recurrence hR a1 ha ai n (g s) (g t) (gp _ hs sp)
            (gg _ _ hs ht st).le (gl t ht).le
          rcases oi with rfl|rfl
          · have sw : rows 1 (w+s) (w+t) := hm.symm ▸ a.1.mpr sr
            have out := hf.1.2.1 _ (Finset.mem_union_right _ (ym _ hs)) _
              (Finset.mem_union_right _ (ym _ ht)) sw
            rw [←eg s hs,←eg t ht,hn] at out
            exact z.1.mp out
          · have sw : rows 2 (w+s) (w+t) := hm.symm ▸ a.2.mpr sr
            have out := hf.1.2.2 _ (Finset.mem_union_right _ (ym _ hs)) _
              (Finset.mem_union_right _ (ym _ ht)) sw
            rw [←eg s hs,←eg t ht,hn] at out
            exact z.2.mp out
      · exact rows_refl hR (by rcases oi with rfl|rfl <;> decide)
          (by rcases oi with rfl|rfl <;> decide) _
    have Tcov : IsCovering rows T g := ⟨fun s hs t ht => gg s t hs ht, fun s hs t ht => preserving 1 (.inl rfl) s t hs ht,
      fun s hs t ht => preserving 2 (.inr rfl) s t hs ht⟩
    exact ((gt _ Ttop).trans_lt (lhVal_strictMono jq qA)).not_ge (Tforce _ Tcov)

#print axioms wall_witness
#print axioms native_clip_small_coefficient
end LogicUnity.CrossRepo.DotAnswerCoreWall
