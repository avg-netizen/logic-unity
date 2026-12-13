import LogicUnity.CrossRepo.ZetaCaps
import Proofs.N61.AdditiveEpsilonInitial
import Proofs.Dec8.IV6ShortTerminal

/-! Post-triple reach at epsilon fixed points is calibrated by the
trailing exponent of the Veblen-two index, just as post-double reach
is calibrated one level lower by the epsilon index. -/
namespace LogicUnity.CrossRepo.ZetaCaps
open Classical Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8
open scoped Ordinal
private abbrev Ord := Ordinal.{0}

theorem zeta_triple_short_necessary {R : Rows} {A : ℕ → Prop}
    (hR : presents A true R) (h1 : A 1) :
    ∀ l : Ord, ∀ {a : Ord}, 0 < a → l < a → R 1 a (Triple a+l) →
      ∃ i,veblen 2 i=a ∧ (ω : Ord)^l∣i ∧ ((0 : Ord) < l → 0 < i) := by
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro a ha before h
    have root : a ≤ Triple a := le_self_add.trans le_self_add
    have atTriple := rowOne_between hR h1 root le_self_add h
    obtain ⟨i,hI⟩ := epsilon_fixed_in_veblen_two (epsilon_triple_necessary hR h1 ha atTriple)
    have normal := (isNormal_veblen 2).strictMono
    rcases Ordinal.zero_or_succ_or_isSuccLimit l with rfl|⟨q,rfl⟩|limit
    · exact ⟨i,hI,by simp,fun e=>(lt_irrefl _ e).elim⟩
    · have qBelow : q < a := (Order.lt_succ _).trans before
      have step : R 1 a (Order.succ (tripleScale.value a+q)) := by
        simpa only [tripleScale,AddScale.value,Triple,Order.succ_eq_add_one,add_assoc] using h
      have short := rowOne_scale_shortening hR h1 tripleScale qBelow step
      have cofinal (p : Ord) (hp : p < a) :
          ∃ j,p < veblen 2 j ∧ veblen 2 j < a ∧ (ω:Ord)^q∣j := by
        obtain ⟨d,hd,hpD,hqD,reach⟩ := short p hp
        obtain ⟨j,hJ,div,_⟩ := ih q (Order.lt_succ _) (zero_le.trans_lt hpD)
          hqD (by simpa only [tripleScale,AddScale.value,Triple] using reach)
        exact ⟨j,hJ.symm ▸ hpD,hJ.symm ▸ hd,div⟩
      have pos : 0 < i := by
        obtain ⟨j,_,hj,_⟩ := cofinal 0 ha
        exact zero_le.trans_lt (normal.lt_iff_lt.mp (hI.symm ▸ hj))
      have multiples : CofinalMultiples ((ω : Ord)^q) i := by
        intro j hj
        obtain ⟨k,hK,hK',⟨t,e⟩⟩ := cofinal (veblen 2 j) ((normal hj).trans_eq hI)
        exact ⟨t,e ▸ normal.lt_iff_lt.mp hK,e ▸ normal.lt_iff_lt.mp (hI.symm ▸ hK')⟩
      have div := (cofinalMultiples_iff (opow_pos _ omega0_pos) pos).mp multiples
      exact ⟨i,hI,by simpa only [Order.succ_eq_add_one,opow_add,opow_one] using div,fun _=>pos⟩
    · have atEarlier (q : Ord) (hq : q < l) : (ω : Ord)^q∣i ∧ (0 < q → 0 < i) := by
        have reach := rowOne_between hR h1 (root.trans le_self_add)
          ((isNormal_add_right (Triple a)).monotone hq.le) h
        obtain ⟨j,e,d,positive⟩ := ih q hq ha (hq.trans before) reach
        have same : j=i := normal.injective (e.trans hI.symm)
        exact same ▸ ⟨d,positive⟩
      exact ⟨i,hI,(limit_power_dvd limit).mpr (fun q hq _=>(atEarlier q hq).1),
        fun _=>(atEarlier 1 (Ordinal.one_lt_of_isSuccLimit limit)).2 zero_lt_one⟩

theorem zeta_triple_short_sufficient {R : Rows} (hR : presents (· ≤ 1) true R) :
    ∀ (l i : Ord),l < veblen 2 i → veblen 2 i ≤ veblen PureCut 0 →
      (ω : Ord)^l∣i → (0 < l → 0 < i) → R 1 (veblen 2 i) (Triple (veblen 2 i)+l) := by
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro i before band div pos
    let a := veblen 2 i
    have triple : R 1 a (Triple a) := epsilon_triple_sufficient hR (veblenTwo_fixed i) band
    have root : a ≤ Triple a := le_self_add.trans le_self_add
    rcases Ordinal.zero_or_succ_or_isSuccLimit l with rfl|⟨q,rfl⟩|limit
    · simpa only [add_zero] using triple
    · have ipos := pos (zero_le.trans_lt (Order.lt_succ _))
      have below : q < a := (Order.lt_succ q).trans before
      have smallDiv : (ω : Ord)^q∣i := (power_dvd_power (Order.le_succ q)).trans div
      have known := ih q (Order.lt_succ _) i below band smallDiv (fun _=>ipos)
      have mult : CofinalMultiples ((ω : Ord)^q) i :=
        (cofinalMultiples_iff (opow_pos _ omega0_pos) ipos).mpr
          (by simpa only [Order.succ_eq_add_one,opow_add,opow_one] using div)
      have stop : Order.IsSuccLimit i := limit_of_cofinal_above ipos (fun p hp=>by
        obtain ⟨j,hj,hJ⟩ := mult p hp
        exact ⟨_,hJ,hj⟩)
      have liftCof : ∀ p < a, ∃ d < a,p < d ∧ ω^d=d ∧ R 1 d (d*(3:ℕ)+q) := by
        intro p hp
        obtain ⟨j,hJ,covers⟩ := ((isNormal_veblen 2).lt_iff_exists_lt stop).mp (max_lt hp below)
        obtain ⟨r,hR,hRI⟩ := mult j hJ
        let w := (ω : Ord)^q*r
        have wLow : veblen 2 w < a := (isNormal_veblen 2).strictMono hRI
        have floor : max p q < veblen 2 w := covers.trans ((isNormal_veblen 2).strictMono hR)
        refine ⟨_,wLow,(le_max_left _ _).trans_lt floor,veblenTwo_power w,?_⟩
        rw [←triple_mul]
        exact ih q (Order.lt_succ _) w ((le_max_right _ _).trans_lt floor) (wLow.le.trans band)
          ⟨r,rfl⟩ (fun _=>zero_le.trans_lt hR)
      have known' : R 1 a (a*(3:ℕ)+q) := by rwa [←triple_mul]
      have result := epsilon_multiple_tail_successor_of_cofinal hR (by decide)
        (veblenTwo_power i) below known' liftCof
        (no_strict_additive_predecessor_of_epsilon_in_first_band hR le_rfl (veblenTwo_power i) band)
      simpa only [←triple_mul,Order.succ_eq_add_one,add_assoc] using result
    · have i0 := pos limit.bot_lt
      have endAt : Order.IsSuccLimit (Triple a+l) := isSuccLimit_add _ limit
      have gt : a < Triple a+l := root.trans_lt (lt_add_of_pos_right _ limit.bot_lt)
      refine rowOne_right_at_limit hR le_rfl gt
        (fun _ hp=>endAt.isSuccPrelimit.lt_iff_exists_lt.mp hp) (fun d hd cap=>?_ )
      by_cases low : d < Triple a
      · exact rowOne_between hR le_rfl hd low.le triple
      have e := Ordinal.add_sub_cancel_of_le (le_of_not_gt low)
      have before' : d-Triple a < l := (isNormal_add_right _).strictMono.lt_iff_lt.mp (e.symm ▸ cap)
      exact e ▸ ih _ before' i (before'.trans before) band
        ((power_dvd_power before'.le).trans div) (fun _=>i0)

theorem zeta_triple_short_iff {R : Rows} (hR : presents (· ≤ 1) true R)
    (q i : Ord) (before : q < veblen 2 i) (band : veblen 2 i ≤ veblen PureCut 0) :
    R 1 (veblen 2 i) (Triple (veblen 2 i)+q) ↔ (ω : Ord)^q∣i ∧ (0 < q → 0 < i) := by
  refine ⟨?_,fun ⟨h,p⟩=>zeta_triple_short_sufficient hR q i before band h p⟩
  intro hit
  obtain ⟨j,e,div,pos⟩ := zeta_triple_short_necessary hR le_rfl q
    (epsilon_pos (veblenTwo_power i)) before hit
  have same : j=i := (isNormal_veblen 2).strictMono.injective e
  exact same ▸ ⟨div,pos⟩

noncomputable def tripleCap (i : Ord) : Ord :=
  if i=0 then Triple (veblen 2 i) else Triple (veblen 2 i)+trailingPower i

theorem zeta_exact_trailing_cap {R : Rows} (hR : presents (· ≤ 1) true R)
    (i y : Ord) (short : i < veblen 2 i) (band : veblen 2 i ≤ veblen PureCut 0) :
    R 1 (veblen 2 i) y ↔ veblen 2 i ≤ y ∧ y ≤ tripleCap i := by
  rcases eq_or_ne i 0 with rfl|nonzero
  · rw [tripleCap,if_pos rfl]
    exact finite_zeta_cap hR 0 y
  let a := veblen 2 i
  let q := trailingPower i
  have i0 := pos_of_ne_zero nonzero
  have low : q < a := (trailingPower_le i0).trans_lt short
  have limit := epsilon_is_limit (veblenTwo_power i)
  have q1 : Order.succ q < a := limit.isSuccPrelimit.succ_lt low
  have yes := (zeta_triple_short_iff hR q i low band).mpr
    ⟨(powOmega_dvd_trailingPower_iff i0 q).mpr le_rfl,fun _=>i0⟩
  have no : ¬R 1 a (Order.succ (Triple a+q)) := by
    intro hit
    have replace : Order.succ (Triple a+q)=Triple a+Order.succ q := by
      rw [Order.succ_eq_add_one,Order.succ_eq_add_one,add_assoc]
    rw [replace] at hit
    have div := ((zeta_triple_short_iff hR (Order.succ q) i q1 band).mp hit).1
    exact (Order.lt_succ q).not_ge ((powOmega_dvd_trailingPower_iff i0 _).mp div)
  rw [tripleCap,if_neg nonzero]
  constructor
  · intro hit
    refine ⟨presented_row_le hR le_rfl hit,?_⟩
    by_contra! earlier
    exact no (rowOne_between hR le_rfl
      (le_self_add.trans (le_self_add.trans (le_self_add.trans (Order.le_succ _))))
      (Order.succ_le_of_lt earlier) hit)
  exact fun ⟨lo,hi⟩=>rowOne_between hR le_rfl lo hi yes

#print axioms zeta_triple_short_iff
#print axioms zeta_exact_trailing_cap
end LogicUnity.CrossRepo.ZetaCaps
