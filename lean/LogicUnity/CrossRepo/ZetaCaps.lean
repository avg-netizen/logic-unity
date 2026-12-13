import Proofs.N61.EpsilonTriple
import Proofs.N61.EpsilonBandLong

/-! Exact first-row endpoints at successor indices of Veblen two,
and at its first natural limit. The finite multiple copy is uniform
in the number of bands and preserves all positive and negative bits. -/
namespace LogicUnity.CrossRepo.ZetaCaps
open Classical Ordinal OriginalProblems.Patterns Proofs.N61
open scoped Ordinal

private abbrev Ord := Ordinal.{0}

theorem principal_finite_mul {a x : Ord} (a0 : 0<a) (p : IsPrincipal (·+·) a)
    (hx : x<a) (n : ℕ) : x*n<a := by
  induction n with
  | zero => simpa only [Nat.cast_zero,mul_zero] using a0
  | succ n ih =>
    rw [Nat.cast_succ,mul_add,mul_one]
    exact p ih hx

private theorem band_mul_zero (a : Ord) (n : ℕ) : bandVal a (n,0)=a*n := by
  simp [bandVal]

theorem finite_tail_lt_omega {a q : Ord} {n : ℕ} (pos : 0<a) (tail : q<a) :
    a*n+q<a*ω :=
  (bandVal_lt_next (x:=(n,q)) tail).trans
    ((isNormal_mul_right pos).strictMono (natCast_lt_omega0 (n+1)))

theorem epsilon_band_row_finite_tail {R : Rows} (hR : presents (·≤1) true R)
    {a q x y : Ord} {n : ℕ} (tail : q<a) (reach : R 1 a (a*n+q))
    (hx : a≤x) (hy : a≤y) (xcap : x≤a*n+q) (ycap : y≤a*n+q) :
    R 1 x y ↔ x=y ∨ x=a := by
  constructor
  · intro h
    by_cases eq : x=y
    · exact .inl eq
    apply Or.inr
    by_contra ne
    have lt : a<x := lt_of_le_of_ne hx (fun e=>ne e.symm)
    have principal := rowOne_strict_principal hR le_rfl (lt_of_le_of_ne (presented_row_le hR le_rfl h) eq) h
    exact (principal (principal_finite_mul (pos_of_gt lt) principal lt n) (tail.trans lt)).not_ge xcap
  rintro (rfl|rfl)
  · exact row_reflexive hR Nat.one_pos le_rfl _
  exact rowOne_between hR le_rfl hy ycap reach

theorem epsilon_multiple_tail_successor_of_cofinal {R : Rows} (hR : presents (· ≤ 1) true R)
    {a q : Ord} {n : ℕ} (hn : 1≤n) (ha : ω^a=a) (hq : q<a) (hRold : R 1 a (a*n+q))
    (hC : ∀ p<a, ∃ d<a, p<d ∧ ω^d=d ∧ R 1 d (d*n+q))
    (hNo : ∀ x<a, ¬ R 1 x a) :
    R 1 a (Order.succ (a*n+q)) := by
  have ha0 := epsilon_pos ha
  have haP : IsPrincipal (· + ·) a := ha ▸ isPrincipal_add_omega0_opow _
  have hnO : (1:Ord)≤(n:Ord) := by exact_mod_cast hn
  have root : a≤a*n := by simpa only [mul_one] using mul_le_mul_right hnO a
  refine (rowOne_iff_finiteCopy hR le_rfl _ _).mpr ⟨root.trans (le_self_add.trans (Order.le_succ _)),?_⟩
  intro F hF
  have hX (x : Ord) (hx : x∈F) : x≤a*n+q := Order.lt_succ_iff.mp (hF x hx)
  have hUV (x : Ord) (hx : x∈F) : x<a*ω := (hX x hx).trans_lt (finite_tail_lt_omega ha0 hq)
  have hTail (x : Ord) (hx : x∈F) : (bandCoord a x).2<a := (bandCoord_spec_under_mul ha0 (hUV x hx)).2
  have hVal (x : Ord) (hx : x∈F) : bandVal a (bandCoord a x)=x := (bandCoord_spec_under_mul ha0 (hUV x hx)).1
  have cut (x : Ord) : ∃ t<a, x<a → x≤t ∧ ¬ R 1 x t := by
    by_cases hx : x<a
    · obtain ⟨t,ht,hLo,hR₁⟩ : ∃ t<a, x≤t ∧ ¬R 1 x t := by
        by_contra! h
        exact hNo x hx (rowOne_right_at_limit hR le_rfl hx
          (fun p hp => by obtain ⟨d,hd,hpd,_,_⟩ := hC p hp; exact ⟨d,hd,hpd⟩)
          (fun d hD hd => h d hd hD))
      exact ⟨t,ht,fun _ => ⟨hLo,hR₁⟩⟩
    · exact ⟨0,ha0,fun H => False.elim (hx H)⟩
  choose t ht hT using cut
  let m := max q (F.sup (fun x => max ((bandCoord a x).2) (t x)))
  have hm : m<a := max_lt hq ((Finset.sup_lt_iff ha0).mpr (fun x hx => max_lt (hTail x hx) (ht x)))
  obtain ⟨d,hd,hMD,hE,hReach⟩ := hC m hm
  have hqd : q<d := (le_max_left _ _).trans_lt hMD
  have hd0 := epsilon_pos hE
  have hdP : IsPrincipal (· + ·) d := hE ▸ isPrincipal_add_omega0_opow _
  let h (x : Ord) := bandVal d (bandCoord a x)
  have hTd (x : Ord) (hx : x∈F) : (bandCoord a x).2<d :=
    (le_max_left _ _).trans_lt ((Finset.le_sup (f := fun x => max ((bandCoord a x).2) (t x)) hx).trans_lt ((le_max_right _ _).trans_lt hMD))
  have htd (x : Ord) (hx : x∈F) : t x<d :=
    (le_max_right _ _).trans_lt ((Finset.le_sup (f := fun x => max ((bandCoord a x).2) (t x)) hx).trans_lt ((le_max_right _ _).trans_lt hMD))
  have hLe (x : Ord) (hx : x∈F) (y : Ord) (hy : y∈F) : x≤y ↔ h x≤h y := by
    have H := band_change_le (hTail x hx) (hTail y hy) (hTd x hx) (hTd y hy)
    rwa [hVal x hx,hVal y hy] at H
  have hBound (x : Ord) (hx : x∈F) : h x≤d*n+q := by
    have H := band_change_le (y := (n,q)) (hTail x hx) hq (hTd x hx) hqd
    rw [hVal x hx] at H
    exact H.mp (hX x hx)
  have hNew (x : Ord) (hx : x∈F) : a≤x ↔ d≤h x := by
    have H := band_change_le (x := (1,0)) ha0 (hTail x hx) hd0 (hTd x hx)
    rwa [hVal x hx,band_val_one,band_val_one] at H
  have hRoot (x : Ord) (hx : x∈F) : x=a ↔ h x=d := by
    have Ha := bandVal_eq_iff (y := (1,0)) (hTail x hx) ha0
    have Hd := bandVal_eq_iff (y := (1,0)) (hTd x hx) hd0
    rw [hVal x hx,band_val_one] at Ha
    rw [band_val_one] at Hd
    exact Ha.trans Hd.symm
  have hFix (x : Ord) (hx : x<a) : h x=x := by
    rw [show h x=bandVal d (bandCoord a x) from rfl,bandCoord_old ha0 hx]
    simp [bandVal]
  refine ⟨h,(fun x hx => (hBound x hx).trans_lt (haP (principal_finite_mul ha0 haP hd n) hq)),fun x _ hx => hFix x hx,hLe,?_,?_⟩
  · intro k hk x hx y hy
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl|rfl
    · exact (hR.1 _ _).trans ((hLe x hx y hy).trans (hR.1 _ _).symm)
    · by_cases hXA : x<a <;> by_cases hYA : y<a
      · rw [hFix x hXA,hFix y hYA]
      · have hY := le_of_not_gt hYA
        have hHY := (hNew y hy).mp hY
        rw [hFix x hXA]
        exact iff_of_false (fun H => hNo x hXA (rowOne_between hR le_rfl hXA.le hY H))
          (fun H => (hT x hXA).2 (rowOne_between hR le_rfl (hT x hXA).1 ((htd x hx).le.trans hHY) H))
      · have hX := le_of_not_gt hXA
        have hHX := (hNew x hx).mp hX
        rw [hFix y hYA]
        have hYd : y<d := by rw [← hFix y hYA]; exact lt_of_not_ge (fun H => hYA.not_ge ((hNew y hy).mpr H))
        exact iff_of_false (fun H => (hYA.trans_le hX).not_ge (presented_row_le hR le_rfl H))
          (fun H => (hYd.trans_le hHX).not_ge (presented_row_le hR le_rfl H))
      · have hXX := le_of_not_gt hXA
        have hYY := le_of_not_gt hYA
        rw [epsilon_band_row_finite_tail hR hq hRold hXX hYY (hX x hx) (hX y hy),
          epsilon_band_row_finite_tail hR hqd hReach ((hNew x hx).mp hXX) ((hNew y hy).mp hYY)
            (hBound x hx) (hBound y hy)]
        exact or_congr (by rw [le_antisymm_iff,le_antisymm_iff,hLe x hx y hy,hLe y hy x hx]) (hRoot x hx)
  · intro _ x hx y hy z hz
    have H := band_change_add haP hdP (hTail x hx) (hTail y hy) (hTail z hz) (hTd x hx) (hTd y hy) (hTd z hz)
    rwa [hVal x hx,hVal y hy,hVal z hz] at H


theorem epsilon_multiple_successor_of_cofinal {R : Rows} (hR : presents (·≤1) true R)
    {a : Ord} {n : ℕ} (hn : 1≤n) (ha : ω^a=a) (hRold : R 1 a (a*n))
    (hC : ∀ p<a,∃ d<a,p<d ∧ ω^d=d ∧ R 1 d (d*n))
    (hNo : ∀ x<a,¬R 1 x a) : R 1 a (Order.succ (a*n)) := by
  have guarded (p : Ord) (hp : p<a) : ∃ d<a,p<d ∧ ω^d=d ∧ R 1 d (d*n+0) := by
    simpa only [add_zero] using hC p hp
  simpa only [add_zero] using epsilon_multiple_tail_successor_of_cofinal hR hn ha
    (q:=0) (epsilon_pos ha) (by simpa only [add_zero] using hRold) guarded hNo

def tripleScale : AddScale := .sum (.sum .base .base) .base

theorem triple_mul (a : Ord) : Triple a=a*(3:ℕ) := by
  change a+a+a=a*(3:ℕ)
  rw [show (3:ℕ)=2+1 by decide,Nat.cast_add,Nat.cast_one,mul_add,mul_one,show ((2:ℕ):Ord)=2 by exact_mod_cast rfl,Ordinal.mul_two]

theorem veblenTwo_fixed (i : Ord) : ε_ (veblen 2 i)=veblen 2 i :=
  veblen_veblen_of_lt (o₁:=1) (o₂:=2) (by simp) i

theorem veblenTwo_power (i : Ord) : ω^(veblen 2 i)=veblen 2 i :=
  veblenTwo_fixed i ▸ omega0_opow_epsilon (veblen 2 i)

theorem veblenTwo_below_pure {i : Ord} (hi : i<veblen PureCut 0) :
    veblen 2 i < veblen PureCut 0 := by
  let c := veblen PureCut 0
  have below : (2:Ord)<PureCut := (natCast_lt_omega0 2).trans_le (right_le_opow _ one_lt_omega0)
  have e : veblen 2 c=c := veblen_veblen_of_lt below 0
  exact ((isNormal_veblen 2).strictMono hi).trans_eq e

theorem successor_zeta_triple_next_unreached {R : Rows} {A : ℕ→Prop}
    (hR : presents A true R) (h1 : A 1) (i : Ord) :
    ¬R 1 (veblen 2 (i+1)) (Order.succ (Triple (veblen 2 (i+1)))) := by
  let a := veblen 2 (i+1)
  have last : veblen 2 i<a := (isNormal_veblen 2).strictMono (by
    rw [←Order.succ_eq_add_one];exact Order.lt_succ _)
  intro hit
  have step : R 1 a (Order.succ (tripleScale.value a+0)) := by
    simpa only [tripleScale,AddScale.value,add_zero] using hit
  obtain ⟨d,less,after,dpos,r⟩ := rowOne_scale_shortening hR h1 tripleScale
    (epsilon_pos (veblenTwo_power (i+1))) step _ last
  obtain ⟨j,e⟩ := epsilon_fixed_in_veblen_two
    (epsilon_triple_necessary hR h1 dpos (by simpa only [tripleScale,AddScale.value,add_zero] using r))
  rw [←e] at after less
  have p := (isNormal_veblen 2).strictMono.lt_iff_lt.mp after
  have q := (isNormal_veblen 2).strictMono.lt_iff_lt.mp less
  exact q.not_ge (by rw [←Order.succ_eq_add_one];exact Order.succ_le_of_lt p)

theorem finite_zeta_cap {R : Rows} (hR : presents (·≤1) true R) (n : ℕ) (y : Ord) :
    R 1 (veblen 2 n) y ↔ veblen 2 n≤y ∧ y≤Triple (veblen 2 n) := by
  let a : Ord := veblen 2 n
  have h := veblenTwo_fixed n
  have hi : (n:Ord)<veblen PureCut 0 :=
    (natCast_lt_omega0 n).trans (omega0_lt_epsilon 0 |>.trans_le
      (veblen_left_monotone 0 (one_lt_omega0.le.trans (right_le_opow _ one_lt_omega0))))
  have good : R 1 a (Triple a) := epsilon_triple_sufficient hR h (veblenTwo_below_pure hi).le
  have no : ¬R 1 a (Order.succ (Triple a)) := by
    cases n with
    | zero => exact zeta_triple_next_unreached hR le_rfl
    | succ n =>
      rw [show a=veblen 2 ((n:Ord)+1) by unfold a;rw [Nat.cast_succ]]
      exact successor_zeta_triple_next_unreached hR le_rfl n
  constructor
  · intro hit
    have low := presented_row_le hR le_rfl hit
    refine ⟨low,?_⟩
    by_contra! over
    exact no (rowOne_between hR le_rfl
      (le_self_add.trans (le_self_add.trans (Order.le_succ _))) (Order.succ_le_of_lt over) hit)
  exact fun ⟨lo,hi⟩=>rowOne_between hR le_rfl lo hi good

noncomputable def ZetaOmega : Ord := veblen 2 ω

theorem zetaOmega_triple_succ {R : Rows} (hR : presents (·≤1) true R) :
    R 1 ZetaOmega (Order.succ (Triple ZetaOmega)) := by
  have hi : ω<veblen PureCut 0 :=
    (omega0_lt_epsilon 0).trans_le
      (veblen_left_monotone 0 (one_lt_omega0.le.trans (right_le_opow _ one_lt_omega0)))
  have root := veblenTwo_fixed ω
  have good := epsilon_triple_sufficient hR root (veblenTwo_below_pure hi).le
  rw [triple_mul] at good ⊢
  apply epsilon_multiple_successor_of_cofinal hR (by decide) (veblenTwo_power ω) good
  · intro p hp
    obtain ⟨i,iLow,h⟩ := ((isNormal_veblen 2).lt_iff_exists_lt isSuccLimit_omega0).mp hp
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp iLow
    refine ⟨veblen 2 n,(isNormal_veblen 2).strictMono (natCast_lt_omega0 n),h,veblenTwo_power n,?_⟩
    rw [←triple_mul]
    exact (finite_zeta_cap hR n _).mpr ⟨le_self_add.trans le_self_add,le_rfl⟩
  intro x low yes
  obtain ⟨i,e⟩ := rowOne_to_epsilon_veblen_power hR le_rfl low (veblenTwo_power ω) yes
  exact low.not_ge ((veblenTwo_below_pure hi).le.trans (((isNormal_veblen PureCut).monotone (zero_le : (0:Ord) ≤ i)).trans_eq e))

theorem zetaOmega_exact_cap {R : Rows} (hR : presents (·≤1) true R) (y : Ord) :
    R 1 ZetaOmega y ↔ ZetaOmega≤y ∧ y≤Order.succ (Triple ZetaOmega) := by
  have good := zetaOmega_triple_succ hR
  have n : ¬R 1 ZetaOmega (Order.succ (Order.succ (Triple ZetaOmega))) := by
    intro hit
    have p : (1:Ord)<ZetaOmega :=
      one_lt_omega0.trans ((omega0_lt_epsilon _).trans_eq (veblenTwo_fixed ω))
    have sh : R 1 ZetaOmega (Order.succ (tripleScale.value ZetaOmega+1)) := by
      simpa only [tripleScale,AddScale.value,Order.succ_eq_add_one] using hit
    obtain ⟨d,lt,_,pos,h⟩ := rowOne_scale_shortening hR le_rfl tripleScale p sh 0 (epsilon_pos (veblenTwo_power ω))
    have h1 : R 1 d (Order.succ (Triple d)) := by
      simpa only [tripleScale,AddScale.value,Order.succ_eq_add_one] using h
    have elig : (ε_ d)=d := epsilon_triple_necessary hR le_rfl (zero_lt_one.trans pos)
      (rowOne_between hR le_rfl (le_self_add.trans le_self_add) (Order.le_succ _) h1)
    obtain ⟨j,e⟩ := epsilon_fixed_in_veblen_two elig
    have bound : j<ω := (isNormal_veblen 2).strictMono.lt_iff_lt.mp (e.symm ▸ lt)
    obtain ⟨n,rfl⟩ := Ordinal.lt_omega0.mp bound
    rw [←e] at h1
    exact (Order.lt_succ _).not_ge ((finite_zeta_cap hR n _).mp h1).2
  constructor
  · intro hit
    refine ⟨presented_row_le hR le_rfl hit,?_⟩
    by_contra! over
    exact n (rowOne_between hR le_rfl
      (le_self_add.trans (le_self_add.trans ((Order.le_succ _).trans (Order.le_succ _))))
      (Order.succ_le_of_lt over) hit)
  exact fun ⟨lo,hi⟩=>rowOne_between hR le_rfl lo hi good

#print axioms finite_zeta_cap
#print axioms zetaOmega_exact_cap
end LogicUnity.CrossRepo.ZetaCaps
