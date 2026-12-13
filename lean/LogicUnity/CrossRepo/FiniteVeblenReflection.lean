import LogicUnity.CrossRepo.ZetaTransfiniteCaps
import Proofs.N61.EpsilonTransfiniteReach

/-! Uniform finite Veblen thresholds for signed row one.
One finite level consumes one additional copy of the carrier.
The tail after the last exact copy reads the trailing power of
the corresponding Veblen index. -/
namespace LogicUnity.CrossRepo.FiniteVeblenReflection
open Classical Ordinal OriginalProblems.Patterns Proofs.N61 Proofs.Dec8 LogicUnity.CrossRepo.ZetaCaps
open scoped Ordinal
private abbrev O := Ordinal.{0}

noncomputable def family (n : ℕ) (i : O) : O := veblen ((n:O)+1) i

def scale : ℕ→AddScale
  | 0=>.sum .base .base
  | n+1=>.sum (scale n) .base

theorem scale_value (n : ℕ) (a : O) : (scale n).value a=a*((n+2:ℕ):O) := by
  induction n with
  | zero =>
    change a+a=a*(2:O)
    change a+a=a*(2:O)
    rw [show (2:O)=1+1 by exact_mod_cast (by decide : (2:ℕ)=1+1),mul_add,mul_one]
  | succ n ih =>
    have e : n+1+2=(n+2)+1 := by omega
    change (scale n).value a+a=a*((n+1+2:ℕ):O)
    have eO : ((n+1+2:ℕ):O)=((n+2:ℕ):O)+1 := by rw [e];exact Nat.cast_succ _
    rw [ih,eO,mul_add,mul_one]

theorem scale_ge (n : ℕ) (a : O) : a≤(scale n).value a := by
  cases n with
  | zero => exact le_self_add
  | succ n => exact le_add_self

theorem family_succ (n : ℕ) (i : O) : family (n+1) i=veblen (((n:O)+1)+1) i := by
  rw [family,Nat.cast_succ]

theorem family_normal (n : ℕ) : Order.IsNormal (family n) := isNormal_veblen _

theorem family_power (n : ℕ) (i : O) : (ω:O)^family n i=family n i := by
  unfold family
  rw [←veblen_zero_apply]
  apply veblen_veblen_of_lt
  simpa only [Order.succ_eq_add_one] using (Order.lt_succ_of_le (show (0:O)≤n from zero_le))

def Threshold (R : Rows) (n : ℕ) : Prop :=
  ∀ a : O, 0<a → a≤veblen PureCut 0 →
    (R 1 a ((scale n).value a) ↔ ∃ i : O,family n i=a)

theorem level_short_necessary {R : Rows} {n : ℕ}
    (hR : presents (·≤1) true R) (base : Threshold R n) :
    ∀ l : O, ∀ {a : O}, 0<a → a≤veblen PureCut 0 → l<a → R 1 a ((scale n).value a+l) →
      ∃ i,family n i=a ∧ (ω : Ord)^l∣i ∧ ((0 : Ord) < l → 0 < i) := by
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro a ha band before h
    have root := scale_ge n a
    have atBase := rowOne_between hR le_rfl root le_self_add h
    obtain ⟨i,hI⟩ := (base a ha band).mp atBase
    have normal := (family_normal n).strictMono
    rcases Ordinal.zero_or_succ_or_isSuccLimit l with rfl|⟨q,rfl⟩|limit
    · exact ⟨i,hI,by simp,fun e=>(lt_irrefl _ e).elim⟩
    · have qBelow : q < a := (Order.lt_succ _).trans before
      have step : R 1 a (Order.succ ((scale n).value a+q)) := by
        simpa only [Order.succ_eq_add_one,add_assoc] using h
      have short := rowOne_scale_shortening hR le_rfl (scale n) qBelow step
      have cofinal (p : Ord) (hp : p < a) :
          ∃ j,p < family n j ∧ family n j < a ∧ (ω:Ord)^q∣j := by
        obtain ⟨d,hd,hpD,hqD,reach⟩ := short p hp
        obtain ⟨j,hJ,div,_⟩ := ih q (Order.lt_succ _) (zero_le.trans_lt hpD)
          (hd.le.trans band) hqD reach
        exact ⟨j,hJ.symm ▸ hpD,hJ.symm ▸ hd,div⟩
      have pos : 0 < i := by
        obtain ⟨j,_,hj,_⟩ := cofinal 0 ha
        exact zero_le.trans_lt (normal.lt_iff_lt.mp (hI.symm ▸ hj))
      have multiples : CofinalMultiples ((ω : Ord)^q) i := by
        intro j hj
        obtain ⟨k,hK,hK',⟨t,e⟩⟩ := cofinal (family n j) ((normal hj).trans_eq hI)
        exact ⟨t,e ▸ normal.lt_iff_lt.mp hK,e ▸ normal.lt_iff_lt.mp (hI.symm ▸ hK')⟩
      have div := (cofinalMultiples_iff (opow_pos _ omega0_pos) pos).mp multiples
      exact ⟨i,hI,by simpa only [Order.succ_eq_add_one,opow_add,opow_one] using div,fun _=>pos⟩
    · have atEarlier (q : Ord) (hq : q < l) : (ω : Ord)^q∣i ∧ (0 < q → 0 < i) := by
        have reach := rowOne_between hR le_rfl (root.trans le_self_add)
          ((isNormal_add_right ((scale n).value a)).monotone hq.le) h
        obtain ⟨j,e,d,positive⟩ := ih q hq ha band (hq.trans before) reach
        have same : j=i := normal.injective (e.trans hI.symm)
        exact same ▸ ⟨d,positive⟩
      exact ⟨i,hI,(limit_power_dvd limit).mpr (fun q hq _=>(atEarlier q hq).1),
        fun _=>(atEarlier 1 (Ordinal.one_lt_of_isSuccLimit limit)).2 zero_lt_one⟩

theorem level_short_sufficient {R : Rows} {n : ℕ} (hR : presents (·≤1) true R) (base : Threshold R n) :
    ∀ (l i : Ord),l < family n i → family n i ≤ veblen PureCut 0 →
      (ω : Ord)^l∣i → (0 < l → 0 < i) → R 1 (family n i) ((scale n).value (family n i)+l) := by
  intro l
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    intro i before band div pos
    let a := family n i
    have good : R 1 a ((scale n).value a) := (base a veblen_pos band).mpr ⟨i,rfl⟩
    have root := scale_ge n a
    rcases Ordinal.zero_or_succ_or_isSuccLimit l with rfl|⟨q,rfl⟩|limit
    · simpa only [add_zero] using good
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
      have liftCof : ∀ p < a, ∃ d < a,p < d ∧ ω^d=d ∧ R 1 d (d*((n+2:ℕ):O)+q) := by
        intro p hp
        obtain ⟨j,hJ,covers⟩ := ((family_normal n).lt_iff_exists_lt stop).mp (max_lt hp below)
        obtain ⟨r,hR,hRI⟩ := mult j hJ
        let w := (ω : Ord)^q*r
        have wLow : family n w < a := (family_normal n).strictMono hRI
        have floor : max p q < family n w := covers.trans ((family_normal n).strictMono hR)
        refine ⟨_,wLow,(le_max_left _ _).trans_lt floor,family_power n w,?_⟩
        rw [←scale_value]
        exact ih q (Order.lt_succ _) w ((le_max_right _ _).trans_lt floor) (wLow.le.trans band)
          ⟨r,rfl⟩ (fun _=>zero_le.trans_lt hR)
      have known' : R 1 a (a*((n+2:ℕ):O)+q) := by rwa [←scale_value]
      have result := epsilon_multiple_tail_successor_of_cofinal hR (by omega : 1≤n+2)
        (family_power n i) below known' liftCof
        (no_strict_additive_predecessor_of_epsilon_in_first_band hR le_rfl (family_power n i) band)
      simpa only [←scale_value,Order.succ_eq_add_one,add_assoc] using result
    · have i0 := pos limit.bot_lt
      have endAt : Order.IsSuccLimit ((scale n).value a+l) := isSuccLimit_add _ limit
      have gt : a < (scale n).value a+l := root.trans_lt (lt_add_of_pos_right _ limit.bot_lt)
      refine rowOne_right_at_limit hR le_rfl gt
        (fun _ hp=>endAt.isSuccPrelimit.lt_iff_exists_lt.mp hp) (fun d hd cap=>?_ )
      by_cases low : d < (scale n).value a
      · exact rowOne_between hR le_rfl hd low.le good
      have e := Ordinal.add_sub_cancel_of_le (le_of_not_gt low)
      have before' : d-(scale n).value a < l := (isNormal_add_right _).strictMono.lt_iff_lt.mp (e.symm ▸ cap)
      exact e ▸ ih _ before' i (before'.trans before) band
        ((power_dvd_power before'.le).trans div) (fun _=>i0)

theorem level_short_iff {R : Rows} {n : ℕ} (hR : presents (·≤1) true R) (base : Threshold R n)
    (q i : Ord) (before : q < family n i) (band : family n i ≤ veblen PureCut 0) :
    R 1 (family n i) ((scale n).value (family n i)+q) ↔ (ω : Ord)^q∣i ∧ (0 < q → 0 < i) := by
  refine ⟨?_,fun ⟨h,p⟩=>level_short_sufficient hR base q i before band h p⟩
  intro hit
  obtain ⟨j,e,div,pos⟩ := level_short_necessary hR base q
    (epsilon_pos (family_power n i)) band before hit
  have same : j=i := (family_normal n).strictMono.injective e
  exact same ▸ ⟨div,pos⟩


theorem threshold_zero {R : Rows} (hR : presents (·≤1) true R) : Threshold R 0 := by
  intro a pos _
  change R 1 a (a+a) ↔ ∃ i : O, family 0 i=a
  rw [rowOne_double_iff hR pos]
  constructor
  · intro e
    obtain ⟨i,h⟩ := epsilon_in_range e
    exact ⟨i,by simpa [family] using h⟩
  rintro ⟨i,rfl⟩
  exact family_power 0 i

theorem family_fixed_iff (n : ℕ) (a : O) :
    (∃ i : O,family (n+1) i=a) ↔ family n a=a := by
  have eq : family (n+1)=deriv (family n) := by
    funext i
    rw [family_succ,veblen_add_one]
    rfl
  rw [eq]
  exact mem_range_deriv (family_normal n)

private theorem power_dvd_of_epsilon {a q : O} (fix : (ω:O)^a=a) (lo : q≤a) :
    (ω:O)^q∣a := by
  refine ⟨(ω:O)^(a-q),?_⟩
  rw [←opow_add,Ordinal.add_sub_cancel_of_le lo,fix]

/-- Crossing the next full copy forces a fixed point of the
previous enumerator; that is exactly the next Veblen level. -/
theorem threshold_succ {R : Rows} {n : ℕ} (hR : presents (·≤1) true R)
    (base : Threshold R n) : Threshold R (n+1) := by
  intro a pos band
  have root := scale_ge n a
  change R 1 a ((scale n).value a+a) ↔ ∃ i : O,family (n+1) i=a
  rw [family_fixed_iff]
  constructor
  · intro hit
    have init := rowOne_between hR le_rfl root le_self_add hit
    obtain ⟨i,e⟩ := (base a pos band).mp init
    have we : i≤a := e ▸ right_le_veblen ((n:O)+1) i
    by_contra notfix
    have neq : i≠a := fun eq=>notfix (eq ▸ e)
    have lo : i<a := lt_of_le_of_ne we neq
    have eps : (ω:O)^a=a := e ▸ family_power n i
    have q : Order.succ i<a := (epsilon_is_limit eps).isSuccPrelimit.succ_lt lo
    have cut := rowOne_between hR le_rfl (root.trans le_self_add)
      ((isNormal_add_right ((scale n).value a)).monotone q.le) hit
    have chk := (level_short_iff hR base (Order.succ i) i (e.symm ▸ q) (e.symm ▸ band)).mp
      (e.symm ▸ cut)
    have ipos := chk.2 (zero_le.trans_lt (Order.lt_succ _))
    exact (Order.lt_succ i).not_ge
      (((powOmega_dvd_trailingPower_iff ipos (Order.succ i)).mp chk.1).trans (trailingPower_le ipos))
  intro fixed
  have eps := fixed ▸ family_power n a
  have limit := epsilon_is_limit eps
  have endAt : Order.IsSuccLimit ((scale n).value a+a) := isSuccLimit_add _ limit
  have later : a<(scale n).value a+a := root.trans_lt (lt_add_of_pos_right _ pos)
  refine rowOne_right_at_limit hR le_rfl later
    (fun _ hp=>endAt.isSuccPrelimit.lt_iff_exists_lt.mp hp) (fun d low up=>?_ )
  by_cases small : d<(scale n).value a
  · exact rowOne_between hR le_rfl low small.le ((base a pos band).mpr ⟨a,fixed⟩)
  have eq := Ordinal.add_sub_cancel_of_le (le_of_not_gt small)
  have q : d-(scale n).value a<a := (isNormal_add_right ((scale n).value a)).strictMono.lt_iff_lt.mp
    (eq.symm ▸ up)
  have gets := (level_short_iff hR base (d-(scale n).value a) a (fixed.symm ▸ q)
    (fixed.symm ▸ band)).mpr ⟨power_dvd_of_epsilon eps q.le,fun _=>pos⟩
  rw [fixed,eq] at gets
  exact gets

theorem threshold_all {R : Rows} (hR : presents (·≤1) true R) (n : ℕ) : Threshold R n := by
  induction n with
  | zero => exact threshold_zero hR
  | succ n ih => exact threshold_succ hR ih

theorem finite_level_coefficient_iff {R : Rows} (hR : presents (·≤1) true R)
    (n : ℕ) (a : O) (pos : 0<a) (band : a≤veblen PureCut 0) :
    R 1 a (a*((n+2:ℕ):O)) ↔ ∃ i : O,family n i=a := by
  rw [←scale_value]
  exact threshold_all hR n a pos band

theorem finite_level_short_iff {R : Rows} (hR : presents (·≤1) true R)
    (n : ℕ) (q i : O) (small : q<family n i) (band : family n i≤veblen PureCut 0) :
    R 1 (family n i) (family n i*((n+2:ℕ):O)+q) ↔ (ω:O)^q∣i ∧ (0<q→0 < i) := by
  rw [←scale_value]
  exact level_short_iff hR (threshold_all hR n) q i small band

noncomputable def finiteCap (n : ℕ) (i : O) : O :=
  family n i*((n+2:ℕ):O)+(if i=0 then 0 else trailingPower i)

/-- When the Veblen index is strictly smaller than the
carrier, this is the entire global row-one cap, not only a
classification of selected finite offsets. -/
theorem finite_exact_cap {R : Rows} (hR : presents (·≤1) true R)
    (n : ℕ) (i y : O) (short : i<family n i) (band : family n i≤veblen PureCut 0) :
    R 1 (family n i) y ↔ family n i≤y ∧ y≤finiteCap n i := by
  let a := family n i
  let q : O := if i=0 then 0 else trailingPower i
  have eps := family_power n i
  have a0 := epsilon_pos eps
  have limit := epsilon_is_limit eps
  have qLt : q<a := by
    unfold q
    split
    · exact a0
    · rename_i no
      exact (trailingPower_le (pos_of_ne_zero no)).trans_lt short
  have q1 := limit.isSuccPrelimit.succ_lt qLt
  have yes : R 1 a (finiteCap n i) := (finite_level_short_iff hR n q i qLt band).mpr (by
    unfold q
    split
    · rename_i e
      subst i
      simp
    · rename_i e
      have p := pos_of_ne_zero e
      exact ⟨(powOmega_dvd_trailingPower_iff p _).mpr le_rfl,fun _=>p⟩)
  have no : ¬R 1 a (Order.succ (finiteCap n i)) := by
    intro hit
    have h : Order.succ (finiteCap n i)=a*((n+2:ℕ):O)+Order.succ q := by
      unfold finiteCap a q
      rw [Order.succ_eq_add_one,Order.succ_eq_add_one,add_assoc]
    rw [h] at hit
    have div := (finite_level_short_iff hR n (Order.succ q) i q1 band).mp hit
    have p := div.2 (zero_le.trans_lt (Order.lt_succ q))
    have e : q=trailingPower i := if_neg p.ne'
    have lim := (powOmega_dvd_trailingPower_iff p (Order.succ q)).mp div.1
    rw [←e] at lim
    exact (Order.lt_succ q).not_ge lim
  have root : a≤finiteCap n i := by
    unfold finiteCap
    rw [←scale_value]
    exact (scale_ge n a).trans le_self_add
  constructor
  · intro hit
    refine ⟨presented_row_le hR le_rfl hit,?_⟩
    by_contra! beyond
    exact no (rowOne_between hR le_rfl (root.trans (Order.le_succ _)) (Order.succ_le_of_lt beyond) hit)
  exact fun ⟨lo,hi⟩=>rowOne_between hR le_rfl lo hi yes

private theorem omega_level_range (a : O) :
    (∃ i : O,veblen ω i=a) ↔ ∀ n : ℕ, ∃ i : O,family n i=a := by
  constructor
  · rintro ⟨i,rfl⟩ n
    apply (mem_range_veblen (show (n:O)+1≠0 by
      exact (Order.lt_succ_of_le (show (0:O)≤n from zero_le)).ne')).mpr
    intro b hb
    have small : (n:O)+1<ω := by rw [←Nat.cast_succ];exact natCast_lt_omega0 _
    exact veblen_veblen_of_lt (hb.trans small) i
  · intro all
    apply (mem_range_veblen omega0_ne_zero).mpr
    intro b low
    obtain ⟨j,rfl⟩ := lt_omega0.mp low
    cases j with
    | zero =>
      obtain ⟨i,h⟩ := all 0
      rw [Nat.cast_zero,←h,veblen_zero_apply]
      exact family_power 0 i
    | succ j =>
      rw [Nat.cast_succ]
      exact (family_fixed_iff j a).mp (all (j+1))

/-- The first limit of the full-copy hierarchy is exact:
reaching a times omega characterizes the omega-th Veblen
range in this band. -/
theorem omega_level_coefficient_iff {R : Rows} (hR : presents (·≤1) true R)
    (a : O) (pos : 0<a) (band : a≤veblen PureCut 0) :
    R 1 a (a*ω) ↔ ∃ i : O,veblen ω i=a := by
  rw [omega_level_range]
  have norm := isNormal_mul_right pos
  have low (n : ℕ) : a≤a*((n+2:ℕ):O) := by
    rw [←scale_value]
    exact scale_ge n a
  constructor
  · intro hit n
    exact (finite_level_coefficient_iff hR n a pos band).mp
      (rowOne_between hR le_rfl (low n) (norm.monotone (natCast_lt_omega0 (n+2)).le) hit)
  · intro all
    have gt : a<a*ω := by
      simpa only [mul_one] using norm.strictMono one_lt_omega0
    have endAt := isSuccLimit_mul_right pos isSuccLimit_omega0
    refine rowOne_right_at_limit hR le_rfl gt
      (fun _ h=>endAt.isSuccPrelimit.lt_iff_exists_lt.mp h) (fun d hd cap=>?_ )
    obtain ⟨j,small,covers⟩ := (norm.lt_iff_exists_lt isSuccLimit_omega0).mp cap
    obtain ⟨k,rfl⟩ := lt_omega0.mp small
    have b : (k:O)≤((k+2:ℕ):O) := by exact_mod_cast (show k≤k+2 by omega)
    exact rowOne_between hR le_rfl hd (covers.le.trans (norm.monotone b))
      ((finite_level_coefficient_iff hR k a pos band).mpr (all k))

#print axioms finite_level_coefficient_iff
#print axioms finite_level_short_iff
#print axioms finite_exact_cap
#print axioms omega_level_coefficient_iff
end LogicUnity.CrossRepo.FiniteVeblenReflection
