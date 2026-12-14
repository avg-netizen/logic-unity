import LogicUnity.CrossRepo.DepthHierarchy
import LogicUnity.CrossRepo.PowerContextCarry
import LogicUnity.CrossRepo.OriginalAllFiniteNested
import LogicUnity.CrossRepo.BranchThreshold

/-! The row-one carry at every ordinal depth, conditional on the depth-zero
carry (note A-R972).

`PowerContext.carry` proves, for finite `n`, that adding `a^(n+2)` on top of
a context is tested by `Sd n` over the base that tests the context. Its
induction on `n` uses the context only through the case `n = 0` and through
closure under extension. Here that induction is run over all ordinals with
the hierarchy `D` of `DepthHierarchy`:

* at a successor depth the coefficient chart is the one of
  `OrdinalCoefficientChart` over the good pair `(D i, E i)` when `i` is not a
  limit, and a chart with range tests (`rangeChart`) when `i` is a limit;
* at a limit depth the statement follows by continuity.

`Contexts R` packages what is assumed: a class of contexts closed under
extension, with the depth-zero carry as the field `base`. This file does
not construct such a class; `TransfiniteContexts.contexts` does (note
A-R973), which makes the theorems below unconditional. -/
namespace LogicUnity.CrossRepo.TransfiniteCarry

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open LogicUnity.Lanes.OpusA4 LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo LogicUnity.CrossRepo.DepthHierarchy

private abbrev O := Ordinal.{0}
variable {R : Rows}

open scoped Classical in
/-- The test at depth `δ`: a fixed point, or at a limit depth a member of the range. -/
noncomputable def Test (δ : O) (F : O→O) (a : O) : Prop :=
  if IsSuccLimit δ then a∈Set.range (D δ F) else D δ F a=a

theorem test_limit {δ : O} (h : IsSuccLimit δ) (F : O→O) (a : O) :
    Test δ F a ↔ a∈Set.range (D δ F) := by rw [Test,if_pos h]

theorem test_fixed {δ : O} (h : ¬IsSuccLimit δ) (F : O→O) (a : O) :
    Test δ F a ↔ D δ F a=a := by rw [Test,if_neg h]

theorem test_of_fixed {δ : O} {F : O→O} {a : O} (h : D δ F a=a) : Test δ F a := by
  by_cases l : IsSuccLimit δ
  · exact (test_limit l F a).2 ⟨a,h⟩
  · exact (test_fixed l F a).2 h

/-- A class of contexts. `Adm X φ e` reads: `X` is a context with floor `φ` all of
whose exponents are at least `e`; the floor bounds the coefficients and the exponents. `Corner X` marks a bare power with coefficient one
and a non-limit exponent, whose own test is a fixed-point test. -/
structure Contexts (R : Rows) where
  Adm : (O→O)→O→O→Prop
  Corner : (O→O)→Prop
  mono : ∀ {X φ e e'},Adm X φ e→e'≤e→Adm X φ e'
  weaken : ∀ {X φ φ' e},Adm X φ e→φ≤φ'→Adm X φ' e
  low : ∀ {X φ e},Adm X φ e→∀ {a : O},(ω:O)^a=a→φ<a→a≤X a
  ext : ∀ {X φ e v},Adm X φ (e+1)→0<v→Adm (fun b=>X b+b^(2+e)*v) (max φ v) e
  ext_corner : ∀ {X φ e v},Adm X φ e→0<v→¬Corner (fun b=>X b+b^(2+e)*v)
  init : ∀ {e c : O},0<c→Adm (fun b=>b^(2+e)*c) (max c e) e
  init_corner : ∀ {e c : O},Corner (fun b=>b^(2+e)*c)→c=1 ∧ ¬IsSuccLimit e
  base : ∀ {X φ},Adm X φ 0→∀ {F G : O→O},Calibrates F G→∀ {start : O},(start=0 ∨ start=1)→
    (∀ u i,(ω:O)^(veblenWith F (start+u) i)=veblenWith F (start+u) i)→
    (Corner X→start=1)→
    (∀ {a : O},(ω:O)^a=a→φ<a→(R 1 a (X a)↔a∈Set.range (veblenWith F start)))→
    ∀ {a : O},(ω:O)^a=a→φ<a→(R 1 a (X a+a*a)↔diagonal F a=a)

/-- The carry at depth `j`, for every admissible context and calibrated base. -/
def Carry (K : Contexts R) (j : O) : Prop :=
  ∀ {X : O→O} {φ : O},K.Adm X φ j→∀ {F G : O→O},Calibrates F G→∀ {start : O},
    (start=0 ∨ start=1)→
    (∀ u i,(ω:O)^(veblenWith F (start+u) i)=veblenWith F (start+u) i)→
    (K.Corner X→start=1)→
    (∀ {a : O},(ω:O)^a=a→φ<a→(R 1 a (X a)↔a∈Set.range (veblenWith F start)))→
    ∀ {a : O},(ω:O)^a=a→φ<a→j<a→(R 1 a (X a+a^(2+j))↔Test j F a)

/-- The coefficient chart with range tests at every positive coefficient. -/
theorem rangeChart (hR : presents (· ≤ 1) true R) {S : (O→O)→(O→O)} {f : O→O}
    (stageNormal : ∀ c,IsNormal (Lv S f c))
    (rangeFix : ∀ j a,a∈Set.range (S (Lv S f j))→Lv S f j a=a)
    {floor : O} {Y : O→O→O}
    (normal : ∀ {a : O},(ω:O)^a=a→IsNormal (fun c=>Y c a))
    (low : ∀ {a : O},(ω:O)^a=a→floor<a→∀ {c : O},0<c→a≤Y c a)
    (seed : ∀ {a : O},(ω:O)^a=a→floor<a→(R 1 a (Y 1 a)↔a∈Set.range (S f)))
    (step : ∀ {c : O},0<c→
      (∀ {a : O},(ω:O)^a=a→floor<a→c<a→(R 1 a (Y c a)↔a∈Set.range (Lv S f c)))→
      ∀ {a : O},(ω:O)^a=a→floor<a→c<a→
        (R 1 a (Y (c+1) a)↔a∈Set.range (S (Lv S f c)))) :
    ∀ c : O,0<c→∀ a : O,(ω:O)^a=a→floor<a→c≤a→
      (R 1 a (Y c a)↔a∈Set.range (Lv S f c)) := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro cp a ea fa ca
    rcases Ordinal.zero_or_succ_or_isSuccLimit c with rfl|⟨q,rfl⟩|lim
    · exact (lt_irrefl _ cp).elim
    · have qa := (Order.lt_succ q).trans_le ca
      rw [Order.succ_eq_add_one,Lv_succ]
      by_cases qz : q=0
      · subst q
        rw [zero_add,Lv_zero]
        exact seed ea fa
      · have qp := pos_of_ne_zero qz
        exact step qp (fun {b} eb fb qb=>ih q (Order.lt_succ q) qp b eb fb qb.le) ea fa qa
    · have rangeLimit : a∈Set.range (Lv S f c)↔∀ j<c,Lv S f j a=a := by
        rw [Lv_limit _ _ lim,mem_range_derivFamily (fun j : Set.Iio c=>stageNormal j.1)]
        exact Subtype.forall
      rw [rangeLimit]
      let M := normal ea
      constructor
      · intro reach j jc
        have js := lim.isSuccPrelimit.succ_lt jc
        have reachJ := rowOne_between hR le_rfl
          (low ea fa (zero_le.trans_lt (Order.lt_succ j))) (M.monotone js.le) reach
        have E := (ih (Order.succ j) js (zero_le.trans_lt (Order.lt_succ j)) a ea fa
          (js.le.trans ca)).mp reachJ
        rw [Order.succ_eq_add_one,Lv_succ] at E
        exact rangeFix j a E
      · intro fixed
        have lm := M.map_isSuccLimit lim
        have strict := (low ea fa zero_lt_one).trans_lt
          (M.strictMono (Ordinal.one_lt_of_isSuccLimit lim))
        apply rowOne_right_at_limit hR le_rfl strict
          (fun _ h=>lm.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro b ab bc
        obtain ⟨q,qc,bq⟩ := (M.lt_iff_exists_lt lim).mp bc
        let t := max 1 q
        have tc : t<c := max_lt (Ordinal.one_lt_of_isSuccLimit lim) qc
        have tp : 0<t := zero_lt_one.trans_le (le_max_left _ _)
        have r := (ih t tc tp a ea fa (tc.le.trans ca)).mpr ⟨a,fixed t tc⟩
        exact rowOne_between hR le_rfl ab (bq.le.trans (M.monotone (le_max_right _ _))) r

private theorem not_lim_succ (q : O) : ¬IsSuccLimit (q+1) := by
  rw [←Order.succ_eq_add_one]
  exact fun lim=>(lt_irrefl _) (lim.isSuccPrelimit.succ_lt (Order.lt_succ q))

private theorem not_lim_zero : ¬IsSuccLimit (0:O) := fun h=>h.ne_bot (by simp)

private theorem two_add_succ (i : O) : (2:O)+(i+1)=2+i+1 := (add_assoc 2 i 1).symm

private theorem one_lt_eps {a : O} (ea : (ω:O)^a=a) : (1:O)<a :=
  one_lt_omega0.trans (omega_lt_of_epsilon ea)

/-- Values of a positive level over a limit depth are epsilon numbers. -/
private theorem level_values_eps {i : O} (li : IsSuccLimit i) {F G : O→O} (cal : Calibrates F G)
    {v : O} (vp : 0<v) (x : O) : (ω:O)^(Lv (D i) F v x)=Lv (D i) F v x := by
  have G' := good_depth i
  rcases Ordinal.zero_or_succ_or_isSuccLimit v with rfl|⟨w,rfl⟩|lv
  · exact (lt_irrefl _ vp).elim
  · rw [Order.succ_eq_add_one,Lv_succ]
    have cw := (calibrationG G' cal w).1
    have fix := (range_limit li cw _).1 ⟨x,rfl⟩ 0 (pos_iff_ne_zero.2 li.ne_bot)
    exact cw.epsilon _ ((good_depth 0).down cw _ fix)
  · have fix := (range_Lv_limit G' cal lv).1 ⟨x,rfl⟩ 0 (pos_iff_ne_zero.2 lv.ne_bot)
    rw [Lv_zero] at fix
    exact cal.epsilon _ fix

/-- The step from depth `i` to depth `i+1`, for a chart `Y` of admissible contexts
whose successive members differ by one more copy of `b^(2+i)`. -/
theorem succ_step (hR : presents (· ≤ 1) true R) (K : Contexts R) {i : O} (Ci : Carry K i)
    {φ : O} {Y : O→O→O} {F G : O→O} (cal : Calibrates F G)
    (formY : ∀ v b,Y (v+1) b=Y v b+b^(2+i))
    (normal : ∀ {a : O},(ω:O)^a=a→IsNormal (fun c=>Y c a))
    (low : ∀ {a : O},(ω:O)^a=a→max φ i<a→∀ {c : O},0<c→a≤Y c a)
    (adm : ∀ {v : O},0<v→K.Adm (fun b=>Y v b) (max (max φ i) v) i)
    (corner : ∀ {v : O},0<v→K.Corner (fun b=>Y v b)→v=1 ∧ ¬IsSuccLimit i)
    (seed : ∀ {a : O},(ω:O)^a=a→max φ i<a→(R 1 a (Y 1 a)↔Test i F a))
    {a : O} (ea : (ω:O)^a=a) (fa : φ<a) (ia : i<a) :
    R 1 a (Y a a)↔D (i+1) F a=a := by
  have G' := good_depth i
  have fixed : D (i+1) F a=a↔∀ j<a,Lv (D i) F j a=a := by
    rw [D_succ,Sx_fixed_iff G' cal]
    exact ⟨fun h=>h.2,fun h=>⟨Proofs.N61.epsilon_pos ea,h⟩⟩
  have ib {b : O} (fb : max φ i<b) : i<b := (le_max_right _ _).trans_lt fb
  by_cases li : IsSuccLimit i
  · have rangeFix : ∀ c x,x∈Set.range (D i (Lv (D i) F c))→Lv (D i) F c x=x := by
      intro c x hx
      have cc := (calibrationG G' cal c).1
      exact (good_depth 0).down cc x
        ((range_limit li cc x).1 hx 0 (pos_iff_ne_zero.2 li.ne_bot))
    have chart := rangeChart hR (fun c=>(calibrationG G' cal c).1.normal) rangeFix
      (floor:=max φ i) (Y:=Y) normal low
      (fun {b} eb fb=>(seed eb fb).trans (test_limit li F b))
      (fun {v} vp bv {b} eb fb vb=>by
        have cv := (calibrationG G' cal v).1
        have H := Ci (adm vp) cv (start:=0) (.inl rfl)
          (fun u x=>by
            rw [zero_add]
            by_cases uz : u=0
            · subst u
              rw [veblenWith_zero]
              exact level_values_eps li cal vp x
            · have h := veblenWith_veblenWith_of_lt cv.normal (pos_of_ne_zero uz) x
              rw [veblenWith_zero] at h
              exact cv.epsilon _ h)
          (fun c=>((corner vp c).2 li).elim)
          (fun {x} ex fx=>by
            rw [veblenWith_zero]
            exact bv ex ((le_max_left _ _).trans_lt fx) ((le_max_right _ _).trans_lt fx))
          eb (max_lt fb vb) (ib fb)
        rw [formY]
        exact H.trans (test_limit li _ b))
      a (Proofs.N61.epsilon_pos ea) a ea (max_lt fa ia) le_rfl
    rw [range_Lv_limit G' cal (epsilon_is_limit ea)] at chart
    exact chart.trans fixed.symm
  · have chart := ordinal_coefficient_chart hR G' cal (floor:=max φ i) (Y:=Y) normal low
      (fun {b} eb fb=>(seed eb fb).trans (test_fixed li F b))
      (fun {v} vp bv {b} eb fb vb=>by
        have cv := (calibrationG G' cal v).1
        have shift : squarePhaseShift v=0 ∨ squarePhaseShift v=1 := by
          unfold squarePhaseShift
          split <;> simp
        have H := Ci (adm vp) cv shift (relative_coefficient_stage_eps G' cal v)
          (fun c=>by
            obtain ⟨v1,_⟩ := corner vp c
            subst v1
            unfold squarePhaseShift
            rw [if_neg]
            have := not_lim_succ 0
            simpa using this)
          (fun {x} ex fx=>
            (bv ex ((le_max_left _ _).trans_lt fx) ((le_max_right _ _).trans_lt fx)).trans
              (relative_coefficient_range G' cal v x))
          eb (max_lt fb vb) (ib fb)
        rw [formY]
        exact H.trans (test_fixed li _ b))
      a (Proofs.N61.epsilon_pos ea) a ea (max_lt fa ia) le_rfl
    rw [coefficient_test_self G' cal ea] at chart
    rw [D_succ]
    exact chart

private theorem power_normal {a : O} (ea : (ω:O)^a=a) (i : O) :
    IsNormal (fun c : O=>a^(2+i)*c) :=
  isNormal_mul_right (opow_pos _ (Proofs.N61.epsilon_pos ea))

/-- The carry at every depth, from the depth-zero carry. -/
theorem carry_all (hR : presents (· ≤ 1) true R) (K : Contexts R) : ∀ j : O,Carry (R:=R) K j := by
  intro j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    intro X φ adm F G cal start st eps corner base a ea fa ja
    rcases Ordinal.zero_or_succ_or_isSuccLimit j with rfl|⟨i,rfl⟩|lj
    · have H := K.base adm cal st eps corner base ea fa
      have sq : a^((2:O)+0)=a*a := by
        rw [add_zero,show (2:O)=((2:ℕ):O) by norm_num,opow_natCast,pow_two]
      rw [sq,test_fixed not_lim_zero,D_zero]
      exact H
    · rw [Order.succ_eq_add_one] at adm ja ⊢
      have Ci : Carry (R:=R) K i := ih i (Order.lt_succ i)
      have admi := K.mono adm (le_self_add : i ≤ i+1)
      have ia : i<a := (lt_add_one i).trans ja
      let Y (v b : O) := X b+b^(2+i)*v
      have key := succ_step hR K Ci (φ:=φ) (Y:=Y) cal
        (fun v b=>by simp only [Y,mul_add,mul_one,add_assoc])
        (fun {b} eb=>(isNormal_add_right (X b)).comp (power_normal eb i))
        (fun {b} eb fb {c} _=>(K.low admi eb ((le_max_left _ _).trans_lt fb)).trans le_self_add)
        (fun {v} vp=>K.weaken (K.ext adm vp) (max_le_max (le_max_left _ _) le_rfl))
        (fun {v} vp c=>(K.ext_corner admi vp c).elim)
        (fun {b} eb fb=>by
          have := Ci admi cal st eps corner base eb ((le_max_left _ _).trans_lt fb)
            ((le_max_right _ _).trans_lt fb)
          simpa only [Y,mul_one] using this)
        ea fa ia
      have top : Y a a=X a+a^(2+(i+1)) := by
        simp only [Y]
        rw [two_add_succ,opow_add_one]
      rw [←top,test_fixed (not_lim_succ i)]
      exact key
    · rw [test_limit lj,range_limit lj cal]
      have pos := Proofs.N61.epsilon_pos ea
      let M : O→O := fun i=>X a+a^(2+i)
      have MN : IsNormal M :=
        (isNormal_add_right (X a)).comp
          ((isNormal_opow (one_lt_eps ea)).comp (isNormal_add_right 2))
      have admj (i : O) (h : i<j) : K.Adm X φ i := K.mono adm h.le
      constructor
      · intro reach i hi
        have hs := lj.isSuccPrelimit.succ_lt hi
        rw [Order.succ_eq_add_one] at hs
        have lo : a≤M (i+1) := (K.low adm ea fa).trans le_self_add
        have r := rowOne_between hR le_rfl lo (MN.monotone hs.le) reach
        have t := (ih (i+1) hs (admj _ hs) cal st eps corner base ea fa (hs.trans ja)).mp r
        rw [test_fixed (not_lim_succ i),D_succ,Sx_fixed_iff (good_depth i) cal] at t
        have one := t.2 1 (one_lt_eps ea)
        rwa [show (1:O)=0+1 by rw [zero_add],Lv_succ,Lv_zero] at one
      · intro fixed
        have lm := MN.map_isSuccLimit lj
        have strict : a<M j :=
          (K.low adm ea fa).trans_lt (lt_add_of_pos_right _ (opow_pos _ pos))
        apply rowOne_right_at_limit hR le_rfl strict
          (fun _ h=>lm.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro d ad dj
        obtain ⟨i,hi,di⟩ := (MN.lt_iff_exists_lt lj).mp dj
        have r := (ih i hi (admj i hi) cal st eps corner base ea fa (hi.trans ja)).mpr
          (test_of_fixed (fixed i hi))
        exact rowOne_between hR le_rfl ad di.le r

/-- Every power below the source: `R 1 a (a^(2+δ))` is the test at depth `δ` over the scale. -/
theorem power_all (hR : presents (· ≤ 1) true R) (K : Contexts R) :
    ∀ δ : O,∀ {a : O},(ω:O)^a=a→δ<a→(R 1 a (a^(2+δ))↔Test δ (scale 0) a) := by
  intro δ
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    intro a ea da
    have cal := calibrates 0
    rcases Ordinal.zero_or_succ_or_isSuccLimit δ with rfl|⟨i,rfl⟩|lj
    · have sq : a^((2:O)+0)=a*a := by
        rw [add_zero,show (2:O)=((2:ℕ):O) by norm_num,opow_natCast,pow_two]
      rw [sq,test_fixed not_lim_zero,D_zero]
      exact (rowOne_square_iff_gamma hR ea).trans mem_range_gamma
    · rw [Order.succ_eq_add_one] at da ⊢
      have Ci : Carry (R:=R) K i := carry_all hR K i
      have ia : i<a := (lt_add_one i).trans da
      let Y (v b : O) := b^(2+i)*v
      have key := succ_step hR K Ci (φ:=0) (Y:=Y) cal
        (fun v b=>by simp only [Y,mul_add,mul_one])
        (fun {b} eb=>power_normal eb i)
        (fun {b} eb _ {c} cp=>by
          have h1 : b≤b^(2+i) := by
            simpa only [opow_one] using
              opow_le_opow_right (Proofs.N61.epsilon_pos eb) (show (1:O)≤2+i from
                (show (1:O)≤2 by norm_num).trans le_self_add)
          exact h1.trans (by
            simpa only [mul_one] using
              mul_le_mul_right (Order.one_le_iff_pos.mpr cp) (b^(2+i))))
        (fun {v} vp=>K.weaken (K.init vp) (max_le (le_max_right _ _)
          ((le_max_right _ _).trans (le_max_left _ _))))
        (fun {v} _ c=>K.init_corner c)
        (fun {b} eb fb=>by
          have := ih i (lt_add_one i) eb ((le_max_right _ _).trans_lt fb)
          simpa only [Y,mul_one] using this)
        ea (Proofs.N61.epsilon_pos ea) ia
      have top : Y a a=a^(2+(i+1)) := by
        simp only [Y]
        rw [two_add_succ,opow_add_one]
      rw [←top,test_fixed (not_lim_succ i)]
      exact key
    · rw [test_limit lj,range_limit lj cal]
      have pos := Proofs.N61.epsilon_pos ea
      let M : O→O := fun i=>a^(2+i)
      have MN : IsNormal M := (isNormal_opow (one_lt_eps ea)).comp (isNormal_add_right 2)
      have lowM (i : O) : a≤M i := by
        simpa only [opow_one] using
          opow_le_opow_right pos (show (1:O)≤2+i from
            (show (1:O)≤2 by norm_num).trans le_self_add)
      constructor
      · intro reach i hi
        have hs := lj.isSuccPrelimit.succ_lt hi
        rw [Order.succ_eq_add_one] at hs
        have r := rowOne_between hR le_rfl (lowM _) (MN.monotone hs.le) reach
        have t := (ih (i+1) hs ea (hs.trans da)).mp r
        rw [test_fixed (not_lim_succ i),D_succ,Sx_fixed_iff (good_depth i) cal] at t
        have one := t.2 1 (one_lt_eps ea)
        rwa [show (1:O)=0+1 by rw [zero_add],Lv_succ,Lv_zero] at one
      · intro fixed
        have lm := MN.map_isSuccLimit lj
        have strict : a<M δ := (lowM 1).trans_lt
          (MN.strictMono (Ordinal.one_lt_of_isSuccLimit lj))
        apply rowOne_right_at_limit hR le_rfl strict
          (fun _ h=>lm.isSuccPrelimit.lt_iff_exists_lt.mp h)
        intro d ad dj
        obtain ⟨i,hi,di⟩ := (MN.lt_iff_exists_lt lj).mp dj
        have r := (ih i hi ea (hi.trans da)).mpr (test_of_fixed (fixed i hi))
        exact rowOne_between hR le_rfl ad di.le r

/-- The diagonal: an epsilon number reaches its own power exactly when it is fixed by
every depth below itself. -/
theorem self_power (hR : presents (· ≤ 1) true R) (K : Contexts R) {a : O} (ea : (ω:O)^a=a) :
    R 1 a (a^a)↔∀ δ<a,D δ (scale 0) a=a := by
  have cal := calibrates 0
  have pos := Proofs.N61.epsilon_pos ea
  have la := epsilon_is_limit ea
  let M : O→O := fun i=>a^(2+i)
  have MN : IsNormal M := (isNormal_opow (one_lt_eps ea)).comp (isNormal_add_right 2)
  have top : M a=a^a := by
    have two : (2:O)+a=a := by
      apply add_absorp (b:=1)
      · rw [opow_one]
        exact natCast_lt_omega0 2
      · rw [opow_one]
        exact (omega_lt_of_epsilon ea).le
    simp only [M,two]
  have lowM (i : O) : a≤M i := by
    simpa only [opow_one] using
      opow_le_opow_right pos (show (1:O)≤2+i from
        (show (1:O)≤2 by norm_num).trans le_self_add)
  rw [←top]
  constructor
  · intro reach δ hδ
    have hs := la.isSuccPrelimit.succ_lt hδ
    rw [Order.succ_eq_add_one] at hs
    have r := rowOne_between hR le_rfl (lowM _) (MN.monotone hs.le) reach
    have t := (power_all hR K (δ+1) ea hs).mp r
    rw [test_fixed (not_lim_succ δ),D_succ,Sx_fixed_iff (good_depth δ) cal] at t
    have one := t.2 1 (one_lt_eps ea)
    rwa [show (1:O)=0+1 by rw [zero_add],Lv_succ,Lv_zero] at one
  · intro fixed
    have lm := MN.map_isSuccLimit la
    have strict : a<M a := (lowM 1).trans_lt (MN.strictMono (one_lt_eps ea))
    apply rowOne_right_at_limit hR le_rfl strict
      (fun _ h=>lm.isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro d ad dj
    obtain ⟨i,hi,di⟩ := (MN.lt_iff_exists_lt la).mp dj
    have r := (power_all hR K i ea hi).mpr (test_of_fixed (fixed i hi))
    exact rowOne_between hR le_rfl ad di.le r

/-- Given the depth-zero carry, the least source of its own power is the least epsilon
number fixed by every depth below itself. -/
theorem longMinimum_one_diagonal (hR : presents (· ≤ 1) true R) (K : Contexts R) :
    IsLeast {a : O | (ω:O)^a=a ∧ ∀ δ<a,D δ (scale 0) a=a} (longMinimum 1) := by
  have L := bigVeblen_reach_least hR
  have eps {x : O} (h : 1<x ∧ R 1 x (x^x)) : (ω:O)^x=x :=
    ((longPartner_iff hR 0).mp ((longPartner_two_iff hR).mpr h)).1
  refine ⟨⟨eps L.1,(self_power hR K (eps L.1)).mp L.1.2⟩,fun x hx=>?_⟩
  exact L.2 ⟨one_lt_eps hx.1,(self_power hR K hx.1).mpr hx.2⟩

#print axioms carry_all
#print axioms power_all
#print axioms self_power
#print axioms longMinimum_one_diagonal

end LogicUnity.CrossRepo.TransfiniteCarry
