import LogicUnity.CrossRepo.ProtectedPurePowerTrace

/-! Transfinite leading coefficients below the source. At a pure-power
coefficient the necessary finite trace does not fit below the bare
square multiple: it includes a last growth marker. The actual
row-one cap of the square multiple absorbs exactly that marker. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA6
open scoped Ordinal

private abbrev O := Ordinal.{0}
variable {R : Rows}

def squareCoeffTop (c u a : O) : O := (a*a)*c+a*u
def squareCoeffTail (c u a r : O) : O := squareCoeffTop c u a+r
noncomputable def squareCoeffShift (c a : O) : O := (a*a)*c+scaleTail c

private theorem square_form {a : O} (ea : (ω : O)^a=a) :
    (ω : O)^(a+a)=a*a := by rw [opow_add,ea]

theorem square_lt {a : O} (ea : (ω : O)^a=a) : a < a*a := by
  simpa only [mul_one] using (isNormal_mul_right (epsilon_pos ea)).strictMono
    (one_lt_omega0.trans (omega_lt_of_epsilon ea))

private theorem square_exponent_inside (hR : presents (· ≤ 1) true R) (a : O) :
    a+a < nextEpsLevel hR a 0 := by
  have n := (nextEpsLevel_isLeast hR a 0).1
  have pr : IsPrincipal (· + ·) (nextEpsLevel hR a 0) :=
    (show (ω : O)^(nextEpsLevel hR a 0)=nextEpsLevel hR a 0 from n.1) ▸
      isPrincipal_add_omega0_opow _
  exact pr n.2 n.2

private theorem square_cube_inside (hR : presents (· ≤ 1) true R) {a c : O}
    (ea : (ω : O)^a=a) (ca : c < a) :
    a*a*c < nextEpsLevel hR a 0 := by
  have n := (nextEpsLevel_isLeast hR a 0).1
  have pr : IsPrincipal (· + ·) (nextEpsLevel hR a 0) :=
    (show (ω : O)^(nextEpsLevel hR a 0)=nextEpsLevel hR a 0 from n.1) ▸
      isPrincipal_add_omega0_opow _
  have cube : a*a*a < nextEpsLevel hR a 0 := by
    have eq : a*a*a=(ω : O)^(a+a+a) := by
      rw [opow_add ω (a+a) a,square_form ea,ea]
    rw [eq]
    exact ((isNormal_opow one_lt_omega0).strictMono
      (pr (square_exponent_inside hR a) n.2)).trans_eq n.1
  exact ((isNormal_mul_right (mul_pos (epsilon_pos ea) (epsilon_pos ea))).strictMono ca).trans cube

private theorem short_trailing_square_exponent {a e : O} (ea : (ω : O)^a=a) (ep : 0 < e) (eA : e < a) :
    trailingPower (a+a+e)=trailingPower e := by
  have ap := epsilon_pos ea
  have ge : (0:O)<a+a+e := ap.trans_le (le_self_add.trans le_self_add)
  let t := trailingPower e
  have tA : t < a := (trailingPower_le ep).trans_lt eA
  have tS : Order.succ t < a := (epsilon_is_limit ea).isSuccPrelimit.succ_lt tA
  have div (r : O) (ra : r ≤ a) : (ω : O)^r∣a+a := by
    have z : (ω : O)^r∣a := (power_dvd_power ra).trans ⟨1,by simpa using ea.symm⟩
    exact (Ordinal.dvd_add_iff z).mpr z
  apply le_antisymm
  · by_contra! notle
    have z := (powOmega_dvd_trailingPower_iff ge (Order.succ t)).mpr (Order.succ_le_of_lt notle)
    have ze := (Ordinal.dvd_add_iff (div _ tS.le)).mp z
    exact (Order.lt_succ t).not_ge ((powOmega_dvd_trailingPower_iff ep _).mp ze)
  · apply (powOmega_dvd_trailingPower_iff ge _).mp
    exact (Ordinal.dvd_add_iff (div t tA.le)).mpr ((powOmega_dvd_trailingPower_iff ep _).mpr le_rfl)

private theorem square_product_pure_iff {a c : O} (ea : (ω : O)^a=a) (cp : 0 < c) :
    (∃ p : O, 0 < p ∧ a*a*c=(ω : O)^p) ↔ c=(ω : O)^log ω c := by
  have ap := epsilon_pos ea
  have N := (isNormal_mul_right (mul_pos ap ap))
  constructor
  · rintro ⟨p,hp,prod⟩
    have sq : a*a ≤ a*a*c := by
      simpa only [mul_one] using N.monotone (Order.one_le_iff_pos.mpr cp)
    have leP : a+a ≤ p := (isNormal_opow one_lt_omega0).strictMono.le_iff_le.mp
      ((square_form ea).trans_le (sq.trans_eq prod))
    have e : a*a*c=(a*a)*ω^(p-(a+a)) := by
      rw [prod,←square_form ea,←opow_add,Ordinal.add_sub_cancel_of_le leP]
    have pow := N.strictMono.injective e
    rw [pow,log_opow one_lt_omega0]
  · intro cnf
    let p := a+a+log ω c
    have pp : 0 < p := ap.trans_le (le_self_add.trans le_self_add)
    refine ⟨p,pp,?_⟩
    change a*a*c=(ω : O)^(a+a+log ω c)
    rw [←square_form ea,opow_add ω (a+a) (log ω c)]
    exact congrArg ((ω : O)^(a+a)*·) cnf

/-- The cap of a proper square coefficient is the exact terminal marker
needed by its finite protected scale trace. -/
theorem square_coefficient_actual_cap {a c : O} (ea : (ω : O)^a=a)
    (hc : 1 < c) (ca : c < a) :
    nonEpsilonCap ((a*a)*c)=squareCoeffShift c a := by
  have ap := epsilon_pos ea
  have cp := zero_lt_one.trans hc
  by_cases h : c=(ω : O)^log ω c
  · let e := log ω c
    have ep : 0 < e := by
      by_contra! x
      have ez : e=0 := le_antisymm x zero_le
      have c1 : c=1 := h.trans (by change ω^e=1; rw [ez,opow_zero])
      exact hc.ne' c1
    have form : a*a*c=(ω : O)^(a+a+e) := by
      calc
        a*a*c = (ω : O)^(a+a)*c := by rw [square_form ea]
        _ = (ω : O)^(a+a)*ω^e := congrArg ((ω : O)^(a+a)*·) h
        _ = (ω : O)^(a+a+e) := (opow_add _ _ _).symm
    have gp : (0:O)<a+a+e := ap.trans_le (le_self_add.trans le_self_add)
    have eA : e < a := (log_le_self _ _).trans_lt ca
    have cap := short_trailing_square_exponent ea ep eA
    simp only [squareCoeffShift,scaleTail,if_pos (show c=(ω : O)^e from h),powerTail,show log ω c=e from rfl,if_neg ep.ne']
    rw [form,nonEpsilonCap_of_power gp,cap]
  · have hn : ¬∃ p : O, 0 < p ∧ a*a*c=(ω : O)^p :=
      fun ex => h ((square_product_pure_iff ea cp).mp ex)
    simp [nonEpsilonCap,hn,squareCoeffShift,scaleTail,h]

private theorem source_tail_lt_square {a u r : O} (ea : (ω : O)^a=a)
    (ua : u < a) (ra : r < a) : a*u+r < a*a := by
  have h := (isNormal_add_right (a*u)).strictMono ra
  rw [← mul_add_one] at h
  exact h.trans_le ((isNormal_mul_right (epsilon_pos ea)).monotone
    (by rw [← Order.succ_eq_add_one]; exact Order.succ_le_of_lt ua))

private theorem squareHeadTerm {a e : O} (ea : (ω : O)^a=a) (eA : e < a) :
    (BandTerm.node .root 2 (.old e)).Valid a ∧
      (BandTerm.node .root 2 (.old e)).val a=a+a+e := by
  have two : a*((2:ℕ):O)=a+a := by rw [show ((2:ℕ):O)=(1:O)+1 by norm_num,mul_add,mul_one]
  have form : (BandTerm.node .root 2 (.old e)).val a=a+a+e := by
    simp only [BandTerm.val,ea,two]
  have strict := lt_add_of_pos_right a (epsilon_pos ea)
  exact ⟨⟨trivial,eA,le_rfl,by decide,ea.symm ▸ eA,form ▸ strict.trans_le le_self_add⟩,form⟩

/-- A fixed hereditary expression for a square block with an arbitrary
old coefficient and a smaller relative source tail. -/
theorem square_coeff_term (u : O) :
    ∀ c : O, 0 < c →
      ∃ T : O→BandTerm, (∀ r,(T r).IsNew) ∧
        ∀ {a r : O}, (ω : O)^a=a → c < a → u < a → r < a →
          (T r).Valid a ∧ (T r).val a=squareCoeffTail c u a r := by
  intro c
  induction c using WellFoundedLT.induction with
  | ind c ih =>
    intro cp
    let e := log ω c
    let b := (ω : O)^e
    let q := c%b
    have qLt : q < c := mod_opow_log_lt_self _ cp.ne'
    have qb : q < b := Ordinal.mod_lt _ (opow_ne_zero _ omega0_ne_zero)
    obtain ⟨n,hn⟩ := Ordinal.lt_omega0.mp (div_opow_log_lt c one_lt_omega0)
    have nPos : 0 < n := by
      have hp := div_opow_log_pos ω cp.ne'
      rw [hn] at hp
      exact_mod_cast hp
    have eq : b*(n:O)+q=c := by rw [← hn]; exact Ordinal.div_add_mod _ _
    obtain ⟨U,hU⟩ : ∃ U : O→BandTerm,
        ∀ {a r : O}, (ω : O)^a=a → c < a → u < a → r < a →
          (U r).Valid a ∧ (U r).val a=squareCoeffTail q u a r := by
      by_cases qz : q=0
      · by_cases uz : u=0
        · exact ⟨BandTerm.old,fun ea ca ua ra => ⟨ra,by
            simp [BandTerm.val,squareCoeffTail,squareCoeffTop,qz,uz]⟩⟩
        · obtain ⟨V,_,hv⟩ := internal_mul_tail_term u (pos_of_ne_zero uz)
          refine ⟨V,fun ea _ ua ra => ?_⟩
          simpa [squareCoeffTail,squareCoeffTop,qz] using hv ea ua ra
      · obtain ⟨V,_,hv⟩ := ih q qLt (pos_of_ne_zero qz)
        exact ⟨V,fun ea ca ua ra => hv ea (qLt.trans ca) ua ra⟩
    let T := fun r => BandTerm.node (.node .root 2 (.old e)) n (U r)
    refine ⟨T,fun _=>trivial,?_⟩
    intro a r ea ca ua ra
    have eA : e < a := (log_le_self _ _).trans_lt ca
    obtain ⟨head,headVal⟩ := squareHeadTerm ea eA
    obtain ⟨tail,tailVal⟩ := hU ea ca ua ra
    have hAB : a < a*a := square_lt ea
    have headEq : (ω : O)^((BandTerm.node .root 2 (.old e)).val a)=(a*a)*b := by
      rw [headVal,opow_add ω (a+a) e,square_form ea]
    have val : (T r).val a=squareCoeffTail c u a r := by
      change (ω : O)^((BandTerm.node .root 2 (.old e)).val a)*(n:O)+(U r).val a=_
      rw [headEq,tailVal,squareCoeffTail,squareCoeffTop,squareCoeffTail,squareCoeffTop]
      rw [mul_assoc,←add_assoc,←add_assoc,←mul_add,eq]
    have Left : a≤(BandTerm.node .root 2 (.old e)).val a :=
      headVal ▸ (le_self_add.trans le_self_add : a ≤ a+a+e)
    have bpos := mul_pos (epsilon_pos ea) (epsilon_pos ea)
    have bound : (U r).val a < (ω : O)^((BandTerm.node .root 2 (.old e)).val a) := by
      rw [tailVal,headEq,squareCoeffTail,squareCoeffTop,add_assoc]
      calc
        a*a*q+(a*u+r) < a*a*q+a*a :=
          (isNormal_add_right _).strictMono (source_tail_lt_square ea ua ra)
        _ = a*a*Order.succ q := by rw [Order.succ_eq_add_one,mul_add,mul_one]
        _ ≤ a*a*b := (isNormal_mul_right bpos).monotone (Order.succ_le_of_lt qb)
    have large : a<(T r).val a := by
      rw [val]
      have H := (isNormal_mul_right bpos).monotone (Order.one_le_iff_pos.mpr cp)
      rw [mul_one] at H
      exact hAB.trans_le (H.trans (le_self_add.trans le_self_add))
    exact ⟨⟨head,tail,Left,nPos,bound,large⟩,val⟩

theorem shifted_square_low {a c : O} (ea : (ω : O)^a=a) (hc : 1 < c) :
    a*a+a ≤ a*a*c := by
  have h2 : (1:O)+1 ≤ c := by
    rw [←Order.succ_eq_add_one]
    exact Order.succ_le_of_lt hc
  calc
    a*a+a ≤ a*a+a*a := add_le_add_right (square_lt ea).le _
    _ = a*a*(1+1) := by rw [mul_add,mul_one]
    _ ≤ a*a*c := mul_le_mul_right h2 _

theorem square_coeff_shift_iff (hR : presents (· ≤ 1) true R) {a c : O}
    (ea : (ω : O)^a=a) (hc : 1 < c) (ca : c < a) :
    R 1 a (squareCoeffShift c a) ↔ R 1 a (a*a*c) := by
  have lt : a < a*a*c := (square_lt ea).trans_le
    ((le_self_add : a*a ≤ a*a+a).trans (shifted_square_low ea hc))
  refine ⟨fun h => rowOne_between hR le_rfl lt.le le_self_add h,?_⟩
  intro reach
  apply rowOne_transitive hR le_rfl reach
  have no : (ω : O)^(a*a*c)≠a*a*c := fun e =>
    (square_cube_inside hR ea ca).not_ge ((nextEpsLevel_isLeast hR a 0).2 ⟨e,lt⟩)
  rw [rowOne_iff_nonEpsilonCap hR no,square_coefficient_actual_cap ea hc ca]
  exact ⟨le_self_add,le_rfl⟩

noncomputable def squareCoeffBuffer (c u : O) : O :=
  if u=0 then scaleTail c else 0

noncomputable def squareBufferedTop (c u a : O) : O :=
  squareCoeffTop c u a+squareCoeffBuffer c u

noncomputable def squareBufferedTail (c u a r : O) : O :=
  squareBufferedTop c u a+r

private theorem buffer_small {c u a : O} (ca : c < a) (ap : 0 < a) :
    squareCoeffBuffer c u < a := by
  unfold squareCoeffBuffer
  split
  · exact (scaleTail_le c).trans_lt ca
  · exact ap

private theorem buffer_add_small {a c u r : O}
    (ea : (ω : O)^a=a) (ca : c < a) (ra : r < a) :
    squareCoeffBuffer c u+r < a :=
  (ea ▸ isPrincipal_add_omega0_opow a : IsPrincipal (· + ·) a)
    (buffer_small ca (epsilon_pos ea)) ra

private theorem square_buffer_value (c u a r : O) :
    squareBufferedTail c u a r = squareCoeffTail c u a (squareCoeffBuffer c u+r) := by
  simp [squareBufferedTail,squareBufferedTop,squareCoeffTail,add_assoc]

theorem buffered_low {a c : O} (ea : (ω : O)^a=a) (hc : 1 < c) (u r : O) :
    a ≤ squareBufferedTail c u a r := by
  have : a ≤ a*a*c :=
    (square_lt ea).le.trans ((le_self_add : a*a ≤ a*a+a).trans (shifted_square_low ea hc))
  exact this.trans (le_self_add.trans (le_self_add.trans le_self_add))

private theorem source_scale_for_copy (hR : presents (· ≤ 1) true R)
    {a u : O} (ea : (ω : O)^a=a) (ua:u < a) :
    ∃ S : Finset O, a*u∈S ∧ (∀ x∈S,x ≤ a*u+scaleTail u) ∧
      ∀ f : O→O, AddCopy R 1 S f → (∀ x∈S,x < a → f x=x) →
        (ω : O)^f a=f a → u < f a → f a*u ≤ f (a*u) := by
  by_cases uz : u=0
  · subst u
    refine ⟨{0},by simp,?_,?_⟩
    · intro x hx
      simpa [Finset.mem_singleton.mp hx] using (zero_le : 0 ≤ a*0+scaleTail 0)
    · intro f _ _ _ _
      simpa using (zero_le : (0:O)≤f 0)
  · obtain ⟨S,_,hu,hb,hf⟩ := finite_internal_scale_trace hR ea u (pos_of_ne_zero uz) ua
    exact ⟨S,hu,hb,hf⟩

/-- The shifted endpoint contains both scale traces: the old leading
coefficient at the square, and the old relative multiplier at the
source. Neither image is assumed to be a literal square multiple. -/
theorem buffered_succ_reflect (hR : presents (· ≤ 1) true R) {a c u r : O}
    (ea : (ω : O)^a=a) (hc : 1 < c) (ca : c < a) (ua : u < a) (ra : r < a)
    (reach : R 1 a (squareBufferedTail c u a (r+1))) :
    ∀ p < a, ∃ d, p < d ∧ d < a ∧ c < d ∧ u < d ∧ squareCoeffBuffer c u+r < d ∧
      (ω : O)^d=d ∧ R 1 d (squareBufferedTail c u d r) := by
  classical
  intro p pa
  let b := a*a
  let z := b*c
  let v := b+a
  let x := z+a*u
  let q := squareCoeffBuffer c u+r
  let t := squareBufferedTail c u a r
  have qa : q < a := buffer_add_small ea ca ra
  obtain ⟨S,_,_,zS,cap,_,force⟩ :=
    finite_protected_pure_scale_trace hR ea (le_self_add : a ≤ a+a)
      (square_exponent_inside hR a) c (zero_lt_one.trans hc) ca
  obtain ⟨T,uT,tCap,source⟩ := source_scale_for_copy hR ea ua
  have bz : b ≤ z := (le_self_add : b ≤ v).trans (shifted_square_low ea hc)
  have vz : v ≤ z := shifted_square_low ea hc
  have at' := buffered_low ea hc u r
  have eT : x+q=t := (square_buffer_value c u a r).symm
  have zt : z ≤ t := by rw [←eT]; exact le_self_add.trans le_self_add
  have xt : x ≤ t := by rw [←eT]; exact le_self_add
  have room : z+scaleTail c ≤ t := by
    rw [←eT]
    by_cases uz : u=0
    · simp only [x,q,squareCoeffBuffer,if_pos uz,uz,mul_zero,add_zero,←add_assoc]
      exact le_self_add
    · have low : a ≤ a*u := by
        have H := (isNormal_mul_right (epsilon_pos ea)).monotone
          (Order.one_le_iff_pos.mpr (pos_of_ne_zero uz))
        rwa [mul_one] at H
      exact (add_le_add_right ((scaleTail_le c).trans (ca.le.trans low)) z).trans le_self_add
  let F : Finset O := (({0,p,a,b,z,v,x,q,t,c,u} : Finset O) ∪ S) ∪ T
  have step : squareBufferedTail c u a (r+1)=Order.succ t := by
    simp only [squareBufferedTail,t,Order.succ_eq_add_one,add_assoc]
  have bound (y : O) (hy : y∈F) : y < squareBufferedTail c u a (r+1) := by
    rw [step]
    apply (Order.lt_succ_iff).mpr
    rcases Finset.mem_union.mp hy with hy|hy
    · rcases Finset.mem_union.mp hy with hy|hy
      · simp only [Finset.mem_insert,Finset.mem_singleton] at hy
        rcases hy with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        · exact zero_le
        · exact pa.le.trans at'
        · exact at'
        · exact bz.trans zt
        · exact zt
        · exact vz.trans zt
        · exact xt
        · exact qa.le.trans at'
        · rfl
        · exact ca.le.trans at'
        · exact ua.le.trans at'
      · have H := cap y hy
        rw [square_form ea] at H
        exact H.trans room
    · exact (tCap y hy).trans ((source_tail_lt_square ea ua ((scaleTail_le u).trans_lt ua)).le.trans
        (bz.trans zt))
  obtain ⟨f,hf,fix,ord,row,add⟩ := ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F bound
  have f0 : (0:O)∈F := by simp [F]
  have fa : a∈F := by simp [F]
  have fb : b∈F := by simp [F]
  have fv : v∈F := by simp [F]
  have fz : z∈F := by simp [F]
  have fx : x∈F := by simp [F]
  have fq : q∈F := by simp [F]
  have ft : t∈F := by simp [F]
  have fc : c∈F := by simp [F]
  have fu : u∈F := by simp [F]
  have fp : p∈F := by simp [F]
  have lt {X Y : O} (hx : X∈F) (hy : Y∈F) (h : X < Y) : f X < f Y :=
    lt_of_not_ge (fun ge => h.not_ge ((ord Y hy X hx).mpr ge))
  have pd : p < f a := (fix p fp pa) ▸ lt fp fa pa
  have cd : c < f a := (fix c fc ca) ▸ lt fc fa ca
  have ud : u < f a := (fix u fu ua) ▸ lt fu fa ua
  have qd : q < f a := (fix q fq qa) ▸ lt fq fa qa
  have ab : a < b := square_lt ea
  have bv : R 1 b v := ((epsilon_square_target_cap hR ea).2 v le_self_add).mpr le_rfl
  have rdB : R 1 (f a) (f b) :=
    (row 1 le_rfl a fa b fb).mp (rowOne_between hR le_rfl ab.le (bound b fb).le reach)
  have rdV : R 1 (f b) (f b+f a) := by
    rw [(add rfl b fb a fa v fv).mp rfl]
    exact (row 1 le_rfl b fb v fv).mp bv
  have fbgt := lt fa fb ab
  have rV := rowOne_transitive hR le_rfl rdB rdV
  have dg := (presented_gamma_gadget_iff hR).mp ⟨zero_le.trans_lt pd,f b,fbgt,rV,rdV⟩
  have de : (ω : O)^(f a)=f a := by
    have hp : 0 < f a := zero_le.trans_lt pd
    rw [←veblen_zero_apply]
    simpa only [dg] using veblen_veblen_of_lt hp (0:O)
  have square := (presented_gamma_gadget_least_partner hR dg).2 ⟨fbgt,rV,rdV⟩
  have instCopy {Q : Finset O} (inc : Q⊆F) : AddCopy R 1 Q f := by
    refine ⟨fun _ hx _ hy h => lt (inc hx) (inc hy) h,?_,?_,?_⟩
    · intro y hy
      constructor
      · intro eq
        subst y
        exact fix 0 f0 (epsilon_pos ea)
      · intro eq
        by_contra! hn
        have hl := lt f0 (inc hy) (pos_of_ne_zero hn)
        rw [fix 0 f0 (epsilon_pos ea),eq] at hl
        exact (lt_irrefl _ hl)
    · exact fun X hx Y hy Z hz h => (add rfl X (inc hx) Y (inc hy) Z (inc hz)).mp h
    · exact fun j hj X hx Y hy h => (row j hj X (inc hx) Y (inc hy)).mp h
  have incS : S⊆F := fun _ hy => Finset.mem_union_left _ (Finset.mem_union_right _ hy)
  have incT : T⊆F := fun _ hy => Finset.mem_union_right _ hy
  have Z := force f (instCopy incS) (fun y hy => fix y (incS hy)) de cd (f a+f a)
    le_self_add (square_exponent_inside hR (f a))
    (by rw [square_form de,square_form ea]; exact square)
  rw [square_form de,square_form ea] at Z
  have U := source f (instCopy incT) (fun y hy => fix y (incT hy)) de ud
  have X := (add rfl z fz (a*u) (incT uT) x fx).mp rfl
  have Y := (add rfl x fx q fq t ft).mp eT
  rw [← X,fix q fq qa] at Y
  have toT : R 1 (f a) (f t) := (row 1 le_rfl a fa t ft).mp
    (rowOne_between hR le_rfl at' (bound t ft).le reach)
  have leT : squareBufferedTail c u (f a) r ≤ f t := by
    rw [←Y,square_buffer_value,squareCoeffTail,squareCoeffTop]
    exact add_le_add_left (add_le_add Z U) _
  exact ⟨f a,pd,hf a fa,cd,ud,qd,de,rowOne_between hR le_rfl (buffered_low de hc u r) leT toT⟩

theorem buffered_succ_iff (hR : presents (· ≤ 1) true R) {a c u r : O}
    (ea : (ω : O)^a=a) (hc : 1 < c) (ca : c < a) (ua : u < a) (ra : r < a) :
    R 1 a (squareBufferedTail c u a (r+1)) ↔
    ∀ p < a, ∃ d, p < d ∧ d < a ∧ c < d ∧ u < d ∧ r < d ∧
      (ω : O)^d=d ∧ R 1 d (squareBufferedTail c u d r) := by
  constructor
  · intro h p pa
    obtain ⟨d,pd,da,cd,ud,qd,de,reach⟩ := buffered_succ_reflect hR ea hc ca ua ra h p pa
    exact ⟨d,pd,da,cd,ud,le_add_self.trans_lt qd,de,reach⟩
  · intro cof
    let q := squareCoeffBuffer c u+r
    obtain ⟨T,new,agree⟩ := square_coeff_term u c (zero_lt_one.trans hc)
    obtain ⟨tV,tE⟩ := agree ea ca ua (buffer_add_small ea ca ra : q < a)
    have tEq : (T q).val a = squareBufferedTail c u a r :=
      tE.trans (square_buffer_value c u a r).symm
    have H := rowOne_succ_of_cofinal_bandTerms hR ea tV (new q) (by
      intro p hp
      obtain ⟨d,pd,da,cd,ud,rd,de,reach⟩ := cof p hp
      obtain ⟨dV,dE⟩ := agree de cd ud (buffer_add_small de cd rd : q < d)
      have E := dE.trans (square_buffer_value c u d r).symm
      exact ⟨d,da,pd,de,dV,E ▸ reach⟩)
    rw [tEq,Order.succ_eq_add_one] at H
    simpa only [squareBufferedTail,add_assoc] using H

theorem buffered_base_iff (hR : presents (· ≤ 1) true R) {a c u : O}
    (ea : (ω : O)^a=a) (hc : 1 < c) (ca : c < a) :
    R 1 a (squareBufferedTop c u a) ↔ R 1 a (squareCoeffTop c u a) := by
  by_cases uz : u=0
  · simpa only [squareBufferedTop,squareCoeffBuffer,uz,mul_zero,add_zero,if_pos rfl,
      squareCoeffTop,squareCoeffShift,if_true] using square_coeff_shift_iff hR ea hc ca
  · simp [squareBufferedTop,squareCoeffBuffer,uz]

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.buffered_succ_iff
#print axioms LogicUnity.CrossRepo.buffered_base_iff
