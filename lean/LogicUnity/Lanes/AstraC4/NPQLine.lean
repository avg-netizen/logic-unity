import LogicUnity.Lanes.AstraC4.EndPairLine
import LogicUnity.Lanes.AstraC4.NPQEnd
import LogicUnity.Lanes.AstraC4.RegularFinitePairTranslation

/-! A positive quotient of the finite regular plane and the link into it. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix

private abbrev PlaneMatrix := Matrix (Fin 2) (Fin 2) ℝ

private theorem npq_trace_row {D M : PlaneMatrix} {k : ℝ} (hk : 1 < k)
    (tr : D.trace = 0) (e : D * M = k • (M * D)) :
    D * M = (k * M.trace / (k + 1)) • D := by
  have t : (M*D).trace = 0 := by
    have h := congrArg Matrix.trace e
    rw [Matrix.trace_smul, Matrix.trace_mul_comm,smul_eq_mul] at h
    exact (mul_eq_zero.mp (show (k-1)*(M*D).trace=0 by linarith only [h])).resolve_left
      (sub_ne_zero.mpr hk.ne')
  have anti : D*M + M*D = M.trace • D := by
    simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.mul_apply] at tr t
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.mul_apply,
        Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Fin.zero_eta,Fin.mk_one] <;>
      linarith only [t,congrArg (fun a : ℝ => a*M 0 0) tr,congrArg (fun a : ℝ => a*M 1 1) tr,
        congrArg (fun a : ℝ => a*M 0 1) tr,congrArg (fun a : ℝ => a*M 1 0) tr]
  ext i j
  have a := congrArg (fun X : PlaneMatrix => X i j) anti
  have b := congrArg (fun X : PlaneMatrix => X i j) e
  simp only [Matrix.smul_apply,Matrix.add_apply,smul_eq_mul] at a b ⊢
  rw [div_mul_eq_mul_div,eq_div_iff (by linarith only [hk] : k + 1 ≠ 0)]
  linarith only [b,congrArg (fun x : ℝ => k*x) a]

private theorem npq_positive_row {F T A B C : PlaneMatrix}
    (nf : ∀ i j, 0 ≤ F i j) (nt : ∀ i j, 0 ≤ T i j) (nb : ∀ i j, 0 ≤ B i j)
    (ne : ∀ i j, T i j ≠ F i j)
    (hb : B.det ≠ 0) (sq : (T-F)*(T-F)=0)
    (df : (T-F)*F=(2:ℝ) • (F*(T-F))) (da : (T-F)*A=(3:ℝ) • (A*(T-F)))
    (eg : (T-F)*(B-A)=0) (cb : C-B=B-A) :
    ∃ q s h : ℝ, 0 < q ∧ 0 < s ∧ 0 < h ∧ 3*s=2*F.trace ∧ 4*h=3*A.trace ∧
      let row := fun (M : PlaneMatrix) (v : ℝ) =>
        M 0 0 + q*M 1 0 = v ∧ M 0 1 + q*M 1 1 = q*v
      row F s ∧ row T s ∧ row A h ∧ row B h ∧ row C h := by
  let D := T-F
  have d (i j) : D i j ≠ 0 := sub_ne_zero.mpr (ne i j)
  have tr : D.trace = 0 := by
    apply (mul_eq_zero.mp (show D 0 1 * D.trace = 0 by
      have e : (D*D) 0 1 = 0 := congrArg (fun X : PlaneMatrix => X 0 1) sq
      simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,Matrix.mul_apply] at e ⊢
      linarith only [e])).resolve_left (d 0 1)
  let q := D 0 1 / D 0 0
  let s := 2 * F.trace / (2+1)
  let h := 3 * A.trace / (3+1)
  have ts : 3*s=2*F.trace := by dsimp [s]; ring
  have th : 4*h=3*A.trace := by dsimp [h]; ring
  have sp : 0 < s := by
    have p : 0 < F 0 0 ∨ 0 < F 1 1 := by
      by_contra! bad
      simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply,D,Matrix.sub_apply] at tr
      exact ne 0 0 (by linarith only [tr,nt 0 0,nt 1 1,nf 0 0,bad.1,bad.2])
    simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply] at ts
    rcases p with p|p <;> linarith only [p,nf 0 0,nf 1 1,ts]
  have row {M : PlaneMatrix} {v : ℝ} (e : D*M=v • D) :
      M 0 0 + q*M 1 0 = v ∧ M 0 1 + q*M 1 1 = q*v := by
    have a := congrArg (fun X : PlaneMatrix => X 0 0) e
    have b := congrArg (fun X : PlaneMatrix => X 0 1) e
    simp only [Matrix.mul_apply,Fin.sum_univ_two,Matrix.smul_apply,smul_eq_mul] at a b
    dsimp only [q]
    constructor <;> field_simp [d 0 0] <;> linarith only [a,b]
  have f : D*F=s • D := npq_trace_row (by norm_num) tr df
  have a : D*A=h • D := npq_trace_row (by norm_num) tr da
  have t : D*T=s • D := by rw [←f,←sub_eq_zero,←mul_sub]; exact sq
  have b : D*B=h • D := by rw [←a,←sub_eq_zero,←mul_sub]; exact eg
  have c : D*C=h • D := by rw [←b,←sub_eq_zero,←mul_sub,cb]; exact eg
  have qp : 0 < q := by
    by_contra! n
    have neg := lt_of_le_of_ne n (div_ne_zero (d 0 1) (d 0 0))
    have u : s ≤ F 0 0 := by linarith only [(row f).1,mul_nonpos_of_nonpos_of_nonneg n (nf 1 0)]
    have v : s ≤ F 1 1 := by
      apply le_of_mul_le_mul_left _ (neg_pos.mpr neg)
      linarith only [(row f).2,nf 0 1]
    simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply] at ts
    linarith only [sp,ts,u,v]
  have hp : 0 < h := by
    by_contra! n
    have u : B 0 0 = 0 := by linarith only [(row b).1,nb 0 0,mul_nonneg qp.le (nb 1 0),n]
    have v : B 1 0 = 0 := by
      apply (mul_eq_zero.mp (show q * B 1 0 = 0 by
        linarith only [(row b).1,u,mul_nonneg qp.le (nb 1 0),n])).resolve_left qp.ne'
    exact hb (by simp [Matrix.det_fin_two,u,v])
  exact ⟨q,s,h,qp,sp,hp,ts,th,row f,row t,row a,row b,row c⟩


/-- The common line has mixed signs on a regular finite pair. Its quotient
has a strictly positive coordinate functional, shared by all five digits. -/
theorem strict_regular_finite_pair_positive_row (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (o : Fin 4) (pair : Fin 2 ↪ Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (hf : (localDigit I o .f).det ≠ 0) :
    let Q := componentMinor I pair
    ∃ q s h : ℝ, 0 < q ∧ 0 < s ∧ 0 < h ∧ 3*s=2*(Q .f).trace ∧ 4*h=3*(Q .d0).trace ∧
      let row := fun a (v : ℝ) =>
        Q a 0 0 + q*Q a 1 0 = v ∧ Q a 0 1 + q*Q a 1 1 = q*v
      row .f s ∧ row .t s ∧ row .d0 h ∧ row .d1 h ∧ row .d2 h := by
  let Q := componentMinor I pair
  let D := Q .t-Q .f
  obtain ⟨hb,ne⟩ := strict_finite_actual_pair_entries I hw h00 hs o pair hc outside finite
  have rel := componentMinor_linearRadix I o pair hc hw
  have inject {P M : PlaneMatrix} (e : P.mulVecLin=M.mulVecLin) : P=M :=
    Matrix.mulVec_injective (funext fun x=>LinearMap.congr_fun e x)
  have prod (P M : PlaneMatrix) : (P*M).mulVecLin=P.mulVecLin*M.mulVecLin := Matrix.mulVecLin_mul _ _
  have trans {a b c d : Sym}
      (e : (Q a).mulVecLin*(Q b).mulVecLin=(Q c).mulVecLin*(Q d).mulVecLin) :
      Q a*Q b=Q c*Q d :=
    inject (by simpa only [prod] using e)
  have R : RadixRelations (Q .f) (Q .t) (Q .d0) (Q .d1) (Q .d2) :=
    ⟨trans rel.f0,trans rel.f1,trans rel.f2,trans rel.t0,trans rel.t1,trans rel.t2⟩
  have det {a : Sym} (h : (localDigit I o a).det≠0) : (Q a).det≠0 :=
    fun z=>h ((twoState_local_det_minor I o pair hc a).trans z)
  have diff : D.mulVecLin=(Q .t).mulVecLin-(Q .f).mulVecLin :=
    LinearMap.ext fun x=>Matrix.sub_mulVec _ _ x
  have sq : D*D=0 := by
    apply inject
    rw [prod,diff,Matrix.mulVecLin_zero]
    exact nonpersistent_pair_binary_difference_square_zero I o pair hc finite
  have sep : D*Q .f*D=0 := by
    apply inject
    rw [prod,prod,diff,Matrix.mulVecLin_zero]
    have H := two_state_minor_word_zero_of_nonpersistent I o pair hc finite [true,false,true] (by decide)
    simpa only [DifferenceSpace.word_cons,DifferenceSpace.word_nil,if_true,Bool.false_eq_true,
      if_false,mul_one,mul_assoc] using H
  obtain ⟨N,_,dn,be,ce,nf,na,eg,_⟩ := regular_radix_nilpotent_translation R (det hf) (det hb) sq sep
  apply npq_positive_row (F:=Q .f) (T:=Q .t) (B:=Q .d1) (fun i j=>I.nonneg _ _ _) (fun i j=>I.nonneg _ _ _)
    (fun i j=>I.nonneg _ _ _) ne (det hb) sq _ _ eg (ce.trans be.symm)
  · rw [dn,mul_assoc,nf,mul_add, two_smul]
  · rw [dn,mul_assoc,na,mul_add,mul_add,←mul_assoc,R.f0]
    simp only [show (3:ℝ)=2+1 by norm_num,add_smul,two_smul,one_smul,←mul_assoc]


private theorem npq_weighted_column (I : MatrixInterp 4)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid pair)
    (a b : Sym) (hb : IsDigit b) (q v : ℝ)
    (row : componentMinor I pair a 0 0 + q*componentMinor I pair a 1 0 = v ∧
      componentMinor I pair a 0 1 + q*componentMinor I pair a 1 1 = q*v) :
    let link := fun d => leading I d (pair 0) (mid 0) + q * leading I d (pair 1) (mid 0)
    I.eval [a,b] (pair 0).castSucc (mid 0).castSucc +
      q * I.eval [a,b] (pair 1).castSucc (mid 0).castSucc =
      link a * leading I b (mid 0) (mid 0) + v * link b := by
  have m : ord.level (mid 0) = 1 := (ord.middle_iff _).mpr ⟨0,rfl⟩
  have l (i : Fin 2) : ord.level (pair i) = 2 := (ord.last_iff _).mpr ⟨i,rfl⟩
  have mp (i : Fin 2) : mid 0 ≠ pair i := by intro e; rw [e,l] at m; contradiction
  have col (i : Fin 2) :
      I.eval [a,b] (pair i).castSucc (mid 0).castSucc =
        leading I a (pair i) (mid 0) * leading I b (mid 0) (mid 0) +
        (componentMinor I pair a i 0 * leading I b (pair 0) (mid 0) +
          componentMinor I pair a i 1 * leading I b (pair 1) (mid 0)) := by
    have e := congrFun (congrFun (leading_eval I [a,b]) (pair i)) (mid 0)
    simp only [Matrix.submatrix_apply, List.map_cons, List.map_nil, List.prod_cons,
      List.prod_nil, mul_one] at e
    rw [e, Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ {mid 0,pair 0,pair 1})]
    · simp [mp,pair.injective.ne (by decide : (0:Fin 2) ≠ 1),componentMinor]
    · intro j _ n
      have h1 : ord.level j ≠ 1 := by
        intro e
        obtain ⟨k,rfl⟩ := (ord.middle_iff _).mp e
        fin_cases k
        exact n (by simp)
      have h2 : ord.level j ≠ 2 := by
        intro e
        obtain ⟨k,rfl⟩ := (ord.last_iff _).mp e
        fin_cases k <;> exact n (by simp)
      rw [ord.zero b hb _ _ (by omega),mul_zero]
  dsimp only
  rw [col,col]
  linarith only [congrArg (fun x : ℝ => x*leading I b (pair 0) (mid 0)) row.1,
    congrArg (fun x : ℝ => x*leading I b (pair 1) (mid 0)) row.2]

/-- The regular pair bounds the binary-zero diagonal of the t-zero
singleton feeding it. Equality forces the entire binary-zero link
to vanish. It also forces exactness of three radix inequalities
at both entries of that link. -/
theorem strict_finite_npq_regular_pair_bound (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid pair)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (hf : (localDigit I o .f).det ≠ 0)
    (z : leading I .t (mid 0) (mid 0) = 0)
    (z1 : leading I .d1 (mid 0) (mid 0) = 0)
    (z2 : leading I .d2 (mid 0) (mid 0) = 0) :
    let u := leading I .f (mid 0) (mid 0)
    let s := 2 * (componentMinor I pair .f).trace / 3
    u ≤ s ∧ (u=s → (∀ i, leading I .f (pair i) (mid 0) = 0) ∧
      (∀ k : Rule, k = .f0 ∨ k = .f2 ∨ k = .t1 → ∀ i,
        I.eval k.lhs (pair i).castSucc (mid 0).castSucc =
        I.eval k.rhs (pair i).castSucc (mid 0).castSucc) ∧
      ∃ q : ℝ, 0 < q ∧
        leading I .d1 (pair 0) (mid 0) + q * leading I .d1 (pair 1) (mid 0) =
        leading I .d2 (pair 0) (mid 0) + q * leading I .d2 (pair 1) (mid 0)) := by
  obtain ⟨q,s,h,qp,sp,hp,ts,_,f,t,a,b,c⟩ :=
    strict_regular_finite_pair_positive_row I hw h00 hs o pair hc outside finite hf
  let p := fun d => leading I d (mid 0) (mid 0)
  let L := fun d => leading I d (pair 0) (mid 0) + q * leading I d (pair 1) (mid 0)
  have nn (d : Sym) (i : Fin 2) : 0 ≤ leading I d (pair i) (mid 0) := I.nonneg _ _ _
  have n (d : Sym) : 0 ≤ L d := add_nonneg (nn d 0) (mul_nonneg qp.le (nn d 1))
  have kill {d : Sym} (zero : L d = 0) (i : Fin 2) : leading I d (pair i) (mid 0) = 0 := by
    dsimp only [L] at zero
    fin_cases i
    · change leading I d (pair 0) (mid 0) = 0
      linarith only [zero,nn d 0,mul_nonneg qp.le (nn d 1)]
    · exact (mul_eq_zero.mp (show q * leading I d (pair 1) (mid 0) = 0 by
        linarith only [zero,nn d 0,mul_nonneg qp.le (nn d 1)])).resolve_left qp.ne'
  have rad {k : Rule} {a b c d : Sym} {v w : ℝ}
      (lhs : k.lhs = [a,b]) (rhs : k.rhs = [c,d]) (bd : IsDigit b) (dd : IsDigit d)
      (av : componentMinor I pair a 0 0 + q*componentMinor I pair a 1 0 = v ∧
        componentMinor I pair a 0 1 + q*componentMinor I pair a 1 1 = q*v)
      (cw : componentMinor I pair c 0 0 + q*componentMinor I pair c 1 0 = w ∧
        componentMinor I pair c 0 1 + q*componentMinor I pair c 1 1 = q*w) :
      L c * p d + w * L d ≤ L a * p b + v * L b := by
    have e := add_le_add (hw k (pair 0).castSucc (mid 0).castSucc)
      (mul_le_mul_of_nonneg_left (hw k (pair 1).castSucc (mid 0).castSucc) qp.le)
    rw [lhs,rhs,npq_weighted_column I first mid pair ord _ _ bd q v av,
      npq_weighted_column I first mid pair ord _ _ dd q w cw] at e
    exact e
  have f0 := rad (k:=.f0) rfl rfl trivial trivial f a
  have f2 := rad (k:=.f2) rfl rfl trivial trivial f b
  have t1 := rad (k:=.t1) rfl rfl trivial trivial t c
  have t2 := rad (k:=.t2) rfl rfl trivial trivial t c
  change p .t = 0 at z
  change p .d1 = 0 at z1
  change p .d2 = 0 at z2
  simp only [z,z1,z2,mul_zero,zero_add] at f2 t1 t2
  have upper (su : s ≤ p .f) : L .f = 0 := by
    apply (mul_eq_zero.mp (show h * L .f = 0 by
      linarith only [f2,t1,mul_nonneg hp.le (n .f),mul_le_mul_of_nonneg_left su (n .d1),
        mul_le_mul_of_nonneg_left su (n .d2)])).resolve_left hp.ne'
  dsimp only
  rw [show 2 * (componentMinor I pair .f).trace / 3 = s by linarith only [ts]]
  constructor
  · by_contra! lt
    change s < p .f at lt
    have x := upper lt.le
    rw [x,mul_zero,zero_mul,add_zero,zero_add] at f0
    have no (d : Sym) (e : L d * p .f ≤ s * L d) : L d = 0 := by
      exact le_antisymm (le_of_mul_le_mul_left (by
        rw [mul_zero]; linarith only [e]) (sub_pos.mpr lt)) (n d)
    have v := no .d0 f0
    have sum : L .d1 + L .d2 ≤ 0 := by
      apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
      rw [mul_zero]
      linarith only [f2,t1,mul_nonneg hp.le (n .f)]
    have y : L .d1 = 0 := by linarith only [sum,n .d1,n .d2]
    have w : L .d2 = 0 := by linarith only [sum,n .d1,n .d2]
    have j : L .t = 0 := by
      rw [w,mul_zero] at t2
      exact le_antisymm (le_of_mul_le_mul_left (by rw [mul_zero]; exact t2) hp) (n .t)
    obtain ⟨d,hd,i,pos⟩ := (strict_leftmost_pair_adjacent_links I hw h00 hs first mid pair ord o hc).2
    have zero : L d = 0 := by
      cases d <;> first | exact x | exact j | exact v | exact y | exact w | exact hd.elim
    exact pos.ne' (kill zero i)
  · intro eq
    change p .f = s at eq
    have x := upper eq.ge
    rw [eq,x,mul_zero] at f2 t1
    have same : L .d1 = L .d2 := by
      apply mul_left_cancel₀ sp.ne'
      linarith only [f2,t1]
    refine ⟨kill x,?_,q,qp,same⟩
    let W := fun w => I.eval w (pair 0).castSucc (mid 0).castSucc +
      q * I.eval w (pair 1).castSucc (mid 0).castSucc
    have col := npq_weighted_column I first mid pair ord
    intro k hk
    have we : W k.lhs = W k.rhs := by
      rcases hk with rfl|rfl|rfl
      · dsimp only [W,Rule.lhs,Rule.rhs]
        rw [col .f .d0 trivial q s f,col .d0 .f trivial q h a]
        change L .f * p .d0 + s * L .d0 = L .d0 * p .f + h * L .f
        rw [x,eq]; ring
      · dsimp only [W,Rule.lhs,Rule.rhs]
        rw [col .f .d2 trivial q s f,col .d1 .f trivial q h b]
        change L .f * p .d2 + s * L .d2 = L .d1 * p .f + h * L .f
        rw [x,eq,same]; ring
      · dsimp only [W,Rule.lhs,Rule.rhs]
        rw [col .t .d1 trivial q s t,col .d2 .f trivial q h c]
        change L .t * p .d1 + s * L .d1 = L .d2 * p .f + h * L .f
        rw [x,z1,eq,same]; ring
    dsimp only [W] at we
    have zero := hw k (pair 0).castSucc (mid 0).castSucc
    have one := hw k (pair 1).castSucc (mid 0).castSucc
    intro i
    fin_cases i
    · apply le_antisymm _ zero
      linarith only [we,mul_le_mul_of_nonneg_left one qp.le]
    · apply le_antisymm _ one
      apply le_of_mul_le_mul_left _ qp
      linarith only [we,zero]

/-- Eliminate the middle binary scale from the sink inequality. When
the first binary scale reaches one, the two end binary scales alone
bound the middle trit-zero diagonal. -/
theorem strict_finite_npq_two_end_bound (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid pair)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (hf : (localDigit I o .f).det ≠ 0)
    (z : leading I .t (mid 0) (mid 0) = 0)
    (z1 : leading I .d1 (mid 0) (mid 0) = 0)
    (z2 : leading I .d2 (mid 0) (mid 0) = 0) :
    let n := leading I .f (first 0) (first 0)
    let s := 2 * (componentMinor I pair .f).trace / 3
    let v := leading I .d0 (mid 0) (mid 0)
    n * v ≤ max n s * max 1 n ∧ (1 ≤ n → v ≤ max n s) := by
  have bound := (strict_finite_npq_regular_pair_bound I hw h00 hs first mid pair ord
    o hc outside finite hf z z1 z2).1
  obtain ⟨h,t,_⟩ := strict_finite_npq_tZero_scales I hw h00 hs first mid pair ord o hc finite z z1
  let n := leading I .f (first 0) (first 0)
  let s := 2 * (componentMinor I pair .f).trace / 3
  let v := leading I .d0 (mid 0) (mid 0)
  have nn : 0 ≤ n := I.nonneg _ _ _
  have e : n * v ≤ max n s * max 1 n :=
    t.trans (mul_le_mul (max_le_max le_rfl bound) h (I.nonneg _ _ _) (nn.trans (le_max_left _ _)))
  refine ⟨e, fun hn => ?_⟩
  rw [max_eq_right hn,mul_comm (max n s)] at e
  exact le_of_mul_le_mul_left e (zero_lt_one.trans_le hn)

end LogicUnity.Lanes.AstraC4
#print axioms LogicUnity.Lanes.AstraC4.strict_regular_finite_pair_positive_row
#print axioms LogicUnity.Lanes.AstraC4.strict_finite_npq_regular_pair_bound

#print axioms LogicUnity.Lanes.AstraC4.strict_finite_npq_two_end_bound
