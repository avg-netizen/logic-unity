import LogicUnity.Lanes.AstraC4.NPQLine
import LogicUnity.Lanes.AstraC4.NonpersistentSingularForms
/-! Singular finite NPQ. The middle column is transverse to the pair image. -/
namespace LogicUnity.Lanes.AstraC4
open LogicUnity.TrackC LogicUnity.Lanes.AstraC2 LogicUnity.Lanes.AstraC3 Matrix Module

private abbrev Plane := Fin 2 → ℝ
private abbrev Act := Module.End ℝ Plane

private theorem npq_transverse (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    {first mid : Fin 1 ↪ Fin 4} {pair : Fin 2 ↪ Fin 4}
    (ord : ThreeComponentOrder I first mid pair)
    (a : Sym) (ha : IsDigit a) (zero : leading I a (mid 0) (mid 0) = 0)
    (L : Submodule ℝ Plane) (dim : finrank ℝ L = 1)
    (inc : (componentMinor I pair a).mulVecLin.range ≤ L) :
    (fun i => leading I a (pair i) (mid 0)) ∉ L := by
  intro bad
  let M := leading I a
  have m : ord.level (mid 0) = 1 := (ord.middle_iff _).mpr ⟨0,rfl⟩
  have n : ord.level (first 0) = 0 := (ord.first_iff _).mpr ⟨0,rfl⟩
  have p (i) : ord.level (pair i) = 2 := (ord.last_iff _).mpr ⟨i,rfl⟩
  have coords (j : Fin 4) (hj : j ≠ first 0) : j = mid 0 ∨ j ∈ Set.range pair := by
    have h0 : ord.level j ≠ 0 := by
      intro e
      obtain ⟨i,rfl⟩ := (ord.first_iff j).mp e
      exact hj (congrArg first (Subsingleton.elim _ _))
    by_cases h1 : ord.level j = 1
    · obtain ⟨i,rfl⟩ := (ord.middle_iff j).mp h1
      exact Or.inl (congrArg mid (Subsingleton.elim _ _))
    exact Or.inr ((ord.last_iff _).mp (by omega))
  obtain ⟨x,hx,nz⟩ : ∃ x ∈ L, x ≠ (0 : Plane) := by
    by_contra! h
    exact Submodule.one_le_finrank_iff.mp dim.ge (eq_bot_iff.mpr (fun x hx => h x hx))
  have span : Submodule.span ℝ {x} = L := by
    apply Submodule.eq_of_le_of_finrank_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hx)
    rw [finrank_span_singleton nz,dim]
  have cols (j) (hj : j ≠ first 0) : (fun i => M (pair i) j) ∈ L := by
    rcases coords j hj with rfl|⟨k,rfl⟩
    · exact bad
    · apply inc
      exact ⟨Pi.single k 1, Matrix.mulVec_single_one (componentMinor I pair a) k⟩
  have rep (j) : ∃ c : ℝ, j ≠ first 0 → c • x = fun i => M (pair i) j := by
    by_cases hj : j = first 0
    · exact ⟨0,fun h => (h hj).elim⟩
    obtain ⟨c,h⟩ := Submodule.mem_span_singleton.mp (span.symm ▸ cols j hj :
      (fun i => M (pair i) j) ∈ Submodule.span ℝ {x})
    exact ⟨c,fun _ => h⟩
  choose d hd using rep
  let y := Function.extend pair x (fun _ => 0)
  let A : Matrix (Fin 4) (Fin 2) ℝ := fun i => ![M i (first 0), y i]
  let B : Matrix (Fin 2) (Fin 4) ℝ := ![fun j => if j = first 0 then 1 else 0,
    fun j => if j = first 0 then 0 else d j]
  have fact : A * B = M := by
    ext i j
    by_cases hj : j = first 0
    · simp [A,B,Matrix.mul_apply,Fin.sum_univ_two,hj]
    simp [A,B,Matrix.mul_apply,Fin.sum_univ_two,hj]
    by_cases hi : i ∈ Set.range pair
    · obtain ⟨k,rfl⟩ := hi
      rw [show y (pair k) = x k from pair.injective.extend_apply _ _ _,mul_comm]
      exact congrFun (hd j hj) k
    have yz : y i = 0 := by unfold y Function.extend; exact dif_neg hi
    rw [yz,zero_mul]
    symm
    have low := mt (ord.last_iff i).mp hi
    rcases coords j hj with rfl|⟨k,rfl⟩
    · by_cases e : ord.level i = 1
      · obtain ⟨k,rfl⟩ := (ord.middle_iff i).mp e
        fin_cases k
        exact zero
      exact ord.zero a ha _ _ (by omega)
    exact ord.zero a ha _ _ (by have := p k; omega)
  have lower : 3 ≤ M.rank := strict_rank_ge_three I hw h00 hs ha
  have upper : M.rank ≤ 2 := by
    rw [←fact]
    exact (Matrix.rank_mul_le_left _ _).trans (by simpa using A.rank_le_card_width)
  omega

private theorem scale_trace (F : Matrix (Fin 2) (Fin 2) ℝ) (b : Basis (Fin 2) ℝ Plane) :
    F.trace = (LinearMap.toMatrixAlgEquiv b F.mulVecLin).trace := by
  change F.trace = (LinearMap.toMatrix b b F.mulVecLin).trace
  rw [←LinearMap.trace_eq_matrix_trace,LinearMap.trace_eq_matrix_trace ℝ (Pi.basisFun ℝ (Fin 2))]
  simp [Matrix.trace,Fin.sum_univ_two]

private theorem scale_bound {X : Act} {u s : ℝ} {c : Plane}
    (up : 0 < u) (sn : 0 ≤ s) (cn : 0 ≤ c) (ne : c ≠ 0)
    (mono : Monotone X) (sq : X*X = (s*s) • X)
    (lower : (u*u) • c ≤ X c) :
    u ≤ s ∧ (u = s → X (X c - (u*u) • c) = 0) := by
  have top := mono lower
  rw [map_smul,←Module.End.mul_apply,sq,LinearMap.smul_apply] at top
  constructor
  · obtain ⟨i,hi⟩ : ∃ i, 0 < c i := by
      by_contra! h
      exact ne (le_antisymm h cn)
    have pos : 0 < X c i := (mul_pos (mul_pos up up) hi).trans_le (lower i)
    have b : u*u ≤ s*s := le_of_mul_le_mul_right (top i) pos
    nlinarith only [b,sn,up]
  · intro e
    rw [map_sub,map_smul,←Module.End.mul_apply,sq,LinearMap.smul_apply,e,sub_self]

private theorem npq_col (I : MatrixInterp 4)
    {first mid : Fin 1 ↪ Fin 4} {pair : Fin 2 ↪ Fin 4}
    (ord : ThreeComponentOrder I first mid pair)
    (a b : Sym) (hb : IsDigit b) (i : Fin 2) :
    I.eval [a,b] (pair i).castSucc (mid 0).castSucc =
      leading I a (pair i) (mid 0) * leading I b (mid 0) (mid 0) +
       (componentMinor I pair a).mulVecLin (fun j => leading I b (pair j) (mid 0)) i := by
  have m : ord.level (mid 0) = 1 := (ord.middle_iff _).mpr ⟨0,rfl⟩
  have l (j : Fin 2) : ord.level (pair j) = 2 := (ord.last_iff _).mpr ⟨j,rfl⟩
  have mp (j : Fin 2) : mid 0 ≠ pair j := by intro e; rw [e,l] at m; contradiction
  have e := congrFun (congrFun (leading_eval I [a,b]) (pair i)) (mid 0)
  simp only [Matrix.submatrix_apply,List.map_cons,List.map_nil,List.prod_cons,
    List.prod_nil,mul_one] at e
  rw [e, Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ {mid 0,pair 0,pair 1})]
  · simp [mp,pair.injective.ne (by decide : (0:Fin 2) ≠ 1),componentMinor,Matrix.mulVec,
      dotProduct,Fin.sum_univ_two]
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

private theorem scale_forms (F T C : Act) (b : Basis (Fin 2) ℝ Plane)
    (f t a : ℝ) (fn : f ≠ 0) (cn : C ≠ 0)
    (df : LinearMap.toMatrixAlgEquiv b F = !![f,0;0,0])
    (forms : let M := LinearMap.toMatrixAlgEquiv b
      (M T = !![f,t;0,0] ∧ M C = !![a,0;0,a]) ∨
      (M T = !![f,0;t,0] ∧ M C = !![a,0;t*a/f,0])) :
    let X := T*F
    X*X = (f*f) • X ∧
      ((Function.Injective C ∧ (T-F)*F=0) ∨
       (C.range ≤ T.range ∧ F*X = (f*f) • F ∧ T*X = (f*f) • T)) := by
  let M := LinearMap.toMatrixAlgEquiv b
  change M F = _ at df
  dsimp only
  rcases forms with ⟨dt,dc⟩|⟨dt,dc⟩
  · change M T = !![f,t;0,0] at dt
    have scalar : C = a • (1 : Act) := by
      apply M.injective
      rw [map_smul,map_one,dc]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have an : a ≠ 0 := by intro h; exact cn (by rw [scalar,h,zero_smul])
    refine ⟨?_,Or.inl ⟨?_,?_⟩⟩
    · apply M.injective
      simp only [map_mul,map_smul,dt,df]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
    · rw [scalar]
      exact fun _ _ h => smul_right_injective _ an h
    · apply M.injective
      rw [map_mul,map_sub,map_zero,dt,df]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]
  · change M T = !![f,0;t,0] at dt
    have scalar : C = (a/f) • T := by
      apply M.injective
      rw [dc,map_smul,dt]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> field_simp
    refine ⟨?_,Or.inr ⟨?_,?_,?_⟩⟩
    · apply M.injective
      simp only [map_mul,map_smul,dt,df]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two]; ring
    · rw [scalar]
      rintro x ⟨y,rfl⟩
      exact T.range.smul_mem _ (LinearMap.mem_range_self _ _)
    all_goals
      apply M.injective
      simp only [map_mul,map_smul,dt,df]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply,Fin.sum_univ_two] <;> ring

private theorem scale_no_kernel {F T : Matrix (Fin 2) (Fin 2) ℝ}
    (nf : ∀ i j, 0 ≤ F i j) (nt : ∀ i j, 0 ≤ T i j)
    (ne : ∀ i j, T i j ≠ F i j)
    (x : Plane) (n : 0 ≤ x) (f : F.mulVecLin x = 0) (t : T.mulVecLin x = 0) : x = 0 := by
  funext j
  by_contra hj
  have kill (A : Matrix (Fin 2) (Fin 2) ℝ) (na : ∀ i k, 0 ≤ A i k)
      (z : A.mulVecLin x = 0) : A 0 j = 0 := by
    have e : ∑ k, A 0 k * x k = 0 := congrFun z 0
    exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (na 0 k) (n k))).mp e j (Finset.mem_univ j))).resolve_right hj
  exact ne 0 j ((kill T nt t).trans (kill F nf f).symm)

set_option maxHeartbeats 900000 in
/-- On a singular pair the binary trace is the scale. Equality forces
the upper singular form, in which a binary on the right kills the difference. -/
theorem strict_finite_npq_singular_pair_bound (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid pair)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (hf : (localDigit I o .f).det = 0)
    (z : leading I .t (mid 0) (mid 0) = 0)
    (z1 : leading I .d1 (mid 0) (mid 0) = 0)
    (z2 : leading I .d2 (mid 0) (mid 0) = 0) :
    let F := componentMinor I pair .f
    let T := componentMinor I pair .t
    let u := leading I .f (mid 0) (mid 0)
    u ≤ F.trace ∧ (u = F.trace → (T.mulVecLin - F.mulVecLin)*F.mulVecLin = 0) ∧
      (fun i => leading I .t (pair i) (mid 0)) ∉ T.mulVecLin.range ∧
      (fun i => leading I .d2 (pair i) (mid 0)) ≠ 0 := by
  let Q := fun d => (componentMinor I pair d).mulVecLin
  let F := Q .f
  let T := Q .t
  let C := Q .d2
  let X := T*F
  let L := fun d i => leading I d (pair i) (mid 0)
  let u := leading I .f (mid 0) (mid 0)
  obtain ⟨_,ne⟩ := strict_finite_actual_pair_entries I hw h00 hs o pair hc outside finite
  have ns := strict_actual_pair_nonmatching I hw h00 hs o pair hc outside
  obtain ⟨b,f,t,a,fn,_,df,forms⟩ :=
    nonpersistent_singular_pair_forms I hw h00 hs o pair hc hf finite ns
  have tr : (componentMinor I pair .f).trace = f := by
    dsimp only at df
    rw [scale_trace _ b,df]
    simp [Matrix.trace,Fin.sum_univ_two]
  have sn : 0 ≤ f := by
    rw [←tr,Matrix.trace,Fin.sum_univ_two]
    exact add_nonneg (I.nonneg _ _ _) (I.nonneg _ _ _)
  have up : 0 < u := by
    have h := (strict_leftmost_pair_singleton_pattern I hw h00 hs first mid pair ord o hc).2
    rw [z] at h
    exact lt_of_le_of_ne (I.nonneg _ _ _) h
  have cn : C ≠ 0 := by
    intro zero
    have h : 1 ≤ finrank ℝ C.range := twoState_strict_minor_rank_ge_one I o pair hc hw h00 hs trivial
    simp [zero] at h
  obtain ⟨sq,alt⟩ := scale_forms F T C b f t a fn cn df
    (forms.imp (fun h => ⟨h.1,h.2.2.2⟩) (fun h => ⟨h.1,h.2.2.2⟩))
  have ht : (localDigit I o .t).det = 0 := by
    by_contra nz
    exact finite (persistent_of_exactly_one_singular_binary_minor I hw h00 hs o pair hc
      (Or.inl ⟨hf,nz⟩))
  have dim : finrank ℝ T.range = 1 := twoState_strict_singular_minor_rank_one I o pair hc hw h00 hs trivial ht
  have yt : L .t ∉ T.range := npq_transverse I hw h00 hs ord .t trivial z _ dim le_rfl
  have n (d) : 0 ≤ L d := fun _ => I.nonneg _ _ _
  have mono (d) : Monotone (Q d) := by
    intro v w le i
    change ∑ j, componentMinor I pair d i j * v j ≤ ∑ j, componentMinor I pair d i j * w j
    apply Finset.sum_le_sum; intro j _; exact mul_le_mul_of_nonneg_left (le j) (I.nonneg d (pair i).castSucc (pair j).castSucc)
  have nn (d e) : 0 ≤ Q d (L e) := (map_zero (Q d)).symm.le.trans (mono d (n e))
  have rad (a c d e : Sym) (k : Rule) (lhs : k.lhs = [a,c]) (rhs : k.rhs = [d,e])
      (dc : IsDigit c) (de : IsDigit e) (zc : leading I c (mid 0) (mid 0) = 0) (i) :
      L d i * leading I e (mid 0) (mid 0) + Q d (L e) i ≤ Q a (L c) i := by
    have h := hw k (pair i).castSucc (mid 0).castSucc
    rw [lhs,rhs,npq_col I ord _ _ dc,npq_col I ord _ _ de,zc,mul_zero,zero_add] at h
    exact h
  have fc : u • L .d1 ≤ F (L .d2) := by
    intro i
    change u * L .d1 i ≤ _
    rw [mul_comm]
    exact (le_add_of_nonneg_right (nn .d1 .f i)).trans (rad _ _ _ _ .f2 rfl rfl trivial trivial z2 i)
  have tb : u • L .d2 ≤ T (L .d1) := by
    intro i
    change u * L .d2 i ≤ _
    rw [mul_comm]
    exact (le_add_of_nonneg_right (nn .d2 .f i)).trans (rad _ _ _ _ .t1 rfl rfl trivial trivial z1 i)
  have nz : L .d2 ≠ 0 := by
    intro h
    rcases alt with ⟨inj,_⟩|⟨inc,_⟩
    · apply yt
      have e : C (L .t) = 0 := by
        apply le_antisymm _ (nn .d2 .t)
        intro i
        have k := rad _ _ _ _ .t2 rfl rfl trivial trivial z2 i
        rw [z,mul_zero,zero_add,h,map_zero] at k
        exact k
      rw [inj (e.trans (map_zero C).symm)]
      exact T.range.zero_mem
    exact npq_transverse I hw h00 hs ord .d2 trivial z2 _ dim inc (by change L .d2 ∈ T.range; rw [h]; exact T.range.zero_mem)
  have lower : (u*u) • L .d2 ≤ X (L .d2) := by
    have k : T (u • L .d1) ≤ T (F (L .d2)) := mono .t fc
    rw [map_smul] at k
    rw [mul_smul]
    exact (smul_le_smul_of_nonneg_left tb up.le).trans k
  obtain ⟨bound,eq⟩ := scale_bound (X:=X) up sn (n .d2) nz (fun _ _ e => mono .t (mono .f e)) sq lower
  dsimp only
  rw [tr]
  refine ⟨bound,fun h => ?_,yt,nz⟩
  rcases alt with ⟨_,kill⟩|⟨inc,fx,tx⟩
  · exact kill
  let v := X (L .d2) - (u*u) • L .d2
  have kill (A : Act) (e : A * X = (f*f) • A) : A v = 0 := by
    have k := LinearMap.congr_fun e v
    change A (X v) = (f*f) • A v at k
    have q : X v = 0 := eq h
    rw [q,map_zero] at k
    exact (smul_eq_zero.mp k.symm).resolve_left (mul_ne_zero fn fn)
  have van := scale_no_kernel (fun i j => I.nonneg _ _ _) (fun i j => I.nonneg _ _ _)
    ne v (sub_nonneg.mpr lower) (kill F fx) (kill T tx)
  have mem : (u*u) • L .d2 ∈ T.range := by
    rw [←sub_eq_zero.mp van]
    exact LinearMap.mem_range_self T _
  exact (npq_transverse I hw h00 hs ord .d2 trivial z2 _ dim inc
    ((T.range.smul_mem_iff (mul_ne_zero up.ne' up.ne')).mp mem)).elim


/-- Both end bounds for every finite NPQ pair, including singular binaries. -/
theorem strict_finite_npq_uniform_bound (I : MatrixInterp 4)
    (hw : I.WeaklyOrients) (h00 : ∀ a,1≤I.mat a 0 0) {r : Rule} (hs : I.StrictlyOrients r)
    (first mid : Fin 1 ↪ Fin 4) (pair : Fin 2 ↪ Fin 4)
    (ord : ThreeComponentOrder I first mid pair)
    (o : Fin 4) (hc : ∀ i, InClass I o i ↔ i∈Set.range pair)
    (outside : ∀ i, i∉Set.range pair → ∀ j, InClass I i j → i=j)
    (finite : ¬ (∀ k : ℕ, ∃ w : List Bool, k ≤ w.count true ∧
      bitTerm (localDigit I o .f) (localDigit I o .t - localDigit I o .f) w ≠ 0))
    (z : leading I .t (mid 0) (mid 0) = 0)
    (z1 : leading I .d1 (mid 0) (mid 0) = 0)
    (z2 : leading I .d2 (mid 0) (mid 0) = 0) :
    let n := leading I .f (first 0) (first 0)
    let u := leading I .f (mid 0) (mid 0)
    let v := leading I .d0 (mid 0) (mid 0)
    let tr := (componentMinor I pair .f).trace
    let s := if (localDigit I o .f).det = 0 then tr else 2 * tr / 3
    u ≤ s ∧ n * v ≤ max n s * max 1 n ∧ (1 ≤ n → v ≤ max n s) := by
  dsimp only
  by_cases hf : (localDigit I o .f).det = 0
  · rw [if_pos hf]
    have bound := (strict_finite_npq_singular_pair_bound I hw h00 hs first mid pair ord
      o hc outside finite hf z z1 z2).1
    obtain ⟨h,t,_⟩ := strict_finite_npq_tZero_scales I hw h00 hs first mid pair ord o hc finite z z1
    let n := leading I .f (first 0) (first 0)
    let s := (componentMinor I pair .f).trace
    let v := leading I .d0 (mid 0) (mid 0)
    have nn : 0 ≤ n := I.nonneg _ _ _
    have e : n * v ≤ max n s * max 1 n :=
      t.trans (mul_le_mul (max_le_max le_rfl bound) h (I.nonneg _ _ _) (nn.trans (le_max_left _ _)))
    refine ⟨bound,e,fun hn => ?_⟩
    rw [max_eq_right hn,mul_comm (max n s)] at e
    exact le_of_mul_le_mul_left e (zero_lt_one.trans_le hn)
  rw [if_neg hf]
  exact ⟨(strict_finite_npq_regular_pair_bound I hw h00 hs first mid pair ord
      o hc outside finite hf z z1 z2).1,
    strict_finite_npq_two_end_bound I hw h00 hs first mid pair ord o hc outside finite hf z z1 z2⟩

end LogicUnity.Lanes.AstraC4

#print axioms LogicUnity.Lanes.AstraC4.strict_finite_npq_singular_pair_bound
#print axioms LogicUnity.Lanes.AstraC4.strict_finite_npq_uniform_bound
