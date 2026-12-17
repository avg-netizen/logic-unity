import LogicUnity.CrossRepo.DotCompilerOmegaLimit

/-! Reflect a finite signed slice of the limit block into a sufficiently
late finite block containing a smaller native pair. No finite level cap. -/
namespace LogicUnity.CrossRepo.DotCompilerFiniteStrip

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnCanonicalValueLimit RnKappaIndex RnCodedMinima RnGeneralCoreHierarchy
open RnCarlsonRecurrence RnSerialCalibration RnTopPointUnconditional RnRootsEps
open DotCompilerSerialAll DotCompilerEpsilonAlphabet DotCompilerEpsCnfIndex DotCompilerInverse DotCompilerOmegaPower
open DotCompilerSeedSupply DotCompilerNextPair DotCompilerEpsilonSuccessor
open DotCompilerOmegaLimit
open scoped Ordinal
set_option maxRecDepth 2400
private abbrev O := Ordinal.{0}
variable {rows : Rows} {E : O}

private def Atoms (rows : Rows) (x y x' y' : O) : Prop :=
  (x≤y ↔ x'≤y') ∧ (rows 1 x y ↔ rows 1 x' y') ∧ (rows 2 x y ↔ rows 2 x' y')

private theorem Atoms.trans {x y x' y' x'' y'' : O}
    (a : Atoms rows x y x' y') (b : Atoms rows x' y' x'' y'') : Atoms rows x y x'' y'' :=
  ⟨a.1.trans b.1,a.2.1.trans b.2.1,a.2.2.trans b.2.2⟩

private theorem Atoms.refl {x y : O} : Atoms rows x y x y := ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

private theorem atoms_for_reverse (hR : presents (· ≤ 2) false rows)
    {x y x' y' : O} (h : y < x) (h' : y'<x') : Atoms rows x y x' y' :=
  ⟨iff_of_false h.not_ge h'.not_ge,iff_of_false
    (fun q => h.not_ge (presented_row_le hR (by decide) q))
    (fun q => h'.not_ge (presented_row_le hR (by decide) q)),
    iff_of_false (fun q => h.not_ge (presented_row_le hR le_rfl q))
      (fun q => h'.not_ge (presented_row_le hR le_rfl q))⟩

private theorem atoms_diag (hR : presents (· ≤ 2) false rows) (x y : O) :
    Atoms rows x x y y :=
  ⟨iff_of_true le_rfl le_rfl,iff_of_true (rows_refl hR one_pos (by decide) _)
    (rows_refl hR one_pos (by decide) _),iff_of_true (rows_refl hR two_pos le_rfl _)
    (rows_refl hR two_pos le_rfl _)⟩

private theorem cross_to_later (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    {k : ℕ} (_hk : 1 ≤ k) {u y : O} (hu : u<E*(k:O))
    (hy : E*(k:O) ≤ y) (r : rows 1 (E*(k:O)) y) :
    (rows 1 u y ↔ rows 1 u (E*(k:O))) ∧ ¬ rows 2 u y := by
  have cmp : rows 1 u y ↔ rows 1 u (E*(k:O)) :=
    ⟨fun h => RnUpperWitness.rows1_between' hR hu.le hy h,
    fun h => RnUpperWitness.rows1_trans' hR h r⟩
  refine ⟨cmp,?_⟩
  intro h
  have one := rows2_rows1 hR h
  obtain ⟨j,hj,rfl⟩ := D.reacher_eq hR hu le_rfl (D.hYmul_nat u hu)
    (hu.trans (D.mul_nat_lt_omega k)) (cmp.1 one)
  exact D.root_noRow2 hR hj (hu.trans_le hy)
    (fun z hz hz' => RnUpperWitness.rows1_between' hR hz hz'.le one) h

private noncomputable def clip (E e : O) (K : ℕ) (z : O) : O :=
  if z < E*ω then z else if z<E*ω+E then E*(K:O)+(e*ω+(z-E*ω))
    else E*(K:O)+(e*ω+e+(z-(E*ω+E)))

private inductive Fits (E e : O) (K j : ℕ) : O → Prop
  | low {z} : z<E*(K:O) → Fits E e K j z
  | middle {d} : d<e → Fits E e K j (E*ω+d)
  | last {r : ℕ} : r ≤ j → Fits E e K j (E*ω+E+(r:O))

private theorem clip_low (D : Data rows E) (K : ℕ) {z e : O} (h : z<E*(K:O)) :
    clip E e K z = z :=
  if_pos (h.trans (D.mul_nat_lt_omega K))

private theorem clip_middle (K : ℕ) {e d : O} (h : d<e) (he : e<E) :
    clip E e K (E*ω+d) = E*(K:O)+(e*ω+d) := by
  rw [clip,if_neg (not_lt_of_ge le_self_add),if_pos ((add_lt_add_iff_left _).2 (h.trans he)),
    Ordinal.add_sub_cancel]

private theorem clip_last (K : ℕ) (e : O) (r : ℕ) :
    clip E e K (E*ω+E+(r:O)) = E*(K:O)+(e*ω+e+(r:O)) := by
  rw [clip,if_neg (not_lt_of_ge (le_self_add.trans le_self_add)),
    if_neg (not_lt_of_ge le_self_add),Ordinal.add_sub_cancel]

private theorem clip_bound (D : Data rows E) {e : O} {K j : ℕ}
    (hr : e*ω+e+(j:O) < E) {z : O} (hz : Fits E e K j z) : clip E e K z < E*ω := by
  have hy : e*ω+e < E := le_self_add.trans_lt hr
  have he : e < E := le_add_self.trans_lt hy
  cases hz with
  | low h => rw [clip_low D K h]; exact h.trans (D.mul_nat_lt_omega K)
  | middle h =>
    rw [clip_middle K h he]
    exact (((add_lt_add_iff_left _).2 (((add_lt_add_iff_left _).2 h).trans hy)).trans_eq
      (eps_mul_succ' E K).symm).trans (D.mul_nat_lt_omega (K+1))
  | @last r h =>
    rw [clip_last]
    have le : (r:O) ≤ (j:O) := by exact_mod_cast h
    have h' := ((add_le_add_iff_left (e*ω+e)).2 le).trans_lt hr
    exact (((add_lt_add_iff_left _).2 h').trans_eq
      (eps_mul_succ' E K).symm).trans (D.mul_nat_lt_omega (K+1))

private theorem Data.noTargetSucc (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    (A : AvoidSupply rows E) : ¬ rows 1 (E*ω+E) (E*ω+E+1) := by
  have H : E*ω < E*ω+E := lt_add_pos _ D.pos
  refine RnSigmaExactUnconditional.not_rows1_succ_of_least_rowTwo hR H
    (pair_of_cover_supply hR D A) ?_
  intro z hz hze
  have eq := Ordinal.add_sub_cancel_of_le hz.le
  have dp : 0 < z-E*ω := (add_lt_add_iff_left _).1 (by rwa [add_zero,eq])
  have de : z-E*ω < E := (add_lt_add_iff_left _).1 (eq ▸ hze)
  exact eq ▸ D.noBefore hR A _ de dp

private theorem terminal_no1 (hR : presents (· ≤ 2) false rows)
    (D : Data rows E) (A : AvoidSupply rows E) {r s : ℕ} (hrs : r<s) :
    ¬ rows 1 (E*ω+E+(r:O)) (E*ω+E+(s:O)) := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp only [Nat.cast_zero,add_zero]
    intro h
    have H : (1:O) ≤ (s:O) := by exact_mod_cast (show 1≤s by omega)
    exact Data.noTargetSucc hR D A
      (RnUpperWitness.rows1_between' hR le_self_add ((add_le_add_iff_left _).2 H) h)
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
    have lh : E*ω+E+((n+1:ℕ):O) < E*ω+E+(s:O) :=
      (add_lt_add_iff_left _).2 (by exact_mod_cast hrs)
    simp only [Nat.cast_succ,←add_assoc] at lh ⊢
    exact not_rows1_succ hR lh

private theorem stripAtoms (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    (A : AvoidSupply rows E) {e : O} (De : Data rows e) (Ae : AvoidSupply rows e)
    (r s : ℕ) :
    Atoms rows (E*ω+E+(r:O)) (E*ω+E+(s:O)) (e*ω+e+(r:O)) (e*ω+e+(s:O)) := by
  rcases lt_trichotomy r s with h | rfl | h
  · have hO : (r:O)<(s:O) := by exact_mod_cast h
    have r1 := terminal_no1 hR D A h
    have r2 := terminal_no1 hR De Ae h
    exact ⟨iff_of_true ((add_lt_add_iff_left _).2 hO).le ((add_lt_add_iff_left _).2 hO).le,
      iff_of_false r1 r2,iff_of_false (fun x => r1 (rows2_rows1 hR x)) (fun x => r2 (rows2_rows1 hR x))⟩
  · exact atoms_diag hR _ _
  · have hO : (s:O)<(r:O) := by exact_mod_cast h
    exact atoms_for_reverse hR ((add_lt_add_iff_left _).2 hO) ((add_lt_add_iff_left _).2 hO)

private theorem clip_type (hR : presents (· ≤ 2) false rows)
    (D : Data rows E) (A : AvoidSupply rows E) {e : O} (De : Data rows e)
    (Ae : AvoidSupply rows e) {K j : ℕ} (hK : 1 ≤ K) (hr : e*ω+e+(j:O) < E)
    (hBig : rows 1 (E*ω) (E*ω+E+(j:O)))
    (hSmall : rows 1 (e*ω) (e*ω+e+(j:O)))
    {u v : O} (hu : Fits E e K j u) (hv : Fits E e K j v) :
    Atoms rows u v (clip E e K u) (clip E e K v) := by
  let H := E*(K:O)
  let X := E*ω
  let Y := X+E
  let x := e*ω
  let y := x+e
  have hE : y < E := le_self_add.trans_lt hr
  have he : e < E := le_add_self.trans_lt hE
  have rEY : rows 1 H (Y+(j:O)) :=
    RnUpperWitness.rows1_trans' hR (D.chain_omega hR hK) hBig
  have pairE : rows 2 X Y := pair_of_cover_supply hR D A
  have paire : rows 2 x y := pair_of_cover_supply hR De Ae
  have cross {a z o : O} (ha : a < H) (hz : X≤z) (hzY : z≤Y+(j:O)) (ho : o < E) :
      Atoms rows a z a (H+o) := by
    have r := RnUpperWitness.rows1_between' hR ((D.mul_nat_lt_omega K).le.trans hz) hzY rEY
    have p := cross_to_later hR D hK ha ((D.mul_nat_lt_omega K).le.trans hz) r
    have q := cross_to_later hR D hK ha le_self_add ((D.blocks hR K hK).2 _ ho)
    exact ⟨iff_of_true ((ha.trans (D.mul_nat_lt_omega K)).le.trans hz) (ha.le.trans le_self_add),
      p.1.trans q.1.symm,iff_of_false p.2 q.2⟩
  have shiftHigh {a b : O} (hap : 0<a) (hab : a≤b) : Atoms rows a b (H+a) (H+b) := by
    have h := D.shift_pos hR hK hap hab
    exact ⟨(add_le_add_iff_left _).symm,h.1.symm,h.2.symm⟩
  have monot (r : ℕ) (h : r≤j) : y+(r:O)<E :=
    ((add_le_add_iff_left y).2 (by exact_mod_cast h)).trans_lt hr
  have tailEnd {d : O} (hd : d<e) {r : ℕ} (hj : r≤j) :
      Atoms rows (X+d) (Y+(r:O)) (x+d) (y+(r:O)) := by
    refine ⟨iff_of_true (((add_le_add_iff_left _).2 (hd.trans he).le).trans le_self_add)
      (((add_le_add_iff_left _).2 hd.le).trans le_self_add),?_⟩
    rcases eq_zero_or_pos d with rfl | h
    · simp only [add_zero]
      have h1 : rows 1 X (Y+(r:O)) := RnUpperWitness.rows1_between' hR
        (le_self_add.trans le_self_add) ((add_le_add_iff_left _).2 (by exact_mod_cast hj)) hBig
      have h2 : rows 1 x (y+(r:O)) := RnUpperWitness.rows1_between' hR
        (le_self_add.trans le_self_add) ((add_le_add_iff_left _).2 (by exact_mod_cast hj)) hSmall
      refine ⟨iff_of_true h1 h2,?_⟩
      rcases Nat.eq_zero_or_pos r with rfl | hr0
      · simpa only [Nat.cast_zero,add_zero] using iff_of_true pairE paire
      · obtain ⟨r,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr0.ne'
        simp only [Nat.cast_succ,←add_assoc]
        exact iff_of_false
          (RnSigmaExactUnconditional.not_rows2_succ_right hR
            ((lt_add_pos X D.pos).trans_le (le_self_add.trans le_self_add)))
          (RnSigmaExactUnconditional.not_rows2_succ_right hR
            ((lt_add_pos x De.pos).trans_le (le_self_add.trans le_self_add)))
    · have t : ¬ rows 1 (X+d) (Y+(r:O)) := fun p =>
        Data.interior_not_to_end hR D A h (hd.trans he)
          (RnUpperWitness.rows1_between' hR ((add_le_add_iff_left _).2 (hd.trans he).le) le_self_add p)
      have t' : ¬ rows 1 (x+d) (y+(r:O)) := fun p =>
        Data.interior_not_to_end hR De Ae h hd
          (RnUpperWitness.rows1_between' hR ((add_le_add_iff_left _).2 hd.le) le_self_add p)
      exact ⟨iff_of_false t t',
        iff_of_false (fun r => t (rows2_rows1 hR r)) (fun r => t' (rows2_rows1 hR r))⟩
  cases hu with
  | low hu =>
    cases hv with
    | low hv => rw [clip_low D _ hu,clip_low D _ hv]; exact Atoms.refl
    | middle hv =>
      rw [clip_low D _ hu,clip_middle _ hv he]
      exact cross hu le_self_add (((add_le_add_iff_left _).2 (hv.trans he).le).trans le_self_add)
        (((add_lt_add_iff_left _).2 hv).trans hE)
    | last h =>
      rw [clip_low D _ hu,clip_last]
      exact cross hu (le_self_add.trans le_self_add)
        ((add_le_add_iff_left _).2 (by exact_mod_cast h)) (monot _ h)
  | middle hu =>
    rename_i d
    cases hv with
    | low hv =>
      rw [clip_middle _ hu he,clip_low D _ hv]
      exact atoms_for_reverse hR ((hv.trans (D.mul_nat_lt_omega K)).trans_le le_self_add)
        (hv.trans_le le_self_add)
    | middle hv =>
      rename_i f
      rw [clip_middle _ hu he,clip_middle _ hv he]
      rcases le_or_gt d f with hd | hd
      · have ht := positiveTailIso hR D A De Ae he d f hd hv
        exact Atoms.trans ⟨(add_le_add_iff_left _).trans (add_le_add_iff_left _).symm,ht.1,ht.2⟩
          (shiftHigh (De.one_lt_mul_omega.le.trans_lt' zero_lt_one |>.trans_le le_self_add)
            ((add_le_add_iff_left _).2 hd))
      · exact atoms_for_reverse hR ((add_lt_add_iff_left _).2 hd)
          ((add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 hd))
    | last h =>
      rw [clip_middle _ hu he,clip_last]
      exact (tailEnd hu h).trans (shiftHigh (zero_lt_one.trans De.one_lt_mul_omega |>.trans_le le_self_add)
        (((add_le_add_iff_left _).2 hu.le).trans le_self_add))
  | @last r h =>
    cases hv with
    | low hv =>
      rw [clip_last,clip_low D _ hv]
      exact atoms_for_reverse hR ((hv.trans (D.mul_nat_lt_omega K)).trans_le (le_self_add.trans le_self_add))
        (hv.trans_le le_self_add)
    | middle hv =>
      rw [clip_last,clip_middle _ hv he]
      exact atoms_for_reverse hR (((add_lt_add_iff_left _).2 (hv.trans he)).trans_le le_self_add)
        ((add_lt_add_iff_left _).2 (((add_lt_add_iff_left _).2 hv).trans_le le_self_add))
    | @last s h' =>
      rw [clip_last,clip_last]
      rcases le_or_gt r s with ha | ha
      · have le : (r:O) ≤ (s:O) := by exact_mod_cast ha
        exact (stripAtoms hR D A De Ae _ _).trans (shiftHigh
          (zero_lt_one.trans De.one_lt_mul_omega |>.trans_le (le_self_add.trans le_self_add))
          ((add_le_add_iff_left _).2 le))
      · have lt : (s:O) < (r:O) := by exact_mod_cast ha
        exact atoms_for_reverse hR ((add_lt_add_iff_left _).2 lt)
          ((add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 lt))


/-- A one-point extension of the terminal block can be reflected when
smaller native pairs are cofinal. -/
def CofinalReach (rows : Rows) (E : O) (j : ℕ) : Prop :=
  ∀ d<E, ∃ e : O, d<e ∧ e<E ∧ Data rows e ∧ AvoidSupply rows e ∧
    rows 1 (e*ω) (e*ω+e+(j:O))

theorem finiteStrip_step (hR : presents (· ≤ 2) false rows)
    (D : Data rows E) (A : AvoidSupply rows E) {j : ℕ} (C : CofinalReach rows E j)
    (mul : IsPrincipal (·*·) E) (hw : ω+1<E)
    (hBig : rows 1 (E*ω) (E*ω+E+(j:O))) :
    rows 1 (E*ω) (E*(ω+1)+((j+1:ℕ):O)) := by
  rw [mul_add_one]
  let X : O := E*ω
  let Y : O := X+E
  have hXY : X≤Y+((j+1:ℕ):O) := le_self_add.trans le_self_add
  change rows 1 X (Y+((j+1:ℕ):O))
  rw [hR.2 1 one_pos (by decide : 1≤2)]
  refine ⟨hXY,?_⟩
  intro blocks hlen n p hs v hv
  match blocks, hlen with
  | [], _ => exact Iff.rfl
  | [m], _ =>
    constructor
    · rintro ⟨a,ha,hh⟩
      exact ⟨a,fun t => (ha t).trans_le hXY,hh⟩
    · rintro ⟨a,ha,hh⟩
      let W (i : ℕ) : O := if h : i<m then a ⟨i,h⟩ else v (i-m)
      have hW : ∀ i < m+n, W i < Y+((j+1:ℕ):O) := by
        intro i hi
        dsimp [W]
        split_ifs with h
        · exact ha ⟨i,h⟩
        · exact (hv _ (by omega)).trans_le hXY
      let low := (Finset.range (m+n)).filter (fun i => W i<X)
      let mid := (Finset.range (m+n)).filter (fun i => X≤W i ∧ W i<Y)
      have xl : low.sup W < X := (Finset.sup_lt_iff
        (show (⊥:O)<X from zero_lt_one.trans D.one_lt_mul_omega)).2
        (fun i hi => (Finset.mem_filter.1 hi).2)
      have xm : mid.sup (fun i => W i-X) < E :=
        (Finset.sup_lt_iff (show (⊥:O)<E from D.pos)).2 (fun i hi =>
          sub_lt_of_lt_add' (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2)
      obtain ⟨k,hk⟩ := D.exists_block_above xl
      let K := k+1
      have hK : 1 ≤ K := by dsimp [K];omega
      obtain ⟨e,hm,he,De,Ae,hSmall⟩ := C _ xm
      have hr : e*ω+e+(j:O) < E := by
        apply RnUpperWitness.add_nat_lt D.lim
        rw [←mul_add_one];exact mul he hw
      have fits : ∀ i < m+n, Fits E e K j (W i) := by
        intro i hi
        by_cases q : W i < X
        · exact .low ((Finset.le_sup (f:=W)
            (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi,q⟩)).trans_lt hk)
        · by_cases t : W i < Y
          · have H : W i-X < e := ((Finset.le_sup (f:=fun i => W i-X))
              (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi,le_of_not_gt q,t⟩)).trans_lt hm
            exact (Ordinal.add_sub_cancel_of_le (le_of_not_gt q)) ▸ Fits.middle H
          · obtain ⟨r,hr,eq⟩ := RnSigmaExactUnconditional.eq_add_nat_of_lt_add_succ
              (le_of_not_gt t) (hW i hi)
            exact eq.symm ▸ Fits.last hr
      let a' (t : Fin m) := clip E e K (a t)
      have hab : ∀ t, a' t < X := by
        intro t
        have hfit := fits t.val (by have := t.isLt;omega)
        have eq : W t.val=a t := by simp [W,t.isLt]
        exact clip_bound D hr (eq ▸ hfit)
      refine ⟨a',hab,?_⟩
      intro hp
      apply hh
      change ev rows p W
      have hs' : p.inScope (m+n) := by simpa using hs
      have st : SameType rows (m+n) W (fun i => clip E e K (W i)) :=
        fun i hi j hj => clip_type hR D A De Ae hK hr hBig hSmall (fits i hi) (fits j hj)
      refine (eval_congr hR p _ _ _ hs' st).2 ?_
      change ev rows p (fun i => if h : i<m then a' ⟨i,h⟩ else v (i-m)) at hp
      have eqq (i : ℕ) (hi : i < m+n) :
          (if h : i<m then a' ⟨i,h⟩ else v (i-m))=clip E e K (W i) := by
        by_cases im : i<m
        · simp [W,a',im]
        · have q := hv (i-m) (by omega)
          change v (i-m)<E*ω at q
          simp [W,im,clip,q]
      exact (eval_congr_eq hR p hs' eqq).1 hp
  | _ :: _ :: _, hl => exact absurd hl (by simp)


theorem finiteStrip_all (hR : presents (· ≤ 2) false rows)
    (D : Data rows E) (A : AvoidSupply rows E) (mul : IsPrincipal (·*·) E) (hw : ω+1<E)
    (n : ℕ) (C : ∀ j < n, CofinalReach rows E j) :
    rows 1 (E*ω) (E*(ω+1)+(n:O)) := by
  induction n with
  | zero => simpa only [Nat.cast_zero,add_zero,mul_add_one] using (D.roots hR A).top_end hR
  | succ n ih =>
    apply finiteStrip_step hR D A (C n (Nat.lt_succ_self _)) mul hw
    simpa only [mul_add_one] using ih (fun j hj => C j (hj.trans (Nat.lt_succ_self _)))

#print axioms finiteStrip_step
#print axioms finiteStrip_all
end LogicUnity.CrossRepo.DotCompilerFiniteStrip
