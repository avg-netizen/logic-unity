import LogicUnity.CrossRepo.DotCompilerEpsilonSuccessor

/-! Reflect a finite signed slice of the limit block into a sufficiently
late finite block containing a smaller native pair. No finite level cap. -/
namespace LogicUnity.CrossRepo.DotCompilerOmegaLimit

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnCanonicalValueLimit RnKappaIndex RnCodedMinima RnGeneralCoreHierarchy
open RnCarlsonRecurrence RnSerialCalibration RnTopPointUnconditional RnRootsEps
open DotCompilerSerialAll DotCompilerEpsilonAlphabet DotCompilerEpsCnfIndex DotCompilerInverse DotCompilerOmegaPower
open DotCompilerSeedSupply DotCompilerNextPair DotCompilerEpsilonSuccessor
open scoped Ordinal
set_option maxRecDepth 2400
private abbrev O := Ordinal.{0}
variable {rows : Rows} {E : O}

def CofinalPairData (rows : Rows) (E : O) : Prop :=
  ∀ d < E, ∃ e : O, d < e ∧ e < E ∧ Data rows e ∧ AvoidSupply rows e

theorem open_of_cofinal (C : CofinalPairData rows E) : OpenWall rows E := by
  intro u hu y hy
  obtain ⟨e,hue,he,De,_⟩ := C u hu
  exact De.ow u hue y (he.le.trans hy)

theorem data_of_cofinal (hR : presents (· ≤ 2) false rows) (E0 : 0<E)
    (ap : IsPrincipal (·+·) E) (C : CofinalPairData rows E) : Data rows E := by
  have ow := open_of_cofinal C
  obtain ⟨e,_,he,De,_⟩ := C 0 E0
  have hP := De.gtP.trans he
  refine ⟨ow,ap,hP,?_⟩
  intro d hd
  obtain ⟨f,hdf,hf,Df,_⟩ := C d hd
  have reach := (reach_step hR ow ap (De.one_lt.trans he) Df.ow Df.pos
    (not_succ_of_principal Df.ap Df.one_lt) hf hd (fun c hc => Df.reach c (hc.trans_lt hdf))).2
  exact RnUpperWitness.rows1_between' hR le_self_add ((add_le_add_iff_left _).2 le_self_add) reach

theorem avoid_of_cofinal (C : CofinalPairData rows E) : AvoidSupply rows E := by
  intro l hl
  obtain ⟨f,hlf,hfe,_,A⟩ := C l hl
  obtain ⟨δ,hd,how,hr,c,g,b,hb,hbf,hc,hg,hg',hm⟩ := A l hlf
  exact ⟨δ,hd.trans hfe,how,hr,c,g,b,hb,hbf.trans hfe,hc,hg,hg',hm⟩

theorem Data.interior_not_to_end (hR : presents (· ≤ 2) false rows)
    (D : Data rows E) (A : AvoidSupply rows E) {d : O} (hd0 : 0<d) (hd : d<E) :
    ¬ rows 1 (E*ω+d) (E*ω+E) := by
  intro r
  have iso : IsoBelow rows (E*ω) E E := by
    simpa only [Nat.cast_one,mul_one] using D.iso A hR (by decide : 1≤1)
  apply RnSigmaExactUnconditional.inside_first_block hR D.ow D.ap D.gtP D.reach hd0 hd
  refine Proofs.N61.rowOne_right_at_limit hR (by decide) ((add_lt_add_iff_left _).2 hd) ?_ ?_
  · intro z hz
    by_cases he : E ≤ z
    · have eq := Ordinal.add_sub_cancel_of_le he
      have h := (add_lt_add_iff_left E).1 (eq ▸ hz)
      refine ⟨z+1,?_,lt_add_one z⟩
      rw [←eq,add_assoc]
      exact (add_lt_add_iff_left E).2 (D.lim _ h)
    · exact ⟨E,lt_add_pos _ D.pos,lt_of_not_ge he⟩
  · intro z hz he
    have eq := Ordinal.add_sub_cancel_of_le (le_self_add.trans hz)
    have l := (add_lt_add_iff_left E).1 (eq ▸ he)
    have dl := (add_le_add_iff_left E).1 (eq ▸ hz)
    rw [←eq]
    exact (iso d _ dl l).1.1
      (RnUpperWitness.rows1_between' hR ((add_le_add_iff_left _).2 dl)
        ((add_le_add_iff_left _).2 l.le) r)

theorem positiveTailIso (hR : presents (· ≤ 2) false rows)
    (D : Data rows E) (A : AvoidSupply rows E) {e : O} (De : Data rows e)
    (Ae : AvoidSupply rows e) (he : e<E) :
    IsoBelow rows (E*ω) (e*ω) e := by
  have ix : IsoBelow rows (E*ω) E E := by
    simpa only [Nat.cast_one,mul_one] using D.iso A hR (by decide : 1≤1)
  have iy : IsoBelow rows (e*ω) e e := by
    simpa only [Nat.cast_one,mul_one] using De.iso Ae hR (by decide : 1≤1)
  intro a b hab hb
  have x := ix a b hab (hb.trans he)
  have y := iy a b hab hb
  have mE : Min1 (rows 1) E := fun x hx => D.ow x hx E le_rfl
  have me : Min1 (rows 1) e := fun x hx => De.ow x hx e le_rfl
  rcases eq_zero_or_pos a with rfl | ha
  · simp only [add_zero] at x y ⊢
    refine ⟨iff_of_true (D.top hR A b (hb.trans he)) (De.top hR Ae b hb),?_⟩
    rcases eq_zero_or_pos b with rfl | bp
    · simp only [add_zero]
      exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
    · exact iff_of_false (D.noBefore hR A b (hb.trans he) bp) (De.noBefore hR Ae b hb bp)
  · have ik := min1_shift_iff hR mE ha hab
    have il := min1_shift_iff hR me ha hab
    exact ⟨x.1.trans (ik.1.trans (il.1.symm.trans y.1.symm)),
      x.2.trans (ik.2.trans (il.2.symm.trans y.2.symm))⟩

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
    else E*(K:O)+(e*ω+e)

private inductive Fits (E e : O) (K : ℕ) : O → Prop
  | low {z} : z<E*(K:O) → Fits E e K z
  | middle {d} : d<e → Fits E e K (E*ω+d)
  | last : Fits E e K (E*ω+E)

private theorem clip_low (D : Data rows E) (K : ℕ) {z e : O} (h : z<E*(K:O)) :
    clip E e K z = z :=
  if_pos (h.trans (D.mul_nat_lt_omega K))

private theorem clip_middle (K : ℕ) {e d : O} (h : d<e) (he : e<E) :
    clip E e K (E*ω+d) = E*(K:O)+(e*ω+d) := by
  rw [clip,if_neg (not_lt_of_ge le_self_add),if_pos ((add_lt_add_iff_left _).2 (h.trans he)),
    Ordinal.add_sub_cancel]

private theorem clip_last (K : ℕ) (e : O) :
    clip E e K (E*ω+E) = E*(K:O)+(e*ω+e) := by
  rw [clip,if_neg (not_lt_of_ge le_self_add),if_neg (lt_irrefl _)]

private theorem clip_bound (D : Data rows E) {e : O} {K : ℕ}
    (hr : e*ω+e < E) {z : O} (hz : Fits E e K z) : clip E e K z < E*ω := by
  cases hz with
  | low h => rw [clip_low D K h]; exact h.trans (D.mul_nat_lt_omega K)
  | middle h =>
    have he : e < E := le_add_self.trans_lt hr
    rw [clip_middle K h he]
    exact (((add_lt_add_iff_left _).2 (((add_lt_add_iff_left _).2 h).trans hr)).trans_eq
      (eps_mul_succ' E K).symm).trans (D.mul_nat_lt_omega (K+1))
  | last =>
    rw [clip_last]
    exact (((add_lt_add_iff_left _).2 hr).trans_eq
      (eps_mul_succ' E K).symm).trans (D.mul_nat_lt_omega (K+1))

private theorem clip_type (hR : presents (· ≤ 2) false rows)
    (D : Data rows E) (A : AvoidSupply rows E) {e : O} (De : Data rows e)
    (Ae : AvoidSupply rows e) {K : ℕ} (hK : 1 ≤ K) (hr : e*ω+e < E)
    {u v : O} (hu : Fits E e K u) (hv : Fits E e K v) :
    Atoms rows u v (clip E e K u) (clip E e K v) := by
  let H := E*(K:O)
  let X := E*ω
  let Y := X+E
  let x := e*ω
  let y := x+e
  have he : e < E := le_add_self.trans_lt hr
  have rEY : rows 1 H Y := RnUpperWitness.rows1_trans' hR (D.chain_omega hR hK)
    ((D.roots hR A).top_end hR)
  have pairE : rows 2 X Y := pair_of_cover_supply hR D A
  have paire : rows 2 x y := pair_of_cover_supply hR De Ae
  have cross {a z o : O} (ha : a < H) (hz : X≤z) (hzY : z≤Y) (ho : o < E) :
      Atoms rows a z a (H+o) := by
    have r := RnUpperWitness.rows1_between' hR ((D.mul_nat_lt_omega K).le.trans hz) hzY rEY
    have p := cross_to_later hR D hK ha ((D.mul_nat_lt_omega K).le.trans hz) r
    have q := cross_to_later hR D hK ha le_self_add ((D.blocks hR K hK).2 _ ho)
    exact ⟨iff_of_true ((ha.trans (D.mul_nat_lt_omega K)).le.trans hz) (ha.le.trans le_self_add),
      p.1.trans q.1.symm,iff_of_false p.2 q.2⟩
  have shiftHigh {a b : O} (hap : 0<a) (hab : a≤b) : Atoms rows a b (H+a) (H+b) := by
    have h := D.shift_pos hR hK hap hab
    exact ⟨(add_le_add_iff_left _).symm,h.1.symm,h.2.symm⟩
  have tailEnd {d : O} (hd : d<e) : Atoms rows (X+d) Y (x+d) y := by
    refine ⟨iff_of_true ((add_le_add_iff_left _).2 (hd.trans he).le)
      ((add_le_add_iff_left _).2 hd.le),?_⟩
    rcases eq_zero_or_pos d with rfl | h
    · simp only [add_zero]
      exact ⟨iff_of_true (rows2_rows1 hR pairE) (rows2_rows1 hR paire),iff_of_true pairE paire⟩
    · have t := Data.interior_not_to_end hR D A h (hd.trans he)
      have t' := Data.interior_not_to_end hR De Ae h hd
      exact ⟨iff_of_false t t',
        iff_of_false (fun r => t (rows2_rows1 hR r)) (fun r => t' (rows2_rows1 hR r))⟩
  cases hu with
  | low hu =>
    cases hv with
    | low hv => rw [clip_low D _ hu,clip_low D _ hv]; exact Atoms.refl
    | middle hv =>
      rw [clip_low D _ hu,clip_middle _ hv he]
      exact cross hu le_self_add ((add_le_add_iff_left _).2 (hv.trans he).le)
        (((add_lt_add_iff_left _).2 hv).trans hr)
    | last => rw [clip_low D _ hu,clip_last]; exact cross hu le_self_add le_rfl hr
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
    | last =>
      rw [clip_middle _ hu he,clip_last]
      exact (tailEnd hu).trans (shiftHigh (zero_lt_one.trans De.one_lt_mul_omega |>.trans_le le_self_add)
        ((add_le_add_iff_left _).2 hu.le))
  | last =>
    cases hv with
    | low hv =>
      rw [clip_last,clip_low D _ hv]
      exact atoms_for_reverse hR ((hv.trans (D.mul_nat_lt_omega K)).trans_le le_self_add)
        (hv.trans_le le_self_add)
    | middle hv =>
      rw [clip_last,clip_middle _ hv he]
      exact atoms_for_reverse hR ((add_lt_add_iff_left _).2 (hv.trans he))
        ((add_lt_add_iff_left _).2 ((add_lt_add_iff_left _).2 hv))
    | last => rw [clip_last]; exact atoms_diag hR _ _

/-- A one-point extension of the terminal block can be reflected when
smaller native pairs are cofinal. -/
theorem limit_reach_succ (hR : presents (· ≤ 2) false rows)
    (D : Data rows E) (A : AvoidSupply rows E) (C : CofinalPairData rows E)
    (mul : IsPrincipal (·*·) E) (hw : ω+1<E) :
    rows 1 (E*ω) (E*(ω+1)+1) := by
  rw [mul_add_one]
  let X : O := E*ω
  let Y : O := X+E
  have hXY : X≤Y+1 := le_self_add.trans le_self_add
  change rows 1 X (Y+1)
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
      have hW : ∀ i < m+n, W i < Y+1 := by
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
      obtain ⟨e,hm,he,De,Ae⟩ := C _ xm
      have hr : e*ω+e < E := by rw [←mul_add_one];exact mul he hw
      have fits : ∀ i < m+n, Fits E e K (W i) := by
        intro i hi
        by_cases q : W i < X
        · exact .low ((Finset.le_sup (f:=W)
            (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi,q⟩)).trans_lt hk)
        · by_cases t : W i < Y
          · have H : W i-X < e := ((Finset.le_sup (f:=fun i => W i-X))
              (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi,le_of_not_gt q,t⟩)).trans_lt hm
            exact (Ordinal.add_sub_cancel_of_le (le_of_not_gt q)) ▸ Fits.middle H
          · have eq := le_antisymm (Order.lt_add_one_iff.1 (hW i hi)) (le_of_not_gt t)
            exact eq.symm ▸ Fits.last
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
        fun i hi j hj => clip_type hR D A De Ae hK hr (fits i hi) (fits j hj)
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

private abbrev nativeRows := RnWilken313.rows
private theorem nativeR : presents (· ≤ 2) false nativeRows := RnWilken313.presents_rows

def iterateFrom (c : ℕ) : ℕ → ℕ
  | 0 => c
  | n+1 => succCode (iterateFrom c n)

theorem iterateFrom_exact {c : ℕ} {β : O} (S : ExactAtom c β) (n : ℕ) :
    ExactAtom (iterateFrom c n) (β+(n:O)) := by
  induction n with
  | zero => simpa only [iterateFrom,Nat.cast_zero,add_zero] using S
  | succ n ih => simpa only [iterateFrom,Nat.cast_succ,←add_assoc] using ih.succ

private noncomputable abbrev nextIndex (β : O) : O := β+ω
private noncomputable abbrev Eω (β : O) : O := ε_ (nextIndex β)

theorem generic_cofinal {c : ℕ} {β : O} (S : ExactAtom c β) :
    CofinalPairData nativeRows (Eω β) := by
  intro d hd
  have hl : Order.IsSuccLimit (nextIndex β) := isSuccLimit_add _ isSuccLimit_omega0
  obtain ⟨b,hb,hdb⟩ := ((isNormal_veblen 1).lt_iff_exists_lt hl).1 hd
  have hb' : ∃ n : ℕ, b < β+((n+1 : ℕ):O) := by
    by_cases h : β ≤ b
    · have eq := Ordinal.add_sub_cancel_of_le h
      have hlb : b-β<ω := (add_lt_add_iff_left _).1 (eq ▸ hb)
      obtain ⟨n,hn⟩ := lt_omega0.1 hlb
      refine ⟨n,?_⟩
      rw [←eq,hn,Nat.cast_succ]
      exact (add_lt_add_iff_left _).2 (lt_add_one _)
    · exact ⟨0,(lt_of_not_ge h).trans_le le_self_add⟩
  obtain ⟨n,hn⟩ := hb'
  let e : O := ε_ (β+(n:O)+1)
  have he : e < (Eω β) := (veblen_right_strictMono 1)
    (by rw [add_assoc,←Nat.cast_succ]; exact (add_lt_add_iff_left _).2 (natCast_lt_omega0 _))
  have S := (iterateFrom_exact S n).toSeed
  refine ⟨e,hdb.trans (veblen_right_strictMono 1 ?_),he,seedData S (zero_lt_one.trans_le le_add_self),seedAvoid S⟩
  rwa [add_assoc,←Nat.cast_succ]

theorem generic_data {c : ℕ} {β : O} (S : ExactAtom c β) : Data nativeRows (Eω β) :=
  data_of_cofinal nativeR (Ordinal.epsilon_pos _) (RnSigmaExactUnconditional.eps_ap _) (generic_cofinal S)

theorem generic_avoid {c : ℕ} {β : O} (S : ExactAtom c β) : AvoidSupply nativeRows (Eω β) :=
  avoid_of_cofinal (generic_cofinal S)

theorem generic_pair {c : ℕ} {β : O} (S : ExactAtom c β) :
    nativeRows 2 (Eω β*ω) (Eω β*(ω+1)) := by
  rw [mul_add_one]
  exact pair_of_cover_supply nativeR (generic_data S) (generic_avoid S)

theorem generic_plus_one {c : ℕ} {β : O} (S : ExactAtom c β) :
    nativeRows 1 (Eω β*ω) (Eω β*(ω+1)+1) :=
  limit_reach_succ nativeR (generic_data S) (generic_avoid S) (generic_cofinal S)
    (RnSigmaExactUnconditional.eps_mul_principal _)
    (RnSigmaOmegaOmega.add_one_lt_epsilon (omega0_lt_epsilon _))

private theorem inner_cover {c m : ℕ} {f : Fin (size (layer c m)) → O}
    (hf : covers nativeRows 2 (layer c m) f) : covers nativeRows 2 c (f ∘ intoLayer c m) := by
  refine ⟨fun _ _ h => hf.1 (Nat.add_lt_add_right h 1),?_⟩
  intro k hk i j r
  rcases Nat.eq_zero_or_pos k with rfl | hp
  · exact hf.1.monotone (Nat.add_le_add_right (show i.val ≤ j.val from r) 1)
  · have hi := i.isLt
    have hj := j.isLt
    exact hf.2 k hk (intoLayer c m i) (intoLayer c m j)
      ((layer_rel hp hk (by omega : i.val+1 < size c+m+2) (by omega : j.val+1 < size c+m+2)).2
        (Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega,by simpa only [Nat.add_sub_cancel] using r⟩)))

private theorem outer_cover {c m : ℕ} {a b e : O} {g : Fin (size c) → O}
    (hg : covers nativeRows 2 c g) (ha : ∀ i, a < g i) (hb : ∀ i, g i < b)
    (ab : a < b) (r : nativeRows 2 a b) (re : nativeRows 1 a e) (room : b+(m : O) ≤ e) :
    ∃ f : Fin (size (layer c m)) → O, covers nativeRows 2 (layer c m) f ∧
      f (layerFirst c m)=a ∧ f (layerLast c m)≤e := by
  let f (i : Fin (size (layer c m))) : O :=
    if z : i.val=0 then a else if h : i.val≤size c then
      g ⟨i.val-1, by omega⟩ else b+((i.val-(size c+1) : ℕ):O)
  have f0 : f (layerFirst c m) = a := rfl
  have fn : f (layerLast c m) = b+(m : O) := by
    have h0 : size c+m+1 ≠ 0 := by omega
    have hs : ¬ size c+m+1≤size c := by omega
    have hsub : size c+m+1-(size c+1)=m := by omega
    simp only [f,layerLast,dif_neg h0,dif_neg hs,hsub]
  have mono : StrictMono f := by
    intro i j hh
    have ij : i.val<j.val := hh
    have j0 : j.val≠0 := by omega
    by_cases i0 : i.val=0
    · by_cases js : j.val≤size c
      · simpa only [f,dif_pos i0,dif_neg j0,dif_pos js] using ha ⟨j.val-1,by omega⟩
      · simpa only [f,dif_pos i0,dif_neg j0,dif_neg js] using ab.trans_le
          (show b≤b+((j.val-(size c+1) : ℕ):O) from le_self_add)
    · by_cases is : i.val≤size c
      · by_cases js : j.val≤size c
        · simp only [f,dif_neg i0,dif_neg j0,dif_pos is,dif_pos js]
          exact hg.1 (show i.val-1 < j.val-1 by omega)
        · simp only [f,dif_neg i0,dif_neg j0,dif_pos is,dif_neg js]
          exact (hb _).trans_le le_self_add
      · have js : ¬ j.val≤size c := by omega
        simp only [f,dif_neg i0,dif_neg j0,dif_neg is,dif_neg js]
        apply (add_lt_add_iff_left b).2
        exact_mod_cast (show i.val-(size c+1) < j.val-(size c+1) by omega)
  refine ⟨f,⟨mono,?_⟩,f0,fn ▸ room⟩
  intro k hk i j h
  rcases Nat.eq_zero_or_pos k with rfl | kp
  · exact mono.monotone (show i≤j from h)
  have hi : i.val < size c+m+2 := by simpa only [layer_size] using i.isLt
  have hj : j.val < size c+m+2 := by simpa only [layer_size] using j.isLt
  rcases (layer_rel kp hk hi hj).1 h with ei | ⟨i0, k1 | je⟩ | ⟨ip,is,jp,js,grel⟩
  · obtain rfl : i=j := Fin.ext ei
    exact row_reflexive nativeR kp hk _
  · subst k
    have jl : j ≤ layerLast c m := by change j.val ≤ size c+m+1;omega
    have ia : f i=a := by simp only [f,dif_pos i0]
    rw [ia]
    have lo : a≤ f j := by
      rw [←f0]
      exact mono.monotone (Nat.zero_le _)
    exact (laws nativeR).between re lo ((mono.monotone jl).trans (fn ▸ room))
  · have ja : f j=b := by
      have j0 : j.val≠0 := by omega
      have js : ¬ size c+1≤size c := by omega
      simp only [f,dif_neg j0,je,dif_neg js,Nat.sub_self,Nat.cast_zero,add_zero]
    have ia : f i=a := by simp only [f,dif_pos i0]
    rw [ia,ja]
    exact presented_row_down nativeR hk le_rfl hk r
  · have i0 : i.val≠0 := by omega
    have j0 : j.val≠0 := by omega
    simp only [f,dif_neg i0,dif_neg j0,dif_pos is,dif_pos js]
    exact hg.2 k hk _ _ grel


private theorem extend_inside {c : ℕ} {u z : O} (h : AboveCover nativeRows c u z) (huz : u<z+1) :
    AboveCover nativeRows (appendCode c) u (z+1) := by
  rw [append_eq]
  obtain ⟨f,hf,hb⟩ := h
  let g (i : Fin (size (addIsolatedTop 2 c))) : O :=
    if h : i.val<size c then f ⟨i.val,h⟩ else z+1
  have sm : StrictMono g := by
    intro i j hij
    have iv : i.val<j.val := hij
    by_cases ji : j.val<size c
    · have ii := iv.trans ji
      simpa only [g,dif_pos ii,dif_pos ji] using hf.1
        (show (⟨i.val,ii⟩:Fin (size c))<⟨j.val,ji⟩ from iv)
    · have ii : i.val<size c := by
        have jlt : j.val<size c+1 := by simpa only [addIsolatedTop_size] using j.isLt
        omega
      simpa only [g,dif_pos ii,dif_neg ji] using ((hb ⟨i.val,ii⟩).2.trans_lt (lt_add_one z))
  refine ⟨g,⟨sm,?_⟩,?_⟩
  · intro k hk i j r
    by_cases k0 : k=0
    · subst k; exact (nativeR.1 _ _).2 (sm.monotone (show i≤j from r))
    by_cases both : i.val<size c ∧ j.val<size c
    · have e := (addIsolatedTop_rel_lt (by omega : 1≤k) hk both.1 both.2).1 r
      simpa only [g,dif_pos both.1,dif_pos both.2] using hf.2 k hk ⟨i.val,both.1⟩ ⟨j.val,both.2⟩ e
    · have ii : i.val<size c+1 := by simpa only [addIsolatedTop_size] using i.isLt
      have ji : j.val<size c+1 := by simpa only [addIsolatedTop_size] using j.isLt
      obtain rfl : i=j := Fin.ext ((addIsolatedTop_rel_top (by omega : 1≤k) hk ii ji both).1 r)
      exact row_reflexive nativeR (by omega) hk _
  · intro i
    by_cases ii : i.val<size c
    · exact ⟨by simpa only [g,dif_pos ii] using (hb ⟨i.val,ii⟩).1,
        by simpa only [g,dif_pos ii] using ((hb ⟨i.val,ii⟩).2.trans le_self_add : f ⟨i.val,ii⟩≤z+1)⟩
    · simp only [g,dif_neg ii,huz,le_rfl,and_self]

private theorem code_top_le_of_above {c : ℕ} (hc : pattern 2 c) {u z : O}
    (h : AboveCover nativeRows c u z) : canonicalValue 2 c ≤ z := by
  obtain ⟨f,hf,hb⟩ := h
  let j : Fin (size c) := ⟨size c-1,Nat.sub_lt hc.1 Nat.one_pos⟩
  have hj : IsGreatest (Set.range f) (f j) := by
    refine ⟨⟨j,rfl⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    exact hf.1.monotone (show i.val≤size c-1 by have := i.isLt;omega)
  have cv := codeValue_valueIs nativeR hc
  rw [codeValue_eq_canonical nativeR hc] at cv
  exact (cv.2 ⟨f,hf,hj⟩).trans (hb j).2

theorem levelOne_iterates {c : ℕ} {β a b : O} (S : ExactAtom c β) (hab : a<b) (h2 : nativeRows 2 a b)
    (h1 : nativeRows 1 a (b+1))
    (seedFit : ∃ y<b, AboveCover nativeRows c a y) :
    ∀ n, ∃ y<b, AboveCover nativeRows (iterateFrom c n) a y := by
  intro n
  induction n with
  | zero => simpa only [iterateFrom] using seedFit
  | succ n ih =>
    obtain ⟨z,hz,hc⟩ := ih
    have hz1 : z+1<b := by
      rcases (Order.add_one_le_of_lt hz).lt_or_eq with h | h
      · exact h
      · exact False.elim (RnSigmaExactUnconditional.not_rows2_succ_right nativeR
          (h.symm ▸ hab) (h.symm ▸ h2))
    have haz : a<z+1 := by
      obtain ⟨f,hf,hb⟩ := hc
      have hp := (iterateFrom_exact S n).good.1
      have h : a<z := (hb ⟨0,hp⟩).1.trans_le (hb ⟨0,hp⟩).2
      exact h.trans (lt_add_one z)
    obtain ⟨f,hf,hb⟩ := extend_inside hc haz
    obtain ⟨g,hg,g0,g1⟩ := outer_cover (m:=0) hf (fun i => (hb i).1)
      (fun i => (hb i).2.trans_lt hz1) hab h2 (rows2_rows1 nativeR h2) (by simp)
    have hbnd (i : Fin (size (succCode (iterateFrom c n)))) : g i ≤ b := by
      have im : i.val < size (appendCode (iterateFrom c n))+0+2 := by
        simpa only [succCode,layer_size] using i.isLt
      exact (hg.1.monotone (show i.val ≤ size (appendCode (iterateFrom c n))+0+1 by omega)).trans g1
    have rise : ∀ u<a, ∃ y<a, AboveCover nativeRows (succCode (iterateFrom c n)) u y := by
      intro u hu
      refine (aboveCover_ex nativeR _).reflect nativeR h1 hu ⟨b,lt_add_one b,g,hg,?_⟩
      intro i
      have g0le : a ≤ g i := g0 ▸ hg.1.monotone (Nat.zero_le _)
      exact ⟨hu.trans_le g0le,hbnd i⟩
    exact (aboveCover_ex nativeR _).lift nativeR h2 rise a hab

def omegaStep (c : ℕ) : ℕ := layer c 1
theorem omegaStep_pattern {c : ℕ} (hc : pattern 2 c) : pattern 2 (omegaStep c) := layer_pattern hc 1

theorem omegaStep_top_upper {c : ℕ} {β : O} (S : ExactAtom c β) :
    canonicalValue 2 (omegaStep c) ≤ Eω β*(ω+1)+1 := by
  obtain ⟨⟨f,hf,hpos,hTop⟩,_⟩ := positiveTop_of_zeroEdge S.good S.positive
  have cap : ∀ i, f i ≤ canonicalValue 2 c := fun i => hTop.2 ⟨i,rfl⟩
  have he : canonicalValue 2 c < (Eω β) := by
    apply S.cap.trans
    exact (veblen_right_strictMono 1)
      ((add_lt_add_iff_left _).2 one_lt_omega0)
  have inner := (generic_data S).cover_in_finite nativeR hf hpos (by decide : 1≤1) cap
  simp only [Nat.cast_one,mul_one] at inner
  obtain ⟨g,hg,hgb⟩ := aboveCover_shift nativeR
    (by simpa only [Nat.cast_one,mul_one] using (generic_data S).iso (generic_avoid S) nativeR (by decide : 1≤1))
    he inner
  have hG (i) : g i < (Eω β)*(ω+1) := (hgb i).2.trans_lt (by
    rw [mul_add_one]; exact (add_lt_add_iff_left _).2 he)
  have hab : (Eω β)*ω < (Eω β)*(ω+1) := by
    rw [mul_add_one];exact lt_add_of_pos_right _ (generic_data S).pos
  obtain ⟨w,hw,_,he⟩ := outer_cover (c:=c) (m:=1) hg (fun i => (hgb i).1) hG hab (generic_pair S)
    (generic_plus_one S) (by simp)
  have H : IsGreatest (Set.range w) (w (layerLast c 1)) := by
    refine ⟨⟨_,rfl⟩,?_⟩
    rintro _ ⟨i,rfl⟩
    have j : i.val < size c+1+2 := by simpa only [layer_size] using i.isLt
    exact hw.1.monotone (show i.val≤size c+1+1 by omega)
  have val := codeValue_valueIs nativeR (omegaStep_pattern S.good)
  rw [codeValue_eq_canonical nativeR (omegaStep_pattern S.good)] at val
  exact (val.2 ⟨w,hw,H⟩).trans he

theorem omegaStep_index {c : ℕ} {β : O} (S : ExactAtom c β) :
    valueIndex (asValue (omegaStep c) (omegaStep_pattern S.good)) = Eω β := by
  let v := asValue (omegaStep c) (omegaStep_pattern S.good)
  have fix : (ω : O)^valueIndex v = valueIndex v := by
    apply side_edge_epsilon (k:=size c+1) (omegaStep_pattern S.good)
    · change size c+1 < size (layer c 1)
      rw [layer_size];omega
    · omega
    · exact layer_pair _ _
    · change rel (layer c 1) 1 0 (size (layer c 1)-1)
      rw [layer_size,show size c+1+2-1=size c+1+1 by omega]
      exact layer_span _ _
  obtain ⟨q,hq⟩ := epsilon_in_range fix
  have hv := codeValue_valueIs nativeR (omegaStep_pattern S.good)
  rw [codeValue_eq_canonical nativeR (omegaStep_pattern S.good)] at hv
  obtain ⟨⟨f,hf,hT⟩,_⟩ := hv
  let a := f (layerFirst c 1)
  let b := f (layerPairEnd c 1)
  have ab : a<b := hf.1 (show 0<size c+1 by omega)
  have r2 := hf.2 2 le_rfl _ _ (layer_pair c 1)
  have h1 : nativeRows 1 a (b+1) := by
    have pos : layerPairEnd c 1 < layerLast c 1 := by
      change size c+1 < size c+1+1;omega
    exact RnUpperWitness.rows1_between' nativeR (ab.le.trans le_self_add)
      (Order.add_one_le_of_lt (hf.1 pos)) (hf.2 1 (by decide) _ _ (layer_span c 1))
  have fit : ∃ z<b, AboveCover nativeRows c a z := by
    let j : Fin (size c) := ⟨size c-1,Nat.sub_lt S.good.1 Nat.one_pos⟩
    let g := f ∘ intoLayer c 1
    have hg : covers nativeRows 2 c g := inner_cover hf
    have hJ := j.isLt
    refine ⟨g j,hf.1 (show j.val+1 < size c+1 by omega),g,hg,?_⟩
    intro i
    exact ⟨hf.1 (show 0 < i.val+1 by omega),hg.1.monotone
      (show i.val≤size c-1 by have := i.isLt;omega)⟩
  have Hn : ∀ n : ℕ, ε_ (β+(n:O)) ≤ valueIndex v := by
    intro n
    obtain ⟨z,hz,hcover⟩ := levelOne_iterates S ab r2 h1 fit n
    have hn := iterateFrom_exact S n
    rw [←hn.index]
    exact (valueIndex_le_iff _ _).2 (show canonicalValue 2 (iterateFrom c n) ≤ canonicalValue 2 (omegaStep c)
      from (code_top_le_of_above hn.good hcover).trans (hz.le.trans (hT.2 ⟨_,rfl⟩)))
  have low : (Eω β) ≤ valueIndex v := by
    apply le_of_forall_lt
    intro z hz
    have hl : Order.IsSuccLimit (nextIndex β) := isSuccLimit_add _ isSuccLimit_omega0
    obtain ⟨d,hd,hzd⟩ := ((isNormal_veblen 1).lt_iff_exists_lt hl).1 hz
    by_cases H : β ≤ d
    · have E := Ordinal.add_sub_cancel_of_le H
      have l : d-β<ω := (add_lt_add_iff_left _).1 (E ▸ hd)
      obtain ⟨n,hn⟩ := lt_omega0.1 l
      rw [← E,hn] at hzd
      exact hzd.trans_le (Hn n)
    · exact (hzd.trans ((veblen_right_strictMono 1) (lt_of_not_ge H))).trans_le
        (by simpa only [Nat.cast_zero,add_zero] using Hn 0)
  have up : valueIndex v < ε_ ((nextIndex β)+1) :=
    ((RnIndexCalibration.valueIndex_le_val v).trans (omegaStep_top_upper S)).trans_lt
      (RnSigmaOmegaOmega.add_one_lt_epsilon
        (RnSigmaExactUnconditional.eps_mul_omega_add_one_lt_eps_succ (nextIndex β)))
  rw [←hq] at low up
  have loIdx := (veblen_right_strictMono 1).le_iff_le.1 low
  have upIdx := (veblen_right_strictMono 1).lt_iff_lt.1 up
  have eq : q=(nextIndex β) := le_antisymm (Order.lt_add_one_iff.1 upIdx) loIdx
  exact hq.symm.trans (congrArg (veblen 1) eq)

theorem ExactAtom.addOmega {c : ℕ} {β : O} (S : ExactAtom c β) :
    ExactAtom (omegaStep c) (β+ω) :=
  ⟨omegaStep_pattern S.good,⟨size c+1,by omega,
    by change size c+1<size (layer c 1);rw [layer_size];omega,
    (layer_rel (by decide) (by decide) (by omega : 0 < size c+1+2)
      (by omega : size c+1<size c+1+2)).2 (Or.inr (Or.inl ⟨rfl,Or.inl rfl⟩))⟩,
    omegaStep_index S,(omegaStep_top_upper S).trans_lt (RnSigmaOmegaOmega.add_one_lt_epsilon
      (RnSigmaExactUnconditional.eps_mul_omega_add_one_lt_eps_succ (nextIndex β)))⟩

def limitAtom : ℕ := omegaStep edgeCode
theorem limitAtom_exact : ExactAtom limitAtom limitIndex := ExactAtom.addOmega edge_exact

theorem limitAtom_index : valueIndex (asValue limitAtom limitAtom_exact.good) = nextLimit :=
  limitAtom_exact.index

#print axioms Data.interior_not_to_end
#print axioms limit_reach_succ
#print axioms generic_pair
#print axioms generic_plus_one
#print axioms ExactAtom.addOmega
#print axioms limitAtom_index
end LogicUnity.CrossRepo.DotCompilerOmegaLimit
