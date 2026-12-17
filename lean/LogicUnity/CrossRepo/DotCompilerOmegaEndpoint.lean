import LogicUnity.CrossRepo.DotCompilerFiniteLevel

/-! At a sub-φ(2,0) pair, arbitrarily long finite post-target reach
reflects the ω endpoint itself. The no-fork threshold is essential
to the signed replacement of that endpoint. -/
namespace LogicUnity.CrossRepo.DotCompilerOmegaEndpoint

open Classical Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSerialCalibration RnCanonicalValueLimit RnKappaIndex RnRootsEps RnTopPointUnconditional
open DotCompilerNextPair DotCompilerOmegaLimit DotCompilerFiniteStrip DotCompilerEpsilonSuccessor
open DotCompilerFiniteLevel
open scoped Ordinal
set_option maxRecDepth 2400
private abbrev O := Ordinal.{0}

variable {rows : Rows} {E : O}
private noncomputable abbrev X (E : O) : O := E*ω
private noncomputable abbrev Y (E : O) : O := E*ω+E

private theorem tail_rowOne (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    (A : AvoidSupply rows E) {z u : O} (hz : Y E<z) (hω : z≤Y E+ω)
    (xr : rows 1 (X E) z) (hu : u<z) :
    rows 1 u z ↔ u≤X E ∧ rows 1 u (X E) := by
  constructor
  · intro h
    by_cases ux : u≤X E
    · exact ⟨ux,RnUpperWitness.rows1_between' hR ux
        (le_self_add.trans hz.le) h⟩
    · have xu := lt_of_not_ge ux
      exfalso
      rcases lt_trichotomy u (Y E) with uy | uy | uy
      · have eq := Ordinal.add_sub_cancel_of_le xu.le
        have hd0 : 0<u-X E := (add_lt_add_iff_left _).1 (by rwa [add_zero,eq])
        have hd : u-X E<E := (add_lt_add_iff_left _).1 (eq ▸ uy)
        apply Data.interior_not_to_end hR D A hd0 hd
        exact eq.symm ▸ RnUpperWitness.rows1_between' hR uy.le hz.le h
      · subst u
        have bad : ¬ rows 1 (Y E) (Y E+1) := by
          have hp := pair_of_cover_supply hR D A
          refine RnSigmaExactUnconditional.not_rows1_succ_of_least_rowTwo hR
            (lt_add_pos _ D.pos) hp ?_
          intro t hxt hty
          have eq := Ordinal.add_sub_cancel_of_le hxt.le
          have h0 : 0<t-X E := (add_lt_add_iff_left _).1 (by rwa [add_zero,eq])
          have lt : t-X E<E := (add_lt_add_iff_left _).1 (eq ▸ hty)
          exact eq ▸ D.noBefore hR A _ lt h0
        exact bad (RnUpperWitness.rows1_between' hR le_self_add (Order.add_one_le_of_lt hz) h)
      · have eq := Ordinal.add_sub_cancel_of_le uy.le
        have um : u-Y E<ω := (add_lt_add_iff_left _).1 (eq ▸ hu.trans_le hω)
        obtain ⟨r,er⟩ := lt_omega0.1 um
        have rp : 0<r := by
          have p : 0<u-Y E := (add_lt_add_iff_left _).1 (by rwa [add_zero,eq])
          rw [er] at p
          exact_mod_cast p
        obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero rp.ne'
        have e : u = Y E+(k:O)+1 := by
          calc u = Y E+(u-Y E) := eq.symm
               _ = _ := by rw [er,Nat.cast_succ,←add_assoc]
        rw [e] at hu h
        exact not_rows1_succ hR hu h
  · rintro ⟨_,h⟩
    exact RnUpperWitness.rows1_trans' hR h xr

private theorem tail_noRowTwo (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    (A : AvoidSupply rows E) (noFork : ∀ z, X E<z → rows 2 (X E) z → z=Y E)
    {z u : O} (hz : Y E<z) (hω : z≤Y E+ω)
    (xr : rows 1 (X E) z) (hu : u<z) : ¬ rows 2 u z := by
  intro h
  obtain ⟨ux,hr⟩ := (tail_rowOne hR D A hz hω xr hu).1 (rows2_rows1 hR h)
  rcases ux.lt_or_eq with q | rfl
  · obtain ⟨k,hk,rfl⟩ := D.reacher_eq hR q le_rfl (D.hYmul_omega u q) q hr
    exact D.root_noRow2 hR hk hu
      (fun v hv hvz => RnUpperWitness.rows1_between' hR hv hvz.le (rows2_rows1 hR h)) h
  · exact hz.ne (noFork z hu h).symm

private theorem reach_omega (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    (R : ∀ n : ℕ, rows 1 (X E) (Y E+(n:O))) :
    rows 1 (X E) (Y E+ω) := by
  have hx : X E<Y E+ω := (lt_add_pos _ D.pos).trans_le le_self_add
  refine Proofs.N61.rowOne_right_at_limit hR (by decide) hx ?_ ?_
  · intro q hq
    exact ⟨q+1,(isSuccLimit_add (Y E) isSuccLimit_omega0).succ_lt (by exact hq),lt_add_one q⟩
  · intro z h1 h2
    by_cases h : z≤Y E
    · exact RnUpperWitness.rows1_between' hR h1 h (by simpa only [Nat.cast_zero,add_zero] using R 0)
    · have eq := Ordinal.add_sub_cancel_of_le (le_of_not_ge h)
      have h'' : z-Y E<ω := (add_lt_add_iff_left _).1 (eq ▸ h2)
      obtain ⟨n,hn⟩ := lt_omega0.1 h''
      rw [←eq,hn]
      exact R n

private theorem replace_atoms (hR : presents (· ≤ 2) false rows) (D : Data rows E) (A : AvoidSupply rows E)
    (N : ℕ) (Np : 0<N) (nf : ∀ z, X E<z → rows 2 (X E) z → z=Y E)
    (hbig : rows 1 (X E) (Y E+ω)) (hsmall : rows 1 (X E) (Y E+(N:O)))
    {u v : O} (hu : u≤Y E+ω) (hv : v≤Y E+ω)
    (hb : ∀ z, z= u ∨ z=v → z<Y E+ω → z<Y E+(N:O)) :
    let m (z : O) := if z=Y E+ω then Y E+(N:O) else z
    (u≤v ↔ m u≤m v) ∧ (rows 1 u v ↔ rows 1 (m u) (m v)) ∧
      (rows 2 u v ↔ rows 2 (m u) (m v)) := by
  have N0 : (0:O)<(N:O) := by exact_mod_cast Np
  have hNs : Y E < Y E+(N:O) := lt_add_of_pos_right _ N0
  have hNo : Y E+(N:O) ≤ Y E+ω := (add_le_add_iff_left _).2 (natCast_lt_omega0 _).le
  have hYo : Y E<Y E+ω := lt_add_pos _ omega0_pos
  dsimp only
  by_cases uo : u=Y E+ω <;> by_cases vo : v=Y E+ω
  · subst u; subst v
    exact ⟨iff_of_true le_rfl le_rfl,
      iff_of_true (rows_refl hR one_pos (by decide) _) (rows_refl hR one_pos (by decide) _),
      iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)⟩
  · subst u
    rw [if_pos rfl,if_neg vo]
    have vlt := lt_of_le_of_ne hv vo
    have vs := hb v (Or.inr rfl) vlt
    exact ⟨iff_of_false vlt.not_ge vs.not_ge,
      iff_of_false (fun q => vlt.not_ge (presented_row_le hR (by decide) q))
        (fun q => vs.not_ge (presented_row_le hR (by decide) q)),
      iff_of_false (fun q => vlt.not_ge (presented_row_le hR le_rfl q))
        (fun q => vs.not_ge (presented_row_le hR le_rfl q))⟩
  · subst v
    rw [if_neg uo,if_pos rfl]
    have ult := lt_of_le_of_ne hu uo
    have us := hb u (Or.inl rfl) ult
    exact ⟨iff_of_true ult.le us.le,
      (tail_rowOne hR D A hYo le_rfl hbig ult).trans
        (tail_rowOne hR D A hNs hNo hsmall us).symm,
      iff_of_false (tail_noRowTwo hR D A nf hYo le_rfl hbig ult)
        (tail_noRowTwo hR D A nf hNs hNo hsmall us)⟩
  · rw [if_neg uo,if_neg vo]
    exact ⟨Iff.rfl,Iff.rfl,Iff.rfl⟩

theorem reach_omega_succ (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    (A : AvoidSupply rows E) (nf : ∀ z, X E<z → rows 2 (X E) z → z=Y E)
    (R : ∀ n : ℕ, rows 1 (X E) (Y E+(n:O))) :
    rows 1 (X E) (Y E+ω+1) := by
  let X := X E
  let Y := Y E
  have hb := reach_omega hR D R
  have hX : X≤Y+ω+1 := le_self_add.trans (le_self_add.trans le_self_add)
  change rows 1 X (Y+ω+1)
  rw [hR.2 1 one_pos (by decide : 1≤2)]
  refine ⟨hX,?_⟩
  intro blocks len n p hs v hv
  match blocks, len with
  | [], _ => exact Iff.rfl
  | [m], _ =>
    constructor
    · rintro ⟨a,ha,hn⟩
      exact ⟨a,fun t => (ha t).trans_le hX,hn⟩
    · rintro ⟨a,ha,hn⟩
      let W (i : ℕ) : O := if h : i<m then a ⟨i,h⟩ else v (i-m)
      have hW : ∀ i<m+n, W i≤Y+ω := by
        intro i hi
        dsimp [W]
        split_ifs with h
        · exact Order.lt_add_one_iff.1 (ha ⟨i,h⟩)
        · exact (hv _ (by omega)).le.trans (le_self_add.trans le_self_add)
      let S := (Finset.range (m+n)).filter (fun i => Y≤W i ∧ W i<Y+ω)
      have H : S.sup (fun i => W i-Y)<ω :=
        (Finset.sup_lt_iff (show (⊥:O)<ω from omega0_pos)).2 fun i hi => by
          exact sub_lt_of_lt_add' (Finset.mem_filter.1 hi).2.1 (Finset.mem_filter.1 hi).2.2
      obtain ⟨B,hB⟩ := lt_omega0.1 H
      let N := B+1
      have pos : 0<N := by dsimp [N];omega
      have hw (i) (hi : i<m+n) (hq : W i<Y+ω) : W i<Y+(N:O) := by
        by_cases h : Y≤W i
        · have eq := Ordinal.add_sub_cancel_of_le h
          have bd : W i-Y ≤ (B:O) := hB ▸ Finset.le_sup (f:=fun i => W i-Y)
            (Finset.mem_filter.2 ⟨Finset.mem_range.2 hi,h,hq⟩)
          have bN : (B:O)<(N:O) := by exact_mod_cast Nat.lt_succ_self B
          rw [←eq]; exact (add_lt_add_iff_left _).2 (bd.trans_lt bN)
        · exact (lt_of_not_ge h).trans_le le_self_add
      let move (x : O) : O := if x=Y+ω then Y+(N:O) else x
      let a' (t : Fin m) := move (a t)
      have hab : ∀ t, a' t<Y+((N+1:ℕ):O) := by
        intro t
        have Ht : Y+(N:O) < Y+((N+1:ℕ):O) := by
          exact (add_lt_add_iff_left _).2 (by exact_mod_cast Nat.lt_succ_self N)
        dsimp [a',move]
        by_cases ht : a t=Y+ω
        · rw [if_pos ht];exact Ht
        · rw [if_neg ht]
          have i : t.val<m+n := by have := t.isLt;omega
          have eq : W t.val=a t := by simp [W,t.isLt]
          exact (eq ▸ hw t.val i (by rw [eq]; exact lt_of_le_of_ne (Order.lt_add_one_iff.1 (ha t)) ht)).trans Ht
      have hs' : p.inScope (m+n) := by simpa using hs
      have st : SameType rows (m+n) W (fun i => move (W i)) := by
        intro i hi j hj
        exact replace_atoms hR D A N pos nf hb (R N) (hW i hi) (hW j hj) (fun z hz ht => by
          rcases hz with rfl | rfl
          · exact hw i hi ht
          · exact hw j hj ht)
      have hm : ¬ ev rows p (fun i => if h : i<m then a' ⟨i,h⟩ else v (i-m)) := by
        intro hp
        apply hn
        change ev rows p W
        refine (eval_congr hR p _ _ _ hs' st).2 ?_
        have eqq (i : ℕ) (hi : i<m+n) :
            (if h : i<m then a' ⟨i,h⟩ else v (i-m))=move (W i) := by
          by_cases im : i<m
          · simp [W,a',im]
          · have q := hv (i-m) (by omega)
            have ne : v (i-m)≠Y+ω := (q.trans_le (le_self_add.trans le_self_add)).ne
            simp only [W,dif_neg im,move,if_neg ne]
        exact (eval_congr_eq hR p hs' eqq).1 hp
      have key := ((hR.2 1 one_pos (by decide) _ _).1 (R (N+1))).2 [m] (by simp) n p hs v hv
      exact key.2 ⟨a',hab,hm⟩
  | _::_::_ , hl => exact absurd hl (by simp)

theorem native_omega_successor (hR : presents (· ≤ 2) false rows) (D : Data rows E)
    (A : AvoidSupply rows E) (nf : ∀ z, X E<z → rows 2 (X E) z → z=Y E)
    (R : ∀ n : ℕ, rows 1 (X E) (Y E+(n:O))) :
    rows 1 (Y E+ω) (Y E+ω+1) :=
  RnCarlsonWilkenTracking.rowOne_succ_of_limit_no_rowTwo_pred hR
    (isSuccLimit_add _ isSuccLimit_omega0) (fun _ hu =>
      tail_noRowTwo hR D A nf (lt_add_pos _ omega0_pos) le_rfl (reach_omega hR D R) hu)

#print axioms reach_omega_succ
#print axioms native_omega_successor
end LogicUnity.CrossRepo.DotCompilerOmegaEndpoint
