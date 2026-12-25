import RoadWeakBaseCovUpEndSum

/-!
# WEAK BASE, the well-order for the covering of the canonical codes, upper side: the three kinds of values, and how they go down

For Lemma 6 of `cover-order/PROOF.md`, section 4, as far as it speaks of expressions only: no names, boxes or terms occur here. In every model of RCA₀.
* **`V0 a b r`** = ⟨0; G(a), G(b); r⟩, **`V1 b r`** = ⟨1; seed, G(b); r⟩, **`V2 q r`** = ⟨2; seed, q; r⟩: the values of the kinds 0, 1, 2, where a, b, r are the sums A₂, A₁, R.
* `bd_V0`, `bd_V1`, `bd_V2`: the members of the sums are below the value, if r contains the seed. `mem_lt`: G(s) is below the value if the atoms of s are. `ell_lt`: ℓ is below the values of the kinds 1 and 2.
* **`V0_lt`, `V1_lt`, `V2_lt`** (the kind stays), **`V1_V0`, `V2_V0`, `V2_V1`** (the kind falls): the steps down.
* `ml_V0`, `ml_V1`, `ml_V2`: the values are in M_ℓ.
* `qm l`, `qp l`: the second place q in kind 2 for a set of labels with the value l, without and with the box g[∗]. `qm_lt`, `qp_lt`, `qp_qm`, `qm_ell`, `qp_ell`: how q goes down.

If no label is left, then l is G([]); so the step needs that the value of each other set of labels is **strictly** above G([]).
-/

namespace LogicUnity.CrossRepo.WeakBase.Cue
variable {𝔐 : Model.{0}} [RCA0 𝔐] {a a' b b' l l' q q' r r' s u x : 𝔐.N}
open RCA0 Ktc Kcn Ksw WoK
open Wob (at' Bd cT_at bd_nil gE_ne gE_bd s3_bd)
open Cup (F F_ne F_same F_less F_pos I I_cmp I_lt bd_I mls_I nq_ins nq_ne bd_mono)
open Cml (Ml Mls ell Om ml_mv ml_seed mls_nil)

set_option autoImplicit false
set_option linter.unusedSectionVars false

noncomputable def V0 (a b r : 𝔐.N) : 𝔐.N := mv 0 (gE a) (gE b) r
noncomputable def V1 (b r : 𝔐.N) : 𝔐.N := mv 1 0 (gE b) r
def V2 (q r : 𝔐.N) : 𝔐.N := mv (1 + 1) 0 q r
theorem fn_V0 : Fn fun v : Fin 3 → 𝔐.N => V0 (v 0) (v 1) (v 2) := by unfold V0 gE; rdd [Fn.mv]
theorem fn_V1 : Fn fun v : Fin 2 → 𝔐.N => V1 (v 0) (v 1) := by unfold V1 gE; rdd [Fn.mv]
theorem fn_V2 : Fn fun v : Fin 2 → 𝔐.N => V2 (v 0) (v 1) := by unfold V2; rdd [Fn.mv]

/-- The forms of values that occur: stage above 0, or a first place that is not the seed. -/
def Vf (u : 𝔐.N) : Prop := u ≠ 0 ∧ (0 < hd u ∨ hd u = 0 ∧ t1 u ≠ 0)
theorem vf_V0 : Vf (V0 a b r) := ⟨mv_ne _ _ _ _, .inr (by rw [V0, hd_mv, t1_mv]; exact ⟨rfl, gE_ne _⟩)⟩
theorem hd_V1 : hd (V1 b r) = 1 := hd_mv _ _ _ _
theorem hd_V2 : hd (V2 q r) = 1 + 1 := hd_mv _ _ _ _
theorem vf_V1 : Vf (V1 b r) := ⟨mv_ne _ _ _ _, .inl (by rw [hd_V1]; exact Ktc.zero_lt_one')⟩
theorem two_pos' : (0 : 𝔐.N) < 1 + 1 := _root_.zero_le.trans_lt (lt_succ_self _)
theorem vf_V2 : Vf (V2 q r) := ⟨mv_ne _ _ _ _, .inl (by rw [hd_V2]; exact two_pos')⟩
/-- **G(s) is below the value iff the atoms of s are.** -/
theorem mem_lt (h : Vf u) : cE (gE s) u = .lt ↔ Bd s u := by rw [gE_bd h.1 h.2, Bd]

/-! ### The members of the sums are below the value -/

theorem bd_two (h : u ≠ 0) (n : cC (t3 u) (cons (at' u) 0) ≠ .eq) (r0 : t3 u ≠ 0) : cE (t1 u) u = .lt ∧ cE (t2 u) u = .lt ∧ Bd (t3 u) u := by
  obtain ⟨p1, p2, p3, p4⟩ := parts h
  refine ⟨p1, ?_, ?_⟩
  · have := fun e => r0 (p3 e)
    revert p2 this; cases cE (t2 u) u <;> simp
  · change cC (t3 u) (cons (at' u) 0) ≠ .gt at p4
    revert p4 n; unfold Bd; cases cC (t3 u) (cons (at' u) 0) <;> simp
theorem bd_V0 : Bd a (V0 a b (I 0 r)) ∧ Bd b (V0 a b (I 0 r)) ∧ Bd (I 0 r) (V0 a b (I 0 r)) := by
  have h := bd_two (u := V0 a b (I 0 r)) vf_V0.1 (by conv in t3 _ => rw [V0, t3_mv]
                                                     exact nq_ne (nq_ins r) vf_V0.1) (by rw [V0, t3_mv]; exact Wob.ins_ne _ _)
  conv at h => { arg 1; rw [show t1 (V0 a b (I 0 r)) = gE a from t1_mv _ _ _ _] }
  rw [show t2 (V0 a b (I 0 r)) = gE b from t2_mv _ _ _ _, show t3 (V0 a b (I 0 r)) = I 0 r from t3_mv _ _ _ _, mem_lt vf_V0, mem_lt vf_V0] at h
  exact h
theorem bd_V1 : Bd b (V1 b (I 0 r)) ∧ Bd (I 0 r) (V1 b (I 0 r)) := by
  have h := bd_two (u := V1 b (I 0 r)) vf_V1.1 (by conv in t3 _ => rw [V1, t3_mv]
                                                   exact nq_ne (nq_ins r) vf_V1.1) (by rw [V1, t3_mv]; exact Wob.ins_ne _ _)
  rw [show t2 (V1 b (I 0 r)) = gE b from t2_mv _ _ _ _, show t3 (V1 b (I 0 r)) = I 0 r from t3_mv _ _ _ _, mem_lt vf_V1] at h
  exact h.2
theorem bd_V2 : cE q (V2 q (I 0 r)) = .lt ∧ Bd (I 0 r) (V2 q (I 0 r)) := by
  have h := bd_two (u := V2 q (I 0 r)) vf_V2.1 (by conv in t3 _ => rw [V2, t3_mv]
                                                   exact nq_ne (nq_ins r) vf_V2.1) (by rw [V2, t3_mv]; exact Wob.ins_ne _ _)
  rw [show t2 (V2 q (I 0 r)) = q from t2_mv _ _ _ _, show t3 (V2 q (I 0 r)) = I 0 r from t3_mv _ _ _ _] at h
  exact h.2

/-! ### The kind stays -/

theorem s3e (v u : 𝔐.N) : S3 cE v u = cC (t3 v) (cons (at' u) 0) := s3_bd v u
theorem same {n p q p' q' : 𝔐.N} (c : sel (cE p' p) (S2 cE (mv n p' q' r') (mv n p q r)) (sel (cE q' q) (cC r' (cons (at' (mv n p q r)) 0)) (cC r' r) .gt) .gt = .lt) : cE (mv n p' q' r') (mv n p q r) = .lt := by
  rw [cE_ne (mv_ne _ _ _ _) (mv_ne _ _ _ _)]
  simp only [hd_mv, lt_irrefl, if_false, s3e, s2, s3, t1_mv, t2_mv, t3_mv]
  revert c
  cases cE p' p <;> simp
  cases cE q' q <;> simp
/-- **Kind 0**: A₂ smaller; or A₂ equal and A₁ smaller; or both equal and R smaller. -/
theorem V0_lt (h : cC a' a = .lt ∧ Bd b' (V0 a b r) ∧ Bd r' (V0 a b r) ∨ cC a' a = .eq ∧ (cC b' b = .lt ∧ Bd r' (V0 a b r) ∨ cC b' b = .eq ∧ cC r' r = .lt)) : cE (V0 a' b' r') (V0 a b r) = .lt := by
  refine same ?_
  rw [cE_gE, cE_gE]
  rcases h with ⟨h, k, m⟩ | ⟨h, ⟨k, m⟩ | ⟨k, m⟩⟩
  · rw [h, sel_lt, S2, t2_mv, show cE (gE b') (mv 0 (gE a) (gE b) r) = .lt from (mem_lt vf_V0).mpr k, sel_lt, s3e, t3_mv]; exact m
  · rw [h, k, sel_eq, sel_lt]; exact m
  · rw [h, k, sel_eq, sel_eq]; exact m
/-- **Kind 1**: A₁ smaller; or A₁ equal and R smaller. -/
theorem V1_lt (h : cC b' b = .lt ∧ Bd r' (V1 b r) ∨ cC b' b = .eq ∧ cC r' r = .lt) : cE (V1 b' r') (V1 b r) = .lt := by
  refine same ?_
  rw [cE_refl, sel_eq, cE_gE]
  rcases h with ⟨k, m⟩ | ⟨k, m⟩
  · rw [k, sel_lt]; exact m
  · rw [k, sel_eq]; exact m
/-- **Kind 2**: q smaller; or q equal and R smaller. -/
theorem V2_lt (h : cE q' q = .lt ∧ Bd r' (V2 q r) ∨ cE q' q = .eq ∧ cC r' r = .lt) : cE (V2 q' r') (V2 q r) = .lt := by
  refine same ?_
  rw [cE_refl, sel_eq]
  rcases h with ⟨k, m⟩ | ⟨k, m⟩
  · rw [k, sel_lt]; exact m
  · rw [k, sel_eq]; exact m

/-! ### The kind falls -/

theorem less {n p q : 𝔐.N} (h : u ≠ 0) (l : n < hd u) (c1 : cE p u = .lt) (c2 : cE q u = .lt) (c3 : Bd r u) : cE (mv n p q r) u = .lt := by
  rw [cE_ne (mv_ne _ _ _ _) h, hd_mv, if_pos l]
  simp only [s1, S1, S2, s3e]
  rw [t1_mv, t2_mv, t3_mv, c1, c2, sel_lt, sel_lt]; exact c3
theorem V1_V0 (h : Bd a' (V1 b r)) (k : Bd b' (V1 b r)) (m : Bd r' (V1 b r)) : cE (V0 a' b' r') (V1 b r) = .lt :=
  less vf_V1.1 (by rw [hd_V1]; exact Ktc.zero_lt_one') ((mem_lt vf_V1).mpr h) ((mem_lt vf_V1).mpr k) m
theorem V2_V0 (h : Bd a' (V2 q r)) (k : Bd b' (V2 q r)) (m : Bd r' (V2 q r)) : cE (V0 a' b' r') (V2 q r) = .lt :=
  less vf_V2.1 (by rw [hd_V2]; exact two_pos') ((mem_lt vf_V2).mpr h) ((mem_lt vf_V2).mpr k) m
theorem V2_V1 (k : Bd b' (V2 q r)) (m : Bd r' (V2 q r)) : cE (V1 b' r') (V2 q r) = .lt :=
  less vf_V2.1 (by rw [hd_V2]; exact lt_succ_self _) (cE_seed vf_V2.1) ((mem_lt vf_V2).mpr k) m
theorem Om_lt (h : 0 < hd u) : cE (Om : 𝔐.N) u = .lt := by
  have u0 : u ≠ 0 := by rintro rfl; rw [show hd (0 : 𝔐.N) = 0 from le_antisymm (hd_le _) _root_.zero_le] at h; exact lt_irrefl _ h
  exact less u0 h (cE_seed u0) (cE_seed u0) (by
    change Bd (cons (at' (mv 0 0 0 0)) 0) u
    rw [Bd, Wob.cC_cons, cT_at, less u0 h (cE_seed u0) (cE_seed u0) (bd_nil _)]; rfl)
/-- **ℓ is below each expression of a stage above 0**, so below the values of the kinds 1 and 2. -/
theorem ell_lt (h : 0 < hd u) : cE (ell : 𝔐.N) u = .lt := by
  have u0 : u ≠ 0 := by rintro rfl; rw [show hd (0 : 𝔐.N) = 0 from le_antisymm (hd_le _) _root_.zero_le] at h; exact lt_irrefl _ h
  exact less u0 h (cE_seed u0) (Om_lt h) (bd_nil _)

/-! ### The values are in M_ℓ -/

theorem ml_gE (h : Mls s) : Ml (gE s) := ml_mv.mpr ⟨.inl rfl, ml_seed, ml_seed, h⟩
theorem ml_V0 (h : Mls a) (k : Mls b) (m : Mls r) : Ml (V0 a b r) := ml_mv.mpr ⟨.inl rfl, ml_gE h, ml_gE k, m⟩
theorem ml_V1 (k : Mls b) (m : Mls r) : Ml (V1 b r) := ml_mv.mpr ⟨.inr (.inl ⟨rfl, rfl⟩), ml_seed, ml_gE k, m⟩
theorem ml_V2 (h : Ml q) (k : cE q ell ≠ .gt) (m : Mls r) : Ml (V2 q r) := ml_mv.mpr ⟨.inr (.inr ⟨rfl, rfl, k⟩), ml_seed, h, m⟩

/-! ### The second place in kind 2 -/

/-- q for labels with the value l, no box g[∗]. -/
noncomputable def qm (l : 𝔐.N) : 𝔐.N := gE (I l 0)
/-- q for labels with the value l, with the box g[∗]. -/
noncomputable def qp (l : 𝔐.N) : 𝔐.N := gE (I l (I 0 0))
theorem qm_lt (h : cE l' l = .lt) : cE (qm l') (qm l) = .lt := by rw [qm, qm, cE_gE]; exact I_lt h _
theorem qp_lt (h : cE l' l = .lt) : cE (qp l') (qp l) = .lt := by rw [qp, qp, cE_gE]; exact I_lt h _
/-- The box g[∗] is lost. -/
theorem qp_qm (l : 𝔐.N) : cE (qm l) (qp l) = .lt := by rw [qm, qp, cE_gE, I_cmp]; exact Wob.lt_ins _ _
theorem om_pos : cE (0 : 𝔐.N) Om = .lt := cE_seed (mv_ne _ _ _ _)
theorem qm_ell (h : cE l ell = .lt) : cE (qm l) ell = .lt := F_less (s := I l 0) (s' := 0) om_pos (bd_I.mpr ⟨h, bd_nil _⟩)
theorem qp_ell (h : cE l ell = .lt) : cE (qp l) ell = .lt := F_less (s := I l (I 0 0)) (s' := 0) om_pos (bd_I.mpr ⟨h, bd_I.mpr ⟨F_pos _ _, bd_nil _⟩⟩)
theorem ml_qm (h : Ml l) : Ml (qm l) := ml_gE (mls_I h mls_nil)
theorem ml_qp (h : Ml l) : Ml (qp l) := ml_gE (mls_I h (mls_I ml_seed mls_nil))

end LogicUnity.CrossRepo.WeakBase.Cue
#print axioms LogicUnity.CrossRepo.WeakBase.Cue.V0_lt
#print axioms LogicUnity.CrossRepo.WeakBase.Cue.ell_lt
