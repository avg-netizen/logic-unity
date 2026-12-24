import LogicUnity.CrossRepo.RoadWeakBaseFinTidy
import LogicUnity.CrossRepo.RoadWeakBaseFinChain
import LogicUnity.CrossRepo.RoadWeakBaseSklWord
import LogicUnity.CrossRepo.RoadWeakBaseClosRec

/-!
# WEAK BASE, finite objects: the canonical form keeps the value, and the order of the codes is linear, in every model of RCA₀ (sections 8 and 9 of the paper proof)

* (R0) `cp_rais`. **(8b)** `rea_eq`: real_i(e)⟨i⟩ = e for e printable at i and hereditarily sorted.
* `hp_cp`: p⟨n⟩ is printable at n and hereditarily sorted, for legal p. **(8)** **`can_eq`**: canon(p)⟨0⟩ ≡ p⟨0⟩ for legal p. **L2** `cov_clash`: Cov(U,V) excludes V ≺ U.
* `can_unique`: legal sources with ≡ values have the same canonical source. `cod_total`: two canonical codes are comparable or equal.
* **`cod_lin`**: the canonical codes with their order are a linear order of the model (no hypothesis). **`kt_wo`**: with KT(Σ) they are a well-order of the model.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase
variable {𝔐 : Model.{u}} {n m : ℕ} [RCA0 𝔐]
open RCA0

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### (8b) -/

/-- **(R0)** -/
theorem cp_rais (p k i : 𝔐.N) : cp i (rais p k) = cp (i + k) p := by
  refine strong2 (R := fun k i => cp i (rais p k) = cp (i + k) p) (by rdd [fn_cp.app2, fn_rais.app2]) (fun k ih i => ?_) k i
  rcases zero_or_succ k with rfl | ⟨j, rfl⟩
  · rw [rais_zero, RCA0.add_zero]
  · rw [rais_succ, cp_rai, ih _ (lt_succ_self j)]; congr 1; ac_rfl

theorem rea_ne {u : 𝔐.N} (h : u ≠ 0) (i : 𝔐.N) : rea i u = rais (mov (rea (hd u) (t1 u)) (rea (hd u) (t2 u)) (real (hd u) (t3 u)) (digs (leng (t3 u)) 0 (t3 u))) (mns (hd u) i) :=
  (rea_ex.choose_spec.choose_spec.2.2.1 i u).trans (if_neg h)
open Classical in
theorem real_ne {s : 𝔐.N} (h : s ≠ 0) (i : 𝔐.N) : real i s = cons (if op s = 0 then 0 else rea i (ato s)) (real i (tl s)) := (rea_ex.choose_spec.choose_spec.2.2.2 i s).trans (if_neg h)

theorem rea_real (u i k : 𝔐.N) : (HP i u → cp i (rea i u) = u) ∧ (HS i u → leng (real i u) = leng u ∧ leng (cpl i (real i u)) = leng u ∧ (k < leng u → hd (nth u k) = nth (cpl i (real i u)) k + 1)) := by
  refine strong3 (R := fun u i k => (HP i u → cp i (rea i u) = u) ∧ (HS i u → leng (real i u) = leng u ∧ leng (cpl i (real i u)) = leng u ∧ (k < leng u → hd (nth u k) = nth (cpl i (real i u)) k + 1)))
    (by rdd [sig_hp.ap2, sig_hs.ap2, fn_cp.app2, fn_rea.app2, fn_real.app2, fn_cpl.app2, fn_leng.app1, fn_nth.app2, Fn.hd]) (fun u ih i k => ⟨fun h => ?_, fun h => ?_⟩) u i k
  · by_cases u0 : u = 0
    · subst u0; rw [rea_seed, cp_seed]
    obtain ⟨e, l, a, b, c, g⟩ := (hp_iff.mp h).resolve_left u0
    obtain ⟨l1, l2, -⟩ := (ih _ (t3_lt u0) (hd u) 0).2 c
    have s := Skl.sm_digs (E := cpl (hd u) (real (hd u) (t3 u))) (i := 0) (s := t3 u) g (by rw [l2, _root_.zero_add]) fun k hk => by rw [_root_.zero_add]; exact ((ih _ (t3_lt u0) (hd u) k).2 c).2.2 hk
    rw [l2] at s
    rw [rea_ne u0, cp_rais, mns_add l, cp_mov, (ih _ (t1_lt u0) (hd u) 0).1 a, (ih _ (t2_lt u0) (hd u) 0).1 b, l1, s, ← e]
  · by_cases u0 : u = 0
    · subst u0; rw [real_nil, cpl_nil]; exact ⟨rfl, rfl, fun h => absurd (leng_nil (𝔐 := 𝔐) ▸ h) (not_lt_zero _)⟩
    obtain ⟨o, a, b⟩ := (hs_iff.mp h).resolve_left u0
    obtain ⟨l1, l2, -⟩ := (ih _ (tl_lt u0) i 0).2 b
    rw [real_ne u0, if_neg o, cpl_cons, leng_cons, leng_cons, l1, l2, Skl.leng_ne u0]
    refine ⟨rfl, rfl, fun hk => ?_⟩
    rcases zero_or_succ k with rfl | ⟨j, rfl⟩
    · rw [nth_zero, Skl.nth_hd u0, (ih _ (ato_lt u0) i 0).1 a]; exact (pd_add o).symm
    · rw [nth_succ, Skl.nth_tl u0]; exact ((ih _ (tl_lt u0) i j).2 b).2.2 (lt_of_add_lt_add_right hk)
/-- **(8b)** -/
theorem rea_eq {i e : 𝔐.N} (h : HP i e) : cp i (rea i e) = e := (rea_real e i 0).1 h

/-! ### (8) -/

theorem hs_cons {j h z : 𝔐.N} : HS j (cons h z) ↔ hd h ≠ 0 ∧ HP j (pd (hd h)) ∧ HS j z := by rw [hs_iff, ato, op, hd_cons, tl_cons]; simp
theorem hs_son {j x y : 𝔐.N} (h : HS j x) (k : HS j y) : HS j (son x y) := by
  refine strong1 (R := fun x => HS j x → HS j (son x y)) (by rdd [sig_hs.ap2, fn_son.app2]) (fun x ih h => ?_) x h
  by_cases x0 : x = 0
  · rw [x0, son_zero]; exact k
  by_cases l : ST cE x y = .lt
  · rw [son_lt l]; exact k
  · obtain ⟨a, b, c⟩ := (hs_iff.mp h).resolve_left x0
    rw [son_ge x0 l]; exact hs_cons.mpr ⟨a, b, ih _ (tl_lt x0) c⟩
theorem hs_sadd {j x y : 𝔐.N} (h : HS j x) (k : HS j y) : HS j (sadd x y) := by unfold sadd; split_ifs <;> [exact h; exact hs_son h k]
theorem hs_smul {j x : 𝔐.N} (h : HS j x) (f : 𝔐.N) : HS j (smul x f) := by
  unfold smul; split_ifs with a b
  · exact hs_nil _
  · exact h
  · obtain ⟨p, q, -⟩ := (hs_iff.mp h).resolve_left a
    exact hs_tm.mpr ⟨p, q, hs_nil _⟩
/-- If all base letters of the script t are kids, then each term of its sum has the atom of a kid. -/
theorem hs_sm {j E t : 𝔐.N} (w : Skl.Ws t) (hE : ∀ i, i < leng E → HP j (nth E i)) (h : ∀ q, Skl.Oc q t → q < leng E) : HS j (sm E t) := by
  refine w.ind1 (R := fun t => (∀ q, q < t → Skl.Oc q t → q < leng E) → HS j (sm E t)) (by rdd [Skl.sig_oc.ap2, sig_hs.ap2, fn_sm.app2]) (fun _ => ?_) (fun p h => ?_) (fun s t hs ht a b h => ?_) (fun s t hs _ a _ h => ?_) fun q _ => h q
  · rw [sm_nil]; exact hs_nil _
  · have l := h p (Skl.p_lt_say p) (Skl.oc_say.mpr rfl)
    rw [sm_say, if_pos l]; exact hs_tm.mpr ⟨succ_ne_zero _, by rw [pd_succ]; exact hE _ l, hs_nil _⟩
  · rw [sm_seq]
    exact hs_sadd (a fun q l o => h q (l.trans (Skl.pa_lt_seq _ _).1) (Skl.oc_seq.mpr (.inl o))) (b fun q l o => h q (l.trans (Skl.pa_lt_seq _ _).2) (Skl.oc_seq.mpr (.inr o)))
  · rw [sm_loop]; exact hs_smul (a fun q l o => h q (l.trans (Skl.pa_lt_loop _ _).1) (Skl.oc_loop.mpr o)) _

theorem cpl_nth (n l i : 𝔐.N) : leng (cpl n l) = leng l ∧ (i < leng l → nth (cpl n l) i = cp n (nth l i)) := by
  refine strong2 (R := fun l i => leng (cpl n l) = leng l ∧ (i < leng l → nth (cpl n l) i = cp n (nth l i))) (by rdd [fn_leng.app1, fn_cpl.app2, fn_nth.app2, fn_cp.app2]) (fun l ih i => ?_) l i
  by_cases l0 : l = 0
  · subst l0; rw [cpl_nil]; exact ⟨rfl, fun h => absurd (leng_nil (𝔐 := 𝔐) ▸ h) (not_lt_zero _)⟩
  rw [cpl_ne l0, leng_cons, (ih _ (tl_lt l0) 0).1, Skl.leng_ne l0]
  refine ⟨rfl, fun h => ?_⟩
  rcases zero_or_succ i with rfl | ⟨j, rfl⟩
  · rw [nth_zero, Skl.nth_hd l0]
  · rw [nth_succ, Skl.nth_tl l0]; exact (ih _ (tl_lt l0) j).2 (lt_of_add_lt_add_right h)

/-- **The value p⟨n⟩ of a legal source is printable at n and hereditarily sorted.** -/
theorem hp_cp {p : 𝔐.N} (h : Leg p) (n : 𝔐.N) : HP n (cp n p) := by
  refine strong2 (R := fun p n => Leg p → HP n (cp n p)) (by rdd [sig_leg.ap1, sig_hp.ap2, fn_cp.app2]) (fun p ih n h => ?_) p n h
  by_cases p0 : p = 0
  · rw [p0, cp_seed]; exact hp_seed _
  rcases (leg_iff.mp h).resolve_left p0 with ⟨e, k⟩ | ⟨e, a, b, ⟨-, c⟩, -, d⟩
  · rw [e, cp_rai]; exact hp_mono le_self_add (ih _ (tl_lt p0) (n + 1) k)
  · obtain ⟨l1, l2, l3, -⟩ := mp_lt p0
    have L := (cpl_nth n (mpk p) 0).1
    rw [e, cp_mov]
    refine hp_mv.mpr ⟨le_rfl, ih _ l1 n a, ih _ l2 n b, hs_sm (Skl.ws_rd _ _) (fun i hi => ?_) (fun q o => by rw [L]; exact Skl.oc_rd_lt d o), go_sm _ _⟩
    rw [L] at hi
    rw [(cpl_nth n (mpk p) i).2 hi]; exact ih _ ((nth_le _ _).trans_lt l3) n (c i hi)

/-- canon(p)⟨0⟩ is the tidy form of p⟨0⟩. -/
theorem cp_can {p : 𝔐.N} (h : Leg p) : cp 0 (can p) = tid (cp 0 p) := rea_eq (hp_tid (hp_cp h 0))
/-- **(8)** The canonical source has the value of the source. -/
theorem can_eq {p : 𝔐.N} (h : Leg p) : cE (cp 0 (can p)) (cp 0 p) = .eq := by rw [cp_can h]; exact tid_eq _
/-- The order of the canonical sources is the order of the sources. -/
theorem sLt_can {p q : 𝔐.N} (h : Leg p) (k : Leg q) : sLt (can p) (can q) ↔ sLt p q := by
  have a := can_eq h; have b := can_eq k
  constructor
  · exact fun l => (cE_T3 _ (cp 0 (can q)) _).2.1 ((cE_T3 _ (cp 0 (can p)) _).2.2.1 (le_of_eq' a).2 l) (le_of_eq' b).1
  · exact fun l => (cE_T3 _ (cp 0 q) _).2.1 ((cE_T3 _ (cp 0 p) _).2.2.1 (le_of_eq' a).1 l) (le_of_eq' b).2
/-- The order of the codes is the order of their sources. -/
theorem cLt_iff {U V : 𝔐.N} : cLt U V ↔ sLt (srcT U) (srcT V) := sLt_can (srcT_leg U) (srcT_leg V)
/-- **L2**: covering excludes the order in the other direction. -/
theorem cov_clash {U V : 𝔐.N} (h : Cov U V) : ¬ cLt V U := fun k => cover_clash h.2.2 (cLt_iff.mp k)

/-! ### Section 9 -/

/-- Legal sources with ≡ values have the same canonical source. -/
theorem can_unique {p q : 𝔐.N} (h : Leg p) (k : Leg q) (e : cE (cp 0 p) (cp 0 q) = .eq) : can p = can q := by unfold can; rw [tid_unique (hp_cp h 0) (hp_cp k 0) e]
/-- **Two canonical codes are comparable or equal.** -/
theorem cod_total {U V : 𝔐.N} (h : Cod U) (k : Cod V) : cLt U V ∨ U = V ∨ cLt V U := by
  rcases sLt_total (srcT U) (srcT V) with a | a | a
  · exact .inl (cLt_iff.mpr a)
  · exact .inr (.inr (cLt_iff.mpr a))
  · exact .inr (.inl (cod_eq h k (can_unique (srcT_leg U) (srcT_leg V) a)))
theorem less_cod {U V : 𝔐.N} : Less (relSet fun U V : 𝔐.N => cLt U V) U V ↔ cLt U V := mem_relSet
/-- **The canonical codes with their order are a linear order of the model**, in every model of RCA₀. -/
theorem cod_lin : Lin {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) where
  dom := cod_mem
  graph := relSet_mem sig_clt
  irr U _ h := cLt_irrefl U (less_cod.mp h)
  tr _ _ _ _ _ _ h k := less_cod.mpr (cLt_trans (less_cod.mp h) (less_cod.mp k))
  tot _ _ h k := (cod_total h k).imp less_cod.mpr (Or.imp id less_cod.mpr)
/-- **KT(Σ) ⇒ the order of the canonical codes is a well-order of the model**, in every model of RCA₀. -/
theorem kt_wo (w : KT 𝔐 sig4 sig4) : WO {U : 𝔐.N | Cod U} (relSet fun U V : 𝔐.N => cLt U V) := { cod_lin with nd := no_descent_codes w }

end LogicUnity.CrossRepo.WeakBase
#print axioms LogicUnity.CrossRepo.WeakBase.kt_wo
