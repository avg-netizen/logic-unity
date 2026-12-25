"""RoadWeakBaseNtOrdMap: labels by hand; the map from M_Gamma by script from RoadWeakBaseCovLowMap (label of k second, Emb in place of Exk)."""
import re
C='/home/other/storage/projects/palace2/projects/logic-unity/lean/LogicUnity/CrossRepo/'
m=open(C+'RoadWeakBaseCovLowMap.lean').read()
def rep(t,a,b,n=1):
    assert t.count(a)==n,(t.count(a),a); return t.replace(a,b)
head='''import LogicUnity.CrossRepo.RoadWeakBaseNtOrdSys
import LogicUnity.CrossRepo.RoadWeakBaseCovLowExp
import LogicUnity.CrossRepo.RoadWeakBaseCovLowSysEnd

/-!
# WEAK BASE, the well-order for the terms behind all recognized tapes, part 2: the map from M_Γ to the terms, and ntSent ⟹ mgSent over RCA₀

The terms of `ntSent` are those over c, g, h, k, f in which the second place of k is a label: a term over c, h, k. By `cov_nt_prv` the sentence `ntSent` is equivalent to the covering of all recognized tapes.
* **`el_ne`**: the expressions of M_Γ below Γ are the seed and the ⟨0;0,q;s⟩, where q and the atoms of s are again such expressions.
* `Rg u`, `Sg s`: their labels: the seed ↦ c, ⟨0;0,q;s⟩ ↦ k(q, s), a sum [a, …] ↦ h(a, …), the empty sum ↦ c. **`Rg_refl`**: if the label of u is embedded in that of v, then u ≤ v.
* `Qg u`, `Lg s`: the term of an expression of M_Γ and of a sum: ⟨0;p,q;s⟩ ↦ f(p, q, s), ⟨1;0,q;s⟩ ↦ h(q, f(g c, q, s)); ⟨2;0,q;s⟩ ↦ g(f(g c, g c, s)) if q ≡ Γ, and k(f(g c, g c, s), label of q) if q < Γ.
* **`Qg_refl`**: if Qg u is embedded in Qg v, then u ≤ v, for u, v in M_Γ.
* **`nt_mg`: RCA₀ derives ntSent ⟹ mgSent**: Kruskal's theorem for these terms implies that no sequence in M_Γ descends.

Not here: the converse mgSent ⟹ ntSent; anything on the order type. The part after the labels is made by script from `RoadWeakBaseCovLowMap`.
-/

namespace LogicUnity.CrossRepo.WeakBase.Ntg
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i j j' k x y z x' y' z' a b r s t u v w n m p q c d : 𝔐.N}
open RCA0 Ktc WoK
open Swo (seed_le cE_le lt_le raise_le zz)
open NxE.Clo (lt0 cC_lt0 seed_ge lt_one)
open Cml (seed_lt)

set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ### The expressions below Γ -/

/-- **u is in M_Γ and below Γ.** -/
def El (u : 𝔐.N) : Prop := Mg u ∧ cE u gam = .lt
/-- s is a sum in M_Γ, its atoms are below Γ. -/
def Els (s : 𝔐.N) : Prop := Mgs s ∧ (s = 0 ∨ cE (ato s) gam = .lt)
theorem sig_el : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => El (v 0) := by unfold El; odd [OFn.sig, ofn_cE.app2, sig_mg.ap1]
theorem sig_els : Sig0 𝔐 fun v : Fin 1 → 𝔐.N => Els (v 0) := by unfold Els; odd [OFn.sig, ofn_cE.app2, sig_mgs.ap1, Fn.ato]
/-- If a part of Γ is at least u, then u ≤ G([]). -/
theorem le_one (u0 : u ≠ 0) (h : s1 gam u = .gt) : cE u (mv 0 0 0 0) ≠ .gt := by
  obtain ⟨y, t, p, k⟩ := s1_gt.mp h
  rcases p with ⟨e, -⟩ | ⟨e, -⟩ | ⟨-, e, -⟩
  · rw [e, t1_gam] at k
    rw [cE_swap]; revert k; cases cE (mv 0 0 0 0) u <;> simp
  · rw [e, t2_gam, seed_ge u0] at k; cases k
  · exact absurd t3_gam e
/-- **The expressions of M_Γ below Γ**: the seed and the ⟨0;0,q;s⟩ with q and the atoms of s below Γ. -/
theorem el_ne (h : El u) (u0 : u ≠ 0) : u = mv 0 0 (t2 u) (t3 u) ∧ El (t2 u) ∧ Els (t3 u) := by
  obtain ⟨hu, l⟩ := h
  obtain ⟨e, -, -, h2, hs⟩ := (mg_iff.mp hu).resolve_left u0
  obtain ⟨p1, p2, -, p4⟩ := parts u0
  have b2 : El (t2 u) := ⟨h2, (cE_T3 _ u _).2.2.1 p2 l⟩
  have b3 : Els (t3 u) := ⟨hs, or_iff_not_imp_left.mpr fun s0 => (cE_T3 _ u _).2.2.1 (ato_le_of s0 ((mgs_iff.mp hs).resolve_left s0).1 p4) l⟩
  have z {x : 𝔐.N} (h : cE x 0 = .eq) : x = 0 := by by_contra x0; rw [cE_swap, seed_ge x0] at h; cases h
  have t0 (h : cE (t1 u) (mv 0 0 0 0) = .lt) : t1 u = 0 := lt_one h
  have big (n : hd u ≠ 0) : cE (mv 0 0 0 0) u = .lt := by
    rw [cE_ne (mv_ne _ _ _ _) u0, hd_mv, if_pos (pos_iff_ne_zero.mpr n)]
    simp only [s1, S1, S2, t1_mv, t2_mv, seed_ge u0, sel_lt]
    show s3 _ _ = .lt
    rw [s3_eq, t3_mv]; exact cC_zero (tm_ne _ _ _)
  have H : hd u = 0 := by
    by_contra n
    rcases NxE.Clo.low u0 gam_ne l with h | h | ⟨h, -⟩
    · exact le_one u0 h (by rw [cE_swap, big n]; rfl)
    · rw [hd_gam] at h; exact absurd h (_root_.not_lt_zero (a := hd u))
    · exact n (by rw [h, hd_gam])
  have T : t1 u = 0 := by
    rcases NxE.Clo.low u0 gam_ne l with h | h | ⟨-, h | ⟨-, h | ⟨-, h⟩⟩⟩
    · exact t0 ((cE_T3 _ u _).2.1 p1 (le_one u0 h))
    · rw [hd_gam] at h; exact absurd h (_root_.not_lt_zero (a := hd u))
    · rw [t1_gam] at h; exact t0 h
    · rw [t2_gam] at h; exact absurd h lt0
    · rw [t3_gam] at h; exact absurd h cC_lt0
  refine ⟨?_, b2, b3⟩
  conv_lhs => rw [e, H, T]
theorem els_ne (h : Els s) (s0 : s ≠ 0) : op s ≠ 0 ∧ s = tm (op s) 0 (tl s) ∧ (tl s = 0 ∨ cE (ato (tl s)) (ato s) ≠ .gt) ∧ El (ato s) ∧ Els (tl s) := by
  obtain ⟨hs, l⟩ := h
  obtain ⟨o, e, a, b, c⟩ := (mgs_iff.mp hs).resolve_left s0
  have l := l.resolve_left s0
  have a' : tl s = 0 ∨ cE (ato (tl s)) (ato s) ≠ .gt := by
    by_cases t0 : tl s = 0
    · exact .inl t0
    · have := ST_atom (a.resolve_left t0); rw [cA_ne ((mgs_iff.mp c).resolve_left t0).1 o] at this; exact .inr this
  exact ⟨o, e, a', ⟨b, l⟩, c, a'.imp id fun h => (cE_T3 _ (ato s) _).2.2.1 h l⟩

/-! ### Their labels -/

open Classical in
theorem rg_ex : ∃ C L : 𝔐.N → 𝔐.N, Fn (fun v : Fin 1 → 𝔐.N => C (v 0)) ∧ Fn (fun v : Fin 1 → 𝔐.N => L (v 0)) ∧
    (∀ u, C u = if u = 0 then cc else kk (C (t2 u)) (L (t3 u))) ∧ ∀ s, L s = if s = 0 then cc else hh (C (ato s)) (L (tl s)) := by
  obtain ⟨F, hF, e⟩ := rec_one (𝔐 := 𝔐) (H := fun u s => pair (if u = 0 then cc else kk (fst (ent s (t2 u))) (snd (ent s (t3 u))))
      (if u = 0 then cc else hh (fst (ent s (ato u))) (snd (ent s (tl u))))) (by unfold hh kk cc; tdd [Fn.ato])
  refine ⟨fun u => fst (F u), fun u => snd (F u), by rdd [hF.app1], by rdd [hF.app1], fun u => ?_, fun u => ?_⟩
  · obtain ⟨s, h, val⟩ := e u
    beta_reduce; rw [h, fst_pair]
    by_cases u0 : u = 0
    · rw [if_pos u0, if_pos u0]
    · rw [val _ (t2_lt u0), val _ (t3_lt u0)]
  · obtain ⟨s, h, val⟩ := e u
    beta_reduce; rw [h, snd_pair]
    by_cases u0 : u = 0
    · rw [if_pos u0, if_pos u0]
    · rw [val _ (ato_lt u0), val _ (tl_lt u0)]
/-- **The label of an expression below Γ.** -/
noncomputable def Rg (u : 𝔐.N) : 𝔐.N := rg_ex.choose u
/-- The label of a sum. -/
noncomputable def Sg (s : 𝔐.N) : 𝔐.N := rg_ex.choose_spec.choose s
theorem fn_Rg : Fn fun v : Fin 1 → 𝔐.N => Rg (v 0) := rg_ex.choose_spec.choose_spec.1
theorem fn_Sg : Fn fun v : Fin 1 → 𝔐.N => Sg (v 0) := rg_ex.choose_spec.choose_spec.2.1
theorem Rg_0 : Rg (0 : 𝔐.N) = cc := by rw [Rg, rg_ex.choose_spec.choose_spec.2.2.1, if_pos rfl]
theorem Rg_ne (h : u ≠ 0) : Rg u = kk (Rg (t2 u)) (Sg (t3 u)) := by rw [Rg, rg_ex.choose_spec.choose_spec.2.2.1, if_neg h]; rfl
theorem Sg_0 : Sg (0 : 𝔐.N) = cc := by rw [Sg, rg_ex.choose_spec.choose_spec.2.2.2, if_pos rfl]
theorem Sg_ne (h : s ≠ 0) : Sg s = hh (Rg (ato s)) (Sg (tl s)) := by rw [Sg, rg_ex.choose_spec.choose_spec.2.2.2, if_neg h]; rfl
theorem lab_Rg' (u : 𝔐.N) : Lab (Rg u) ∧ Lab (Sg u) := by
  refine strong1 (R := fun u => Lab (Rg u) ∧ Lab (Sg u)) (by rdd [sig_lab.ap1, fn_Rg.app1, fn_Sg.app1]) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · rw [u0, Rg_0, Sg_0]; exact ⟨lab_cc, lab_cc⟩
  · rw [Rg_ne u0, Sg_ne u0]
    exact ⟨lab_kk.mpr ⟨(ih _ (t2_lt u0)).1, (ih _ (t3_lt u0)).2⟩, lab_hh.mpr ⟨(ih _ (ato_lt u0)).1, (ih _ (tl_lt u0)).2⟩⟩
theorem lab_Rg (u : 𝔐.N) : Lab (Rg u) := (lab_Rg' u).1
theorem nk_cc : ¬ Emb (node j x y z) (cc : 𝔐.N) := fun h => node_ne_atom _ _ _ _ _ (emb_atom.mp h)

/-- The four statements for a right side r and a left side l. -/
def Rl (r l : 𝔐.N) : Prop :=
  (El l → El r → Emb (Rg l) (Rg r) → cE l r ≠ .gt) ∧ (El l → Els r → l ≠ 0 → Emb (Rg l) (Sg r) → r ≠ 0 ∧ cE l (ato r) ≠ .gt) ∧
  (Els l → El r → Emb (Sg l) (Rg r) → cC l (tm (r + 1) 0 0) ≠ .gt) ∧ (Els l → Els r → Emb (Sg l) (Sg r) → cC l r ≠ .gt)
theorem sig_rl : Sig0 𝔐 fun v : Fin 2 → 𝔐.N => Rl (v 0) (v 1) := by
  unfold Rl tm; simp only [ne_eq]
  odd [OFn.sig, ofn_cC.app2, ofn_cE.app2, sig_el.ap1, sig_els.ap1, sig_emb.ap2, fn_Rg.app1, fn_Sg.app1, Fn.ato]
theorem rl_all (r l : 𝔐.N) : Rl r l := by
  refine strong2 (R := Rl) sig_rl (fun r ih l => ?_) r l
  have n01 : (0 : 𝔐.N) ≠ 1 := one_ne.symm
  refine ⟨fun hl hr h => ?_, fun hl hr l0 h => ?_, fun hl hr h => ?_, fun hl hr h => ?_⟩
  · -- expression in expression
    by_cases l0 : l = 0
    · rw [l0]; exact seed_le _
    by_cases r0 : r = 0
    · rw [r0, Rg_0, Rg_ne l0] at h; exact absurd h nk_cc
    obtain ⟨el, b2, b3⟩ := el_ne hl l0
    obtain ⟨er, c2, c3⟩ := el_ne hr r0
    obtain ⟨-, p2, -, p4⟩ := parts r0
    have h' := h
    rw [Rg_ne l0, Rg_ne r0] at h
    rcases emb_nn.mp h with (k | k | k) | ⟨-, k, k', -⟩
    · rw [← kk, ← Rg_ne l0] at k; exact cE_le ((ih _ (t2_lt r0) l).1 hl c2 k) p2
    · rw [← kk, ← Rg_ne l0] at k
      obtain ⟨s0, k⟩ := (ih _ (t3_lt r0) l).2.1 hl c3 l0 k
      exact cE_le k (ato_le_of s0 (els_ne c3 s0).1 p4)
    · exact absurd k nk_cc
    · have := mv_mono (mv_ne 0 0 (t2 l) (t3 l)) (mv_ne 0 0 (t2 r) (t3 r)) (by rw [hd_mv, hd_mv]) (by rw [t1_mv]; exact seed_le _)
        (by rw [t2_mv, t2_mv]; exact (ih _ (t2_lt r0) _).1 b2 c2 k) (by rw [t3_mv, t3_mv]; exact (ih _ (t3_lt r0) _).2.2.2 b3 c3 k')
      rwa [← el, ← er] at this
  · -- expression in sum
    by_cases r0 : r = 0
    · rw [r0, Sg_0, Rg_ne l0] at h; exact absurd h nk_cc
    obtain ⟨o, er, so, ha, ht⟩ := els_ne hr r0
    refine ⟨r0, ?_⟩
    rw [Rg_ne l0, Sg_ne r0] at h
    rcases emb_nn.mp h with (k | k | k) | ⟨k, -⟩
    · rw [← kk, ← Rg_ne l0] at k; exact (ih _ (ato_lt r0) l).1 hl ha k
    · rw [← kk, ← Rg_ne l0] at k
      obtain ⟨s0, k⟩ := (ih _ (tl_lt r0) l).2.1 hl ht l0 k
      exact cE_le k (so.resolve_left s0)
    · exact absurd k nk_cc
    · exact absurd k one_ne
  · -- sum in expression
    by_cases l0 : l = 0
    · rw [l0]; exact cC_zero_le _
    by_cases r0 : r = 0
    · rw [r0, Rg_0, Sg_ne l0] at h; exact absurd h nk_cc
    obtain ⟨er, c2, c3⟩ := el_ne hr r0
    obtain ⟨-, p2, -, p4⟩ := parts r0
    rw [Sg_ne l0, Rg_ne r0] at h
    rcases emb_nn.mp h with (k | k | k) | ⟨k, -⟩
    · rw [← hh, ← Sg_ne l0] at k; exact cC_trans ((ih _ (t2_lt r0) l).2.2.1 hl c2 k) (one_mono p2)
    · rw [← hh, ← Sg_ne l0] at k; exact cC_trans ((ih _ (t3_lt r0) l).2.2.2 hl c3 k) p4
    · exact absurd k nk_cc
    · exact absurd k n01
  · -- sum in sum
    by_cases l0 : l = 0
    · rw [l0]; exact cC_zero_le _
    by_cases r0 : r = 0
    · rw [r0, Sg_0, Sg_ne l0] at h; exact absurd h nk_cc
    obtain ⟨o', el, -, ha', ht'⟩ := els_ne hl l0
    obtain ⟨o, er, -, ha, ht⟩ := els_ne hr r0
    rw [Sg_ne l0, Sg_ne r0] at h
    rcases emb_nn.mp h with (k | k | k) | ⟨-, k, k', -⟩
    · rw [← hh, ← Sg_ne l0] at k; exact cC_trans ((ih _ (ato_lt r0) l).2.2.1 hl ha k) (one_le_sum r0 o)
    · rw [← hh, ← Sg_ne l0] at k; exact cC_trans ((ih _ (tl_lt r0) l).2.2.2 hl ht k) (by rw [tl_lt_self (mgs_go hr.1) r0]; simp)
    · exact absurd k nk_cc
    · have h1 := (ih _ (ato_lt r0) _).1 ha' ha k
      have h2 := (ih _ (tl_lt r0) _).2.2.2 ht' ht k'
      rw [cC_ne l0 r0, ST_eq, cA_ne o' o, show xp l = 0 by rw [el, xp_tm], show xp r = 0 by rw [er, xp_tm], cN_refl]
      revert h1 h2; cases cE (ato l) (ato r) <;> simp
/-- **If the label of u is embedded in that of v, then u ≤ v**, for u, v in M_Γ below Γ. -/
theorem Rg_refl (hu : El u) (hv : El v) (h : Emb (Rg u) (Rg v)) : cE u v ≠ .gt := (rl_all v u).1 hu hv h

/-! ### No term with g or f goes into a label -/

theorem gf_lab (b : 𝔐.N) (h : Lab b) : (∀ x, ¬ Emb (gg x) b) ∧ ∀ x y z, ¬ Emb (ff x y z) b := by
  have G {j x y z : 𝔐.N} (j0 : j ≠ 0) (j1 : j ≠ 1) (b : 𝔐.N) (h : Lab b) : ¬ Emb (node j x y z) b := by
    refine strong1 (R := fun b => Lab b → ¬ Emb (node j x y z) b) (by rdd [sig_lab.ap1, sig_emb.ap2]) (fun b ih h k => ?_) b h
    rcases lab_cases h with e | ⟨p, q, e, hp, hq⟩ | ⟨p, q, e, hp, hq⟩
    · rw [e] at k; exact nk_cc k
    · have l := lt_node 0 p q (cc : 𝔐.N)
      rw [e] at k ih
      rcases emb_nn.mp k with (k | k | k) | ⟨k, -⟩
      exacts [ih _ l.1 hp k, ih _ l.2.1 hq k, nk_cc k, j0 k]
    · have l := lt_node 1 p q (cc : 𝔐.N)
      rw [e] at k ih
      rcases emb_nn.mp k with (k | k | k) | ⟨k, -⟩
      exacts [ih _ l.1 hp k, ih _ l.2.1 hq k, nk_cc k, j1 k]
  exact ⟨fun x => G three_ne.1 three_ne.2.1 b h, fun x y z => G two_ne.1 two_ne.2 b h⟩
/-- What goes into a label has parts that go into it. -/
theorem lab_sub (h : Lab b) (e : Emb (node j x y z) b) : Emb x b ∧ Emb y b := by
  refine strong1 (R := fun b => Lab b → Emb (node j x y z) b → Emb x b ∧ Emb y b) (by rdd [sig_lab.ap1, sig_emb.ap2]) (fun b ih h k => ?_) b h e
  have G (i p q : 𝔐.N) (hp : Lab p) (hq : Lab q) (e : b = node i p q cc) : Emb x b ∧ Emb y b := by
    have l := lt_node i p q (cc : 𝔐.N)
    rw [e] at k ih ⊢
    rcases emb_nn.mp k with (k | k | k) | ⟨-, k, k', -⟩
    · have := ih _ l.1 hp k; exact ⟨emb_in (.inl this.1), emb_in (.inl this.2)⟩
    · have := ih _ l.2.1 hq k; exact ⟨emb_in (.inr (.inl this.1)), emb_in (.inr (.inl this.2))⟩
    · exact absurd k nk_cc
    · exact ⟨emb_in (.inl k), emb_in (.inr (.inl k'))⟩
  rcases lab_cases h with e | ⟨p, q, e, hp, hq⟩ | ⟨p, q, e, hp, hq⟩
  · rw [e] at k; exact absurd k nk_cc
  · exact G _ p q hp hq e
  · exact G _ p q hp hq e

'''
body=m[m.index('/-! ### Small facts on the embedding')-0:m.index('/-! ### The values are terms over')]
defs=m[m.index('open Classical in\ntheorem qk_ex'):m.index('/-! ### Small facts on the embedding')]
def ren(t):
    for a,b in [(r'\bMls\b','Mgs'),(r'\bMl\b','Mg'),(r'\bCml\.Shl\b','Shg'),(r'\bell\b','gam'),(r'\bml_','mg_'),(r'\bmls_','mgs_'),(r'\bsig_mls\b','sig_mgs'),(r'\bsig_ml\b','sig_mg'),(r'\bQk\b','Qg'),(r'\bLk\b','Lg'),(r'\bQk_','Qg_'),(r'\bLk_','Lg_'),(r'\bfn_Qk\b','fn_Qg'),(r'\bfn_Lk\b','fn_Lg'),(r'\bqk_ex\b','qg_ex'),(r'\bExk\b','Emb'),(r'\bsig_exk\b','sig_emb'),(r'\blab_refl\b','Rg_refl'),(r'\bfn_lab\b','fn_Rg')]:
        t=re.sub(a,b,t)
    t=t.replace('kk (lab (t2 u)) (ff zz zz (L (t3 u)))','kk (ff zz zz (L (t3 u))) (Rg (t2 u))').replace('kk (lab (t2 u)) (ff zz zz (snd (ent s (t3 u))))','kk (ff zz zz (snd (ent s (t3 u)))) (Rg (t2 u))').replace('kk (lab (t2 u)) (ff zz zz (Lg (t3 u)))','kk (ff zz zz (Lg (t3 u))) (Rg (t2 u))')
    return t.replace('M_ℓ','M_Γ').replace('at most ℓ','at most Γ')
defs=ren(defs)
defs=rep(defs,'fn_Rg.app1, fn_ta.app1, fn_Re.app1, fn_tb.app1, fn_fp.app2','fn_Rg.app1')
small='''/-! ### Small facts on the embedding -/

theorem kff {x' y' z' : 𝔐.N} (h : Emb (ff x y z) (ff x' y' z')) : (Emb (ff x y z) x' ∨ Emb (ff x y z) y' ∨ Emb (ff x y z) z') ∨ Emb x x' ∧ Emb y y' ∧ Emb z z' :=
  (emb_nn.mp h).imp_right fun h => h.2
theorem kgf {x' y' z' : 𝔐.N} (h : Emb (gg x) (ff x' y' z')) : Emb (gg x) x' ∨ Emb (gg x) y' ∨ Emb (gg x) z' :=
  (emb_nn.mp h).resolve_right fun h => three_ne.2.2 h.1
theorem khf {x' y' z' : 𝔐.N} (h : Emb (hh x y) (ff x' y' z')) : Emb (hh x y) x' ∨ Emb (hh x y) y' ∨ Emb (hh x y) z' :=
  (emb_nn.mp h).resolve_right fun h => two_ne.1 h.1.symm
theorem kkf (h : Emb (kk x y) (ff x' y' z')) : Emb (kk x y) x' ∨ Emb (kk x y) y' ∨ Emb (kk x y) z' :=
  (emb_nn.mp h).resolve_right fun h => two_ne.2 h.1.symm
/-- Into h(x′,y′), with another symbol at the root. -/
theorem kxh (n : j ≠ 0) (h : Emb (node j x y z) (hh x' y')) : Emb (node j x y z) x' ∨ Emb (node j x y z) y' := by
  rcases emb_nn.mp h with (h | h | h) | h
  exacts [.inl h, .inr h, absurd h nk_cc, absurd h.1 n]
theorem kfh {x' y' : 𝔐.N} (h : Emb (ff x y z) (hh x' y')) : Emb (ff x y z) x' ∨ Emb (ff x y z) y' := kxh two_ne.1 h
theorem kgh {x' y' : 𝔐.N} (h : Emb (gg x) (hh x' y')) : Emb (gg x) x' ∨ Emb (gg x) y' := kxh three_ne.1 h
theorem kkh (h : Emb (kk x y) (hh x' y')) : Emb (kk x y) x' ∨ Emb (kk x y) y' := kxh one_ne h
theorem khh {x' y' : 𝔐.N} (h : Emb (hh x y) (hh x' y')) : (Emb (hh x y) x' ∨ Emb (hh x y) y') ∨ (Emb x x' ∧ Emb y y') := by
  rcases emb_nn.mp h with (h | h | h) | h
  exacts [.inl (.inl h), .inl (.inr h), absurd h nk_cc, .inr ⟨h.2.1, h.2.2.1⟩]
/-- Into g(s), with another symbol at the root. -/
theorem kxg (n : j ≠ 1 + 1 + 1) (h : Emb (node j x y z) (gg s)) : Emb (node j x y z) s := by
  rcases emb_nn.mp h with (h | h | h) | h
  exacts [absurd h nk_cc, absurd h nk_cc, h, absurd h.1 n]
theorem kfg (h : Emb (ff x y z) (gg s)) : Emb (ff x y z) s := kxg three_ne.2.2.symm h
theorem khg (h : Emb (hh x y) (gg s)) : Emb (hh x y) s := kxg three_ne.1.symm h
theorem kkg (h : Emb (kk x y) (gg s)) : Emb (kk x y) s := kxg three_ne.2.1.symm h
theorem kgg (h : Emb (gg x) (gg s)) : Emb (gg x) s ∨ Emb x s := by
  rcases emb_nn.mp h with (h | h | h) | h
  exacts [absurd h nk_cc, absurd h nk_cc, .inl h, .inr h.2.2.2]
/-- Into k(x′,b), b a label. -/
theorem kfk (l : Lab b) (h : Emb (ff x y z) (kk x' b)) : Emb (ff x y z) x' := by
  rcases emb_nn.mp h with (h | h | h) | h
  exacts [h, absurd h ((gf_lab b l).2 x y z), absurd h nk_cc, absurd h.1 two_ne.2]
theorem khk (l : Lab b) (h : Emb (hh w (ff x y z)) (kk x' b)) : Emb (hh w (ff x y z)) x' := by
  rcases emb_nn.mp h with (h | h | h) | h
  exacts [h, absurd (lab_sub l h).2 ((gf_lab b l).2 x y z), absurd h nk_cc, absurd h.1 one_ne.symm]
theorem kgk (l : Lab b) (h : Emb (gg x) (kk x' b)) : Emb (gg x) x' := by
  rcases emb_nn.mp h with (h | h | h) | h
  exacts [h, absurd h ((gf_lab b l).1 x), absurd h nk_cc, absurd h.1 three_ne.2.1]
theorem kkk (l : Lab b) (h : Emb (kk (ff x y z) a) (kk x' b)) : Emb (kk (ff x y z) a) x' ∨ Emb a b ∧ Emb (ff x y z) x' := by
  rcases emb_nn.mp h with (h | h | h) | h
  exacts [.inl h, absurd (lab_sub l h).1 ((gf_lab b l).2 x y z), absurd h nk_cc, .inr ⟨h.2.2.1, h.2.1⟩]

'''
rest=ren(body[body.index('theorem Qk_cc'):])
rest=rest.replace('kfk h','kfk (lab_Rg _) h').replace('khk h','khk (lab_Rg _) h').replace('kgk h','kgk (lab_Rg _) h').replace('kkk h','kkk (lab_Rg _) h')
rest=rep(rest,'rcases khh h with h | ⟨h1, h2⟩ | ⟨-, h2⟩','rcases khh h with h | ⟨h1, h2⟩')
a=rest.index("        · rw [← eu] at h2; exact raise_le u0 v0 m m' d1 e1"); b=rest.index('\n',a)+1; rest=rest[:a]+rest[b:]
rest=rep(rest,', with exchange allowed in h, then','. then') if False else rest.replace(', with exchange allowed in h,',',')
end='''/-! ### The values are terms of the class -/

theorem nt_zz : Nt (zz : 𝔐.N) := nt_gg.mpr nt_cc
theorem nt_Qg' (u : 𝔐.N) : Nt (Qg u) ∧ Nt (Lg u) := by
  refine strong1 (R := fun u => Nt (Qg u) ∧ Nt (Lg u)) (by rdd [sig_nt.ap1, fn_Qg.app1, fn_Lg.app1]) (fun u ih => ?_) u
  by_cases u0 : u = 0
  · rw [u0, Qg_seed, Lg_nil]; exact ⟨nt_zz, nt_cc⟩
  have a1 := (ih _ (t1_lt u0)).1; have a2 := (ih _ (t2_lt u0)).1; have a3 := (ih _ (t3_lt u0)).2
  refine ⟨?_, by rw [Lg_ne u0]; exact nt_ff.mpr ⟨(ih _ (ato_lt u0)).1, nt_cc, (ih _ (tl_lt u0)).2⟩⟩
  have w := nt_ff.mpr ⟨nt_zz, nt_zz, a3⟩
  rw [Qg, qg_ex.choose_spec.choose_spec.2.2.1]
  split_ifs
  · exact nt_ff.mpr ⟨a1, a2, a3⟩
  · exact nt_hh.mpr ⟨a2, nt_ff.mpr ⟨nt_zz, a2, a3⟩⟩
  · exact nt_kk.mpr ⟨w, lab_Rg _⟩
  · exact nt_gg.mpr w

/-- **If each sequence of these terms has a good pair, then no sequence in M_Γ descends**, in every model of RCA₀. -/
theorem mg_of_nt (w : GoodPairs {t : 𝔐.N | Nt t} Emb) : ¬ ∃ F : Set 𝔐.N, ∃ f : IsFun F, (∀ n, Mg (f.val n)) ∧ ∀ n, cE (f.val (n + 1)) (f.val n) = .lt := by
  rintro ⟨F, f, m, d⟩
  obtain ⟨G, h, e⟩ := Uni.comp_fun f fn_Qg
  obtain ⟨i, j, l, k⟩ := w G h fun n => by rw [e]; exact (nt_Qg' _).1
  rw [e, e] at k
'''
E0=open(C+'RoadWeakBaseCovLowSysEnd.lean').read()
end+=E0[E0.index('  have down (m : 𝔐.N)'):E0.index('  refine refl _ _')].replace('fn_val','Wob.fn_val')+'''  refine Qg_refl (m _) (m _) k ?_
  rw [cE_swap, down p]; rfl

end LogicUnity.CrossRepo.WeakBase.Ntg
#print axioms LogicUnity.CrossRepo.WeakBase.Ntg.Rg_refl
#print axioms LogicUnity.CrossRepo.WeakBase.Ntg.Qg_refl

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn Ktc
set_option autoImplicit false
/-- **RCA₀ derives: Kruskal's theorem for the terms over c, g, h, k, f in which the second place of k contains neither g nor f implies that no sequence in M_Γ descends.** -/
theorem nt_mg : Prv RCA (ntSent ⟹ mgSent) := prv_iff.{0}.mpr fun 𝔐 M => by
  haveI := rca_iff.mp M
  exact sat_imp.mpr fun c => (tru_mgSent 𝔐).mpr (Ntg.mg_of_nt ((tru_ntSent 𝔐).mp c))
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nt_mg
'''
out=head+'/-! ### The map -/\n\n'+defs+small+rest+end
open(__file__.rsplit('/',1)[0]+'/RoadWeakBaseNtOrdMap.lean','w').write(out)
