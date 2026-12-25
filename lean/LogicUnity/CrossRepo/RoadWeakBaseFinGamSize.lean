import LogicUnity.CrossRepo.RoadWeakBaseNtOrdMap
import LogicUnity.CrossRepo.RoadWeakBaseFinTapSize

/-!
# WEAK BASE, the terms of M_Γ in `Nt`: how many rows their tapes have

In every model of RCA₀, for the map `Ntg.Qg` from M_Γ into the terms in `Nt`.
* `wt_Rg`: the label `Rg u` has at most 3·qs u nodes, qs u the number of symbols of u.
* **`wt_Qg`**: `Qg u` has at most 1024·2^(400 qs u) nodes. **`rows_Qg`**: for each k there is k' such that for u with at most k + i symbols the tape of `Qg u` has at most 2^(k'^(i+1)) rows.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap
open LogicUnity.CrossRepo.WeakBase RCA0
open LogicUnity.CrossRepo.WeakBase.Fnf (pw fn_pw pw_add pw_le lt_pw pw_mul pw_succ pw_base)
open LogicUnity.CrossRepo.WeakBase.Ktc (cc gg hh kk ff Nt)
open LogicUnity.CrossRepo.WeakBase.Feq (le_wit G_mono)
open LogicUnity.CrossRepo.WeakBase.Ftp.Tib (qs lz fn_qs fn_lz qs_ne lz_ne sy_s0 lz_zero)
open LogicUnity.CrossRepo.WeakBase.Ntg (Rg Sg fn_Rg fn_Sg Rg_0 Rg_ne Sg_0 Sg_ne Qg Lg fn_Qg fn_Lg Qg_seed Qg_0 Qg_1 Qg_2 Lg_nil Lg_ne nt_Qg')
open LogicUnity.CrossRepo.WeakBase.Swo (zz)

set_option autoImplicit false
set_option linter.unusedSectionVars false

section
variable {𝔐 : Model.{0}} [RCA0 𝔐] {i k s u : 𝔐.N}

theorem wt_Rg (u : 𝔐.N) : wt (Rg u) ≤ 3 * qs u ∧ wt (Sg u) ≤ 3 * lz u := by
  refine strong1 (R := fun u => wt (Rg u) ≤ 3 * qs u ∧ wt (Sg u) ≤ 3 * lz u) (by rdd [fn_wt.app1, fn_Rg.app1, fn_Sg.app1, fn_qs.app1, fn_lz.app1]) (fun u ih => ?_) u
  by_cases h : u = 0
  · rw [h, Rg_0, Sg_0, wt_cc, sy_s0, lz_zero]; exact ⟨le_wit 5 (by ring), le_wit 2 (by ring)⟩
  · constructor
    · rw [Rg_ne h, wt_kk, qs_ne h]
      exact (add_le_add_left (add_le_add (ih _ (t2_lt h)).1 (ih _ (t3_lt h)).2) _).trans (le_wit (3 * hd u + 1 + 3 * qs (t1 u)) (by ring))
    · rw [Sg_ne h, wt_hh, lz_ne h]
      exact (add_le_add_left (add_le_add (ih _ (ato_lt h)).1 (ih _ (tl_lt h)).2) _).trans (le_wit 4 (by ring))

theorem wt_Qg (u : 𝔐.N) : wt (Qg u) ≤ 1024 * E2 (400 * qs u) ∧ wt (Lg u) ≤ 1024 * E2 (400 * lz u) := by
  refine strong1 (R := fun u => wt (Qg u) ≤ 1024 * E2 (400 * qs u) ∧ wt (Lg u) ≤ 1024 * E2 (400 * lz u)) (by rdd [fn_wt.app1, fn_Qg.app1, fn_Lg.app1, fn_qs.app1, fn_lz.app1, fn_pw.app2]) (fun u ih => ?_) u
  have wz : wt (zz : 𝔐.N) = 4 := by rw [show (zz : 𝔐.N) = gg cc from rfl, wt_gg, wt_cc]; ring
  have small {m : 𝔐.N} (n : 𝔐.N) (h : m ≤ 1024) : m ≤ 1024 * E2 n := h.trans ((le_of_eq (by ring)).trans (mul_le _ _ _ _ le_rfl (e2_pos n)))
  by_cases h : u = 0
  · rw [h, Qg_seed, Lg_nil, wz, wt_cc]; exact ⟨small _ (le_wit 1020 (by ring)), small _ (le_wit 1023 (by ring))⟩
  have a1 := (ih _ (t1_lt h)).1
  have a2 := (ih _ (t2_lt h)).1
  have a3 := (ih _ (t3_lt h)).2
  constructor
  · have o := e2_pos (400 * (qs (t1 u) + qs (t2 u) + lz (t3 u)))
    have b1 := a1.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * (qs (t2 u) + lz (t3 u))) (by ring) : 400 * qs (t1 u) ≤ 400 * (qs (t1 u) + qs (t2 u) + lz (t3 u)))))
    have b2 := a2.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * (qs (t1 u) + lz (t3 u))) (by ring) : 400 * qs (t2 u) ≤ 400 * (qs (t1 u) + qs (t2 u) + lz (t3 u)))))
    have b3 := a3.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * (qs (t1 u) + qs (t2 u))) (by ring) : 400 * lz (t3 u) ≤ 400 * (qs (t1 u) + qs (t2 u) + lz (t3 u)))))
    have b4 : wt (Rg (t2 u)) ≤ 3 * E2 (400 * (qs (t1 u) + qs (t2 u) + lz (t3 u))) :=
      (wt_Rg _).1.trans (mul_le _ _ _ _ le_rfl ((le_self_add.trans (lt_pw le_rfl (qs (t2 u)))).trans (e2_le (le_wit (400 * (qs (t1 u) + lz (t3 u)) + 399 * qs (t2 u)) (by ring)))))
    have r : 401 * E2 (400 * (qs (t1 u) + qs (t2 u) + lz (t3 u))) ≤ E2 (400 * qs u) := e2_fac 400 (by rw [qs_ne h]; exact le_wit (400 * hd u) (by ring)) (le_of_eq (by ring))
    refine le_trans ?_ (mul_le _ _ _ _ le_rfl r)
    generalize E2 (400 * (qs (t1 u) + qs (t2 u) + lz (t3 u))) = M at *
    have fin {A : 𝔐.N} (h : A ≤ 3 * (1024 * M) + 20 * M) : A ≤ 1024 * (401 * M) := h.trans (le_wit (407532 * M) (by ring))
    refine fin ?_
    by_cases h0 : hd u = 0
    · rw [Qg_0 h h0, wt_ff]
      exact (add_le_add (add_le_add (add_le_add b1 b2) b3) o).trans (le_wit (19 * M) (by ring))
    by_cases h1 : hd u = 1
    · rw [Qg_1 h h1, wt_hh, wt_ff, wz]
      calc wt (Qg (t2 u)) + (4 + wt (Qg (t2 u)) + wt (Lg (t3 u)) + 1) + 2 = (wt (Qg (t2 u)) + wt (Qg (t2 u)) + wt (Lg (t3 u))) + 7 * 1 := by ring
        _ ≤ (1024 * M + 1024 * M + 1024 * M) + 7 * M := add_le_add (add_le_add (add_le_add b2 b2) b3) (mul_le _ _ _ _ le_rfl o)
        _ ≤ _ := le_wit (13 * M) (by ring)
    have q (c : Qg u = kk (ff zz zz (Lg (t3 u))) (Rg (t2 u)) ∨ Qg u = gg (ff zz zz (Lg (t3 u)))) : wt (Qg u) ≤ 3 * (1024 * M) + 20 * M := by
      rcases c with e | e
      · rw [e, wt_kk, wt_ff, wz]
        calc 4 + 4 + wt (Lg (t3 u)) + 1 + wt (Rg (t2 u)) + 2 = (wt (Lg (t3 u)) + wt (Rg (t2 u))) + 11 * 1 := by ring
          _ ≤ (1024 * M + 3 * M) + 11 * M := add_le_add (add_le_add b3 b4) (mul_le _ _ _ _ le_rfl o)
          _ ≤ _ := le_wit (2054 * M) (by ring)
      · rw [e, wt_gg, wt_ff, wz]
        calc 4 + 4 + wt (Lg (t3 u)) + 1 + 3 = wt (Lg (t3 u)) + 12 * 1 := by ring
          _ ≤ 1024 * M + 12 * M := add_le_add b3 (mul_le _ _ _ _ le_rfl o)
          _ ≤ _ := le_wit (2056 * M) (by ring)
    exact q (by rw [Qg, Ntg.qg_ex.choose_spec.choose_spec.2.2.1, if_neg h, if_neg h0, if_neg h1]; split_ifs; exacts [.inl rfl, .inr rfl])
  · have c1 := (ih _ (ato_lt h)).1
    have c2 := (ih _ (tl_lt h)).2
    have o := e2_pos (400 * (qs (ato u) + lz (tl u)))
    have b1 := c1.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * lz (tl u)) (by ring) : 400 * qs (ato u) ≤ 400 * (qs (ato u) + lz (tl u)))))
    have b2 := c2.trans (mul_le _ _ _ _ le_rfl (e2_le (le_wit (400 * qs (ato u)) (by ring) : 400 * lz (tl u) ≤ 400 * (qs (ato u) + lz (tl u)))))
    have r : 401 * E2 (400 * (qs (ato u) + lz (tl u))) ≤ E2 (400 * lz u) := e2_fac 400 (by rw [lz_ne h]; exact le_wit 400 (by ring)) (le_of_eq (by ring))
    refine le_trans ?_ (mul_le _ _ _ _ le_rfl r)
    generalize E2 (400 * (qs (ato u) + lz (tl u))) = M at *
    rw [Lg_ne h, wt_ff, wt_cc]
    calc wt (Qg (ato u)) + 1 + wt (Lg (tl u)) + 1 = (wt (Qg (ato u)) + wt (Lg (tl u))) + 2 * 1 := by ring
      _ ≤ (1024 * M + 1024 * M) + 2 * M := add_le_add (add_le_add b1 b2) (mul_le _ _ _ _ le_rfl o)
      _ ≤ _ := le_wit (408574 * M) (by ring)
/-- **The rows of the tapes of `Qg u`.** -/
theorem rows_Qg (k : 𝔐.N) : ∃ k' : 𝔐.N, ∀ u i : 𝔐.N, qs u ≤ k + i → leng (RR 0 (Ktc.G (Qg u))) ≤ Fnl.hh k' i := by
  refine ⟨E2 (800 * k + 2849), fun u i h => ?_⟩
  refine (rows_nt _ 0 (nt_Qg' u).1).trans ?_
  have o := e2_pos (400 * qs u)
  have a : 0 + wt (Qg u) + 1 ≤ E2 (400 * (k + i) + 1024) := by
    refine le_trans ?_ (e2_fac 1024 (add_le_add_left (mul_le _ _ _ _ le_rfl h) _) (le_rfl : (1024 + 1 : 𝔐.N) ≤ 1024 + 1))
    calc 0 + wt (Qg u) + 1 ≤ 0 + 1024 * E2 (400 * qs u) + E2 (400 * qs u) := add_le_add (add_le_add_right (wt_Qg u).1 _) o
      _ = _ := by ring
  refine (G_mono a).trans ?_
  unfold Feq.G Fnl.hh
  refine pw_le le_self_add ?_
  rw [pw_mul]
  calc 4 * (E2 (400 * (k + i) + 1024) * E2 (400 * (k + i) + 1024)) = 4 * E2 (400 * (k + i) + 1024 + (400 * (k + i) + 1024)) := by rw [E2, E2, ← pw_add]
    _ ≤ E2 ((800 * k + 2849) * (i + 1)) := e2_fac 3 (le_wit (800 * (k * i) + 2049 * i + 798) (by ring)) (le_of_eq (by ring))
end

#print axioms rows_Qg
end LogicUnity.CrossRepo.WeakBase.FinTap
