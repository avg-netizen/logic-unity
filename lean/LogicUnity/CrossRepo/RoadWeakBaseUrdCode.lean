import LogicUnity.CrossRepo.RoadWeakBaseUrdRead
import LogicUnity.CrossRepo.RoadWeakBaseUrdParse

/-!
# WEAK BASE, unique reading, part 6: print(p) is a canonical code, for every legal source p of every model of RCA₀

* `leg_can`: the canonical source of a legal source is legal.
* **`parse_value`**: the parser is defined at Stem ++ R₀(p), and returns a source with the value of p. **`cod_print`**: print(p) is a canonical code. `can_print`: the source of print(p) has the canonical source can p.
* `cod_iff`: the canonical codes are exactly the tapes print(p), p legal. `cLt_print`: their order is the order of the sources.
Parts 4 and 5 are used; no rank occurs.
-/

universe u

namespace LogicUnity.CrossRepo.WeakBase.Urd
variable {𝔐 : Model.{u}} [RCA0 𝔐]
open RCA0

set_option autoImplicit false

section
variable {i k p q u w U : 𝔐.N}

theorem ls_of_wl (h : Skl.Wl w) : Ls w := by
  refine strong1 (R := fun w => Skl.Wl w → Ls w) (by rdd [Skl.sig_wl.ap1, sig_ls.ap1]) (fun w ih h => ?_) w h
  by_cases w0 : w = 0
  · rw [w0]; exact ls_nil
  · obtain ⟨a, b⟩ := h.eq w0
    rw [a, ls_cons]; exact ih _ (tl_lt w0) b
theorem leg_rais (h : Leg p) (k : 𝔐.N) : Leg (rais p k) := by
  refine strong1 (R := fun k => Leg (rais p k)) (by rdd [sig_leg.ap1, fn_rais.app2]) (fun k ih => ?_) k
  rcases zero_or_succ k with rfl | ⟨j, rfl⟩
  · rwa [rais_zero]
  · rw [rais_succ, leg_rai]; exact ih _ (lt_succ_self j)
/-- A source made of a notation that is printable and sorted is legal; so are the kids made of a sum. -/
theorem leg_rea_real (u i : 𝔐.N) : (HP i u → Leg (rea i u)) ∧ (HS i u → Ls (real i u) ∧ ∀ k, k < leng (real i u) → Leg (nth (real i u) k)) := by
  refine strong2 (R := fun u i => (HP i u → Leg (rea i u)) ∧ (HS i u → Ls (real i u) ∧ ∀ k, k < leng (real i u) → Leg (nth (real i u) k)))
    (by rdd [sig_hp.ap2, sig_hs.ap2, sig_leg.ap1, sig_ls.ap1, fn_rea.app2, fn_real.app2, fn_leng.app1, fn_nth.app2]) (fun u ih i => ⟨fun h => ?_, fun h => ?_⟩) u i
  · by_cases u0 : u = 0
    · subst u0; rw [rea_seed]; exact leg_seed
    obtain ⟨-, -, a, b, c, g⟩ := (hp_iff.mp h).resolve_left u0
    obtain ⟨l1, l2, -⟩ := (rea_real (t3 u) (hd u) 0).2 c
    obtain ⟨c1, c2⟩ := (ih _ (t3_lt u0) (hd u)).2 c
    obtain ⟨⟨d1, d2⟩, -⟩ := Skl.digs_spec (E := cpl (hd u) (real (hd u) (t3 u))) (d := leng (t3 u)) (i := 0) (s := t3 u) l2.ge g (by rw [_root_.zero_add]) fun k hk => by
      rw [_root_.zero_add]; exact ((rea_real (t3 u) (hd u) k).2 c).2.2 hk
    rw [rea_ne u0]
    exact leg_rais (leg_mov.mpr ⟨(ih _ (t1_lt u0) _).1 a, (ih _ (t2_lt u0) _).1 b, ⟨c1, c2⟩, ls_of_wl d1, by rw [l1]; exact d2⟩) _
  · by_cases u0 : u = 0
    · subst u0; rw [real_nil, leng_nil]; exact ⟨ls_nil, fun k h => absurd h (not_lt_zero _)⟩
    obtain ⟨o, a, b⟩ := (hs_iff.mp h).resolve_left u0
    obtain ⟨c1, c2⟩ := (ih _ (tl_lt u0) i).2 b
    rw [real_ne u0, if_neg o, ls_cons, leng_cons]
    refine ⟨c1, fun k hk => ?_⟩
    rcases zero_or_succ k with rfl | ⟨j, rfl⟩
    · rw [nth_zero]; exact (ih _ (ato_lt u0) i).1 a
    · rw [nth_succ]; exact c2 j (lt_of_add_lt_add_right hk)
/-- **The canonical source of a legal source is legal.** -/
theorem leg_can (h : Leg p) : Leg (can p) := (leg_rea_real _ _).1 (hp_tid (hp_cp h 0))

/-- **The parser reads each printed tape of rows, and returns a source with the same value.** -/
theorem parse_value (h : Leg p) : prs (app stm (RR 0 p)) ≠ 0 ∧ cp 0 (srcT (app stm (RR 0 p))) = cp 0 p :=
  ⟨(prs_rows h).1, unique_reading (srcT_leg _) h (prs_rows h).2⟩
/-- **print(p) is a canonical code, for every legal source p of every model of RCA₀.** -/
theorem cod_print (h : Leg p) : Cod (prt p) := by
  obtain ⟨a, b⟩ := parse_value (leg_can h)
  exact cod_prt h a (by rw [prt, b]; exact can_eq h)
/-- The source of print(p) has the canonical source of p. -/
theorem can_print (h : Leg p) : can (srcT (prt p)) = can p := by
  obtain ⟨-, b⟩ := parse_value (leg_can h)
  exact can_unique (srcT_leg _) h (by rw [prt, b]; exact can_eq h)
/-- **The canonical codes are exactly the tapes print(p), p legal.** -/
theorem cod_iff : Cod U ↔ ∃ p, Leg p ∧ prt p = U := ⟨fun h => ⟨_, srcT_leg U, h.2⟩, fun ⟨_, h, e⟩ => e ▸ cod_print h⟩
/-- The order of the codes of two sources is the order of the sources. -/
theorem cLt_print (h : Leg p) (k : Leg q) : cLt (prt p) (prt q) ↔ sLt p q := by rw [cLt, can_print h, can_print k, sLt_can h k]
end

end LogicUnity.CrossRepo.WeakBase.Urd
