import LogicUnity.CrossRepo.RoadCrossRootMainBenchCttTab
import LogicUnity.CrossRepo.RoadCrossRootMainBenchNmvExt

/-!
# The two conditions for levels with a named map

The level `nmv b h` of the lane `named-mover`: one map for all worlds, given by a list b and a strictly increasing rule h on exponents, with exponents from ω on fixed. Its patterns without the map are those of `mrp` with first point 0 (`still`).

* `nmv_news`: **if h is not the identity, then along every α > ω^ω the map gives new names over `still`, and carries information of its own.** The pattern 0, 1, ω, …, ω^n, S(ω^n) = ω^n says that the
  exponent of the last point is not a number, so its least copy has a point from ω^ω on.
-/

namespace LogicUnity.CrossRepo.MainBenchCtt
open Cardinal Ordinal Set
open LogicUnity.CrossRepo.MainMeasSum (sm pw_absorb sm_lt)
open LogicUnity.CrossRepo.MainMeasBoth (plc plc_lt cast_strict right_nl)
open LogicUnity.CrossRepo.MainBench (Level)
open LogicUnity.CrossRepo.MainBenchMrp

set_option autoImplicit false

universe u

/-- The level with the identity as its map: the patterns of `mrp` with first point 0. This is the part without the map; `mrp` itself does not say where 0 is. -/
noncomputable abbrev still : Level.{u+1, u+1} := nmv.{u} [] id

noncomputable def famPart (S : Ordinal.{u} → Ordinal.{u}) : Part still.{u} (fam S) := ⟨id, fun _ => OrderIso.refl _⟩

/-- The names of the part without the map lie below ω^ω. -/
theorem still_named {α : Ordinal.{u}} {x : Iio α} (h : x ∈ Named still.{u} α) : (x : Ordinal.{u}) < ω ^ (ω : Ordinal.{u}) := by
  obtain ⟨P, c, hc, i, rfl⟩ := h
  have hP : CopyN (mv.{u} [] id) P.1 c := hc.1
  obtain ⟨d, hd, e⟩ := mrp_least ⟨P.1.1, P.2.1⟩ α ⟨c, hP.1.1⟩
  have hid : mv.{u} [] id = id := mv_id (by simp [sm]) fun _ => rfl
  have : CopyN (mv.{u} [] id) P.1 d := by
    refine ⟨⟨hd.1, fun i hi => by rw [e i, hi]; rfl⟩, fun i j g => ?_⟩
    have q := hP.2 i j g
    rw [hid] at q ⊢
    obtain rfl := hP.1.1.1.injective (Subtype.ext q)
    rfl
  exact lt_of_le_of_lt (Subtype.coe_le_coe.mpr (hc.2 d this i)) (by rw [e i]; exact MainMeasBoth.pl_dl _ _)

theorem nmv_news {b : List ℕ} {h : ℕ → ℕ} (hh : StrictMono h) (ne : ∃ n, h n ≠ n) {α : Ordinal.{u}} (hα : ω ^ (ω : Ordinal.{u}) < α) :
    News (famPart (mv.{u} b h)) α ∧ Own (famPart (mv.{u} b h)) α := by
  obtain ⟨n₀, h0⟩ := ne
  have big (n : ℕ) (hn : n₀ ≤ n) : n < h n := by
    induction n, hn using Nat.le_induction with
    | base => exact lt_of_le_of_ne (hh.id_le n₀) (Ne.symm h0)
    | succ n _ ih => have : h n < h (n+1) := hh (Nat.lt_succ_self n); omega
  let n := max n₀ (top b)
  obtain ⟨D, G, s, R⟩ := exists_chain (n+1)
  let P : (nmv.{u} b h).Pat := ⟨(D, [(n+1, n+1)]), G, fun p hp => by obtain rfl := List.mem_singleton.mp hp; dsimp only; omega⟩
  -- the pattern occurs, with ω as the last exponent
  let W (i : ℕ) : Ordinal.{u} := if i < n then i else ω + ((i - n : ℕ) : Ordinal.{u})
  have hW : StrictMono W := by
    intro i j l
    simp only [W]
    split_ifs with h1 h2 h2
    · exact Nat.cast_lt.mpr l
    · exact (natCast_lt_omega0 i).trans_le le_self_add
    · omega
    · exact (add_lt_add_iff_left _).mpr (Nat.cast_lt.mpr (by omega))
  have wn : W n = ω := by simp [W]
  have small (i : Fin D.1) : plc W (List.range (n+1)) i.val < α := by
    have a : plc W (List.range (n+1)) i.val ≤ plc W (List.range (n+1)) (n+1) := MainMeasBoth.plc_mono W _ (by have := i.2; omega)
    rw [chain_val hW (Nat.lt_succ_self n), wn] at a
    exact a.trans_lt hα
  have C : CopyN (mv b h) P.1 fun i => (⟨plc W (List.range (n+1)) i.val, small i⟩ : Iio α) := by
    refine (copyN_iff P.2 R _).mpr ⟨W, hW, fun p hp => ?_, fun _ => rfl⟩
    obtain rfl := List.mem_singleton.mp hp
    dsimp only
    rw [chain_val hW (Nat.lt_succ_self n), wn, mv, lift_pw (bar_strict hh), bar_big h le_rfl]
    exact pw_absorb (sm_lt (right_nl cast_strict) fun a _ => natCast_lt_omega0 a) le_rfl
  obtain ⟨c, hc⟩ := nmv_least hh α P ⟨_, C⟩
  have N : News (famPart (mv.{u} b h)) α := by
    let i : Fin D.1 := ⟨n+1, by omega⟩
    refine ⟨c i, ⟨P, c, hc, i, rfl⟩, fun k => absurd (still_named k) (not_lt.mpr ?_)⟩
    obtain ⟨V, hV, eq, E⟩ := (copyN_iff P.2 R c).mp hc.1
    have e : ((show Iio α from c i) : Ordinal.{u}) = ω ^ V n := (E i).trans (chain_val hV (Nat.lt_succ_self n))
    change ω ^ (ω : Ordinal.{u}) ≤ ((show Iio α from c i) : Ordinal.{u})
    rw [e]
    refine opow_le_opow_right omega0_pos (not_lt.mp fun l => ?_)
    obtain ⟨m, hm⟩ := lt_omega0.mp l
    have nm : n ≤ m := by
      have k : ∀ k : ℕ, (k : Ordinal.{u}) ≤ V k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [Nat.cast_succ, ← Order.succ_eq_add_one]; exact Order.succ_le_of_lt (ih.trans_lt (hV (Nat.lt_succ_self k)))
      have := k n; rw [hm] at this; exact Nat.cast_le.mp this
    have q := eq _ (List.mem_singleton.mpr rfl)
    dsimp only at q
    rw [chain_val hV (Nat.lt_succ_self n), hm, mv_pw hh ((le_max_right _ _).trans nm)] at q
    have := Nat.cast_injective ((opow_right_inj one_lt_omega0).mp q)
    have := big m ((le_max_left _ _).trans nm)
    omega
  exact ⟨N, N.own (nmv_least strictMono_id _)⟩

end LogicUnity.CrossRepo.MainBenchCtt
