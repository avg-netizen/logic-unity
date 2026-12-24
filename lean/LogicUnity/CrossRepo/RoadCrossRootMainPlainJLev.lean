import LogicUnity.CrossRepo.RoadCrossRootMainPlainJForm

/-!
# J_δ[V] = L_δ[V] if ω·δ = δ

`j_clauses`: the levels J satisfy the recursion of the source. `sys_L`, `sys_J`: both hierarchies in the form of `Sys`; `hi_L`, `hi_J`: and in the form of `Hi`. `levels_agree`: each is contained
in the other at δ with ω·δ = δ, by `rec_sub` twice. No hypothesis on the class V is used.
-/

namespace LogicUnity.CrossRepo.PlainMeas.Jh
open Ordinal
open MainCoitPart (Df)
open MainCoitPart.Rel (Dl Trans' Lev mem_lev lev_succ lev_mono lev_transitive lev_limit)

set_option autoImplicit false

universe u

variable {V : Set ZFSet.{u}}

/-! ### The levels L -/

theorem hi_L (V : Set ZFSet.{u}) : Hi V (Lev V) where
  tr := lev_transitive
  mono := lev_mono
  lim {a} l x hx := by
    obtain ⟨b, hb, k⟩ := mem_lev.mp hx
    exact ⟨Order.succ b, l.succ_lt hb, by rw [lev_succ]; exact k⟩
  cut _ _ h := Dl.cut h

theorem sys_L (V : Set ZFSet.{u}) : Sys (FD V) (Lev V) := by
  have sets (β : Ordinal.{u}) : ∃ u ∈ Lev V (Order.succ β), S u (Lev V β) := by
    obtain ⟨y, hy, h⟩ := Dl.cut (V := V) (a := β) (Q := fun _ => True) Df.true
    exact ⟨y, hy, fun z => (h z).trans (and_iff_left trivial)⟩
  refine ⟨fun β => (sets β).imp fun _ h => h.2, fun {β u} h y => ?_, fun {α y} => ?_, fun {β u} h => ?_⟩
  · rw [fd_eq h (lev_transitive β), lev_succ]
  · rw [mem_lev]; simp only [lev_succ]
  · obtain ⟨w, h1, h2⟩ := sets β; exact S.uniq h2 h ▸ h1

/-! ### The levels J -/

/-- J_{ω·α}[V]. -/
def Kj (V : Set ZFSet.{u}) (α : Ordinal.{u}) : Set ZFSet.{u} := J V (ω * α)

theorem mem_J {δ : Ordinal.{u}} {y : ZFSet.{u}} : y ∈ J V δ ↔ ∃ β, β + ω ≤ δ ∧ (∃ γ, β = ω * γ) ∧ y ∈ RudCl V (J V β) := by
  rw [J]
  exact ⟨fun ⟨β, h⟩ => ⟨β.1, β.2.1, β.2.2, h⟩, fun ⟨β, h1, h2, h3⟩ => ⟨⟨β, h1, h2⟩, h3⟩⟩

theorem mem_Kj {α : Ordinal.{u}} {y : ZFSet.{u}} : y ∈ Kj V α ↔ ∃ β < α, y ∈ RudCl V (Kj V β) := by
  have e (γ : Ordinal.{u}) : ω * γ + ω ≤ ω * α ↔ γ < α := by
    rw [← mul_succ, mul_le_mul_iff_right₀ omega0_pos, Order.succ_le_iff]
  rw [Kj, mem_J]
  constructor
  · rintro ⟨_, h1, ⟨γ, rfl⟩, h3⟩; exact ⟨γ, (e γ).mp h1, h3⟩
  · rintro ⟨γ, h1, h2⟩; exact ⟨_, (e γ).mpr h1, ⟨γ, rfl⟩, h2⟩

/-- A term raises the rank by a finite amount. -/
theorem rank_val (V : Set ZFSet.{u}) (t : Tm.{u}) : ∃ n : ℕ, ∀ (ρ : Ordinal.{u}) (s : ZFSet.{u}), Cst (fun a => a.rank ≤ ρ) t → s.rank ≤ ρ → (val V t s).rank ≤ ρ + n := by
  have pr {ρ : Ordinal.{u}} {a b : ZFSet.{u}} (ha : a.rank ≤ ρ) (hb : b.rank ≤ ρ) : ({a, b} : ZFSet.{u}).rank ≤ ρ + 1 := by
    rw [ZFSet.rank_le_iff]
    intro y hy
    refine Order.lt_add_one_iff.mpr ?_
    rcases ZFSet.mem_pair.mp hy with rfl | rfl; exacts [ha, hb]
  have pp {ρ : Ordinal.{u}} {a b : ZFSet.{u}} (ha : a.rank ≤ ρ) (hb : b.rank ≤ ρ) : (ZFSet.pair a b).rank ≤ ρ + 2 := by
    have h1 : ({a} : ZFSet.{u}).rank ≤ ρ + 1 := by have := pr ha ha; rwa [ZFSet.pair_eq_singleton] at this
    have := pr h1 (pr ha hb)
    rwa [add_assoc, one_add_one_eq_two] at this
  have ps {ρ : Ordinal.{u}} {s : ZFSet.{u}} (h : s.rank ≤ ρ) : (p1 s).rank ≤ ρ ∧ (p2 s).rank ≤ ρ := by
    by_cases c : ∃ a b, s = ZFSet.pair a b
    · obtain ⟨a, b, rfl⟩ := c; rw [p1_pair, p2_pair]; exact ⟨(lt_pl a b).le.trans h, (lt_pr a b).le.trans h⟩
    · rw [p1_not c, p2_not c, ZFSet.rank_empty]; exact ⟨zero_le, zero_le⟩
  have up {ρ : Ordinal.{u}} {m n : ℕ} (h : m ≤ n) : ρ + m ≤ ρ + n := by gcongr
  induction t with
  | con a => exact ⟨0, fun ρ s h _ => h.trans (le_add_right le_rfl)⟩
  | op o =>
    refine ⟨1, fun ρ s _ h => ?_⟩
    obtain ⟨h1, h2⟩ := ps h
    have w {x : ZFSet.{u}} (h : x.rank ≤ ρ) : x.rank ≤ ρ + (1 : ℕ) := h.trans (le_add_right le_rfl)
    cases o with
    | id => exact w h
    | fst => exact w h1
    | snd => exact w h2
    | upr => exact (pr h1 h2).trans_eq (by rw [Nat.cast_one])
    | dif => exact w ((ZFSet.rank_mono fun y hy => (ZFSet.mem_sdiff.mp hy).1).trans h1)
    | cap => exact w ((ZFSet.rank_mono fun y hy => (ZFSet.mem_sep.mp hy).1).trans h)
  | cmp t t' ih ih' =>
    obtain ⟨n, h1⟩ := ih
    obtain ⟨m, h2⟩ := ih'
    refine ⟨m + n, fun ρ s c h => (h1 (ρ + m) _ (c.1.mono fun a k => k.trans (le_add_right le_rfl)) (h2 ρ s c.2 h)).trans_eq ?_⟩
    rw [add_assoc, Nat.cast_add]
  | frk t t' ih ih' =>
    obtain ⟨n, h1⟩ := ih
    obtain ⟨m, h2⟩ := ih'
    refine ⟨max n m + 2, fun ρ s c h => (pp ((h1 ρ s c.1 h).trans (up (le_max_left n m))) ((h2 ρ s c.2 h).trans (up (le_max_right n m)))).trans_eq ?_⟩
    rw [add_assoc]; push_cast; rfl
  | uni t ih =>
    obtain ⟨n, h1⟩ := ih
    refine ⟨2 + n, fun ρ s c h => (ZFSet.rank_le_iff).mpr fun z hz => ?_⟩
    obtain ⟨y, hy, k⟩ := mem_big.mp hz
    obtain ⟨p, q⟩ := ps h
    have := h1 (ρ + 2) (ZFSet.pair y (p2 s)) (Cst.mono (t := t) (fun a k => k.trans (le_add_right le_rfl)) c) (pp ((ZFSet.rank_lt_of_mem hy).le.trans p) q)
    refine (ZFSet.rank_lt_of_mem k).trans_le (this.trans_eq ?_)
    rw [add_assoc]; push_cast; rfl

theorem rank_fr {u y : ZFSet.{u}} (h : y ∈ FR V u) : y.rank < u.rank + ω := by
  obtain ⟨t, c, rfl⟩ := h
  obtain ⟨n, k⟩ := rank_val V t
  exact (k u.rank ∅ (c.mono fun a h => h.elim (fun h => (ZFSet.rank_lt_of_mem h).le) fun e => e ▸ le_rfl) (by simp)).trans_lt (by gcongr; exact natCast_lt_omega0 n)

/-- The levels J are sets. -/
theorem kj_sets (V : Set ZFSet.{u}) (α : Ordinal.{u}) : ∃ u, S u (Kj V α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    choose u hu using ih
    let g : Set.Iio α → Ordinal.{u} := fun β => (u β.1 β.2).rank + ω
    refine ⟨ZFSet.sep (fun z => z ∈ Kj V α) (ZFSet.vonNeumann (⨆ β, g β)), fun z => ⟨fun h => (ZFSet.mem_sep.mp h).2, fun h => ZFSet.mem_sep.mpr ⟨?_, h⟩⟩⟩
    obtain ⟨β, hβ, k⟩ := mem_Kj.mp h
    rw [rudcl_iff (hu β hβ)] at k
    exact ZFSet.mem_vonNeumann.mpr ((rank_fr k).trans_le (Ordinal.le_iSup g ⟨β, hβ⟩))

theorem kj_succ {β : Ordinal.{u}} {u : ZFSet.{u}} (h : S u (Kj V β)) (y : ZFSet.{u}) : y ∈ FR V u ↔ y ∈ Kj V (Order.succ β) := by
  constructor
  · exact fun k => mem_Kj.mpr ⟨β, Order.lt_succ β, by rw [rudcl_iff h]; exact k⟩
  · intro k
    obtain ⟨γ, hγ, k2⟩ := mem_Kj.mp k
    rcases (Order.lt_succ_iff.mp hγ).eq_or_lt with rfl | l
    · rwa [rudcl_iff h] at k2
    · exact elt_mem ((h y).mpr (mem_Kj.mpr ⟨γ, l, k2⟩))

theorem sys_J (V : Set ZFSet.{u}) : Sys (FR V) (Kj V) where
  sets := kj_sets V
  succ := kj_succ
  mem {α y} := by
    rw [mem_Kj]
    refine exists_congr fun β => and_congr_right fun _ => ?_
    obtain ⟨u, hu⟩ := kj_sets V β
    rw [rudcl_iff hu]; exact kj_succ hu y
  self h := (kj_succ h _).mp (self_mem _)

theorem kj_trans (V : Set ZFSet.{u}) (α : Ordinal.{u}) : Trans' (Kj V α) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro y hy z hz
    obtain ⟨β, hβ, k⟩ := mem_Kj.mp hy
    obtain ⟨u, hu⟩ := kj_sets V β
    rw [rudcl_iff hu] at k
    have := fr_trans (V := V) (u := u) (fun x hx y hy => (hu y).mpr (ih β hβ x ((hu x).mp hx) y hy)) y k z hz
    exact mem_Kj.mpr ⟨β, hβ, by rw [rudcl_iff hu]; exact this⟩

theorem hi_J (V : Set ZFSet.{u}) : Hi V (Kj V) where
  tr := kj_trans V
  mono := (sys_J V).mono
  lim {a} l x hx := by
    obtain ⟨b, hb, k⟩ := (sys_J V).mem.mp hx
    exact ⟨Order.succ b, l.succ_lt hb, k⟩
  cut a Q h := by
    obtain ⟨u, hu⟩ := kj_sets V a
    have e (z) : z ∈ ZFSet.sep Q u ↔ z ∈ Kj V a ∧ Q z := by rw [ZFSet.mem_sep, hu]
    have k := dl_def h e
    rw [← fd_eq hu (kj_trans V a)] at k
    exact ⟨_, (kj_succ hu _).mp (fd_sub k), e⟩

/-! ### The theorem -/

/-- **The levels agree at δ with ω·δ = δ.** -/
theorem kj_eq (V : Set ZFSet.{u}) {δ : Ordinal.{u}} (h : ω * δ = δ) : Kj V δ = Lev V δ :=
  subset_antisymm (rec_sub (sys_J V) (hi_L V) (fun _ g => fr_knows (hi_L V) g) h) (rec_sub (sys_L V) (hi_J V) (fun _ g => fd_knows (hi_J V) g) h)

end Jh
open Ordinal

universe u

theorem j_clauses : JClauses.{u} := by
  intro V
  refine ⟨?_, fun γ => ?_, fun l hl => ?_⟩
  · refine Set.eq_empty_iff_forall_notMem.mpr fun y hy => ?_
    obtain ⟨β, h, -⟩ := Jh.mem_J.mp hy
    exact absurd (omega0_pos.trans_le ((le_add_left le_rfl).trans h)) (lt_irrefl _)
  · obtain ⟨u, hu⟩ := Jh.kj_sets V γ
    ext y
    change _ ↔ y ∈ RudCl V (Jh.Kj V γ)
    rw [← mul_succ, Jh.rudcl_iff hu, Jh.kj_succ hu]; exact Iff.rfl
  · ext y
    simp only [Set.mem_iUnion, exists_prop, Set.mem_Iio]
    constructor
    · intro h
      obtain ⟨b, hb, k⟩ := (Jh.hi_J V).lim hl (show y ∈ Jh.Kj V l from h)
      exact ⟨b, hb, k⟩
    · rintro ⟨b, hb, k⟩; exact (Jh.hi_J V).mono hb.le k

theorem levels_agree : LevelsAgree.{u} := fun V δ h => by
  have := Jh.kj_eq V h
  rwa [Jh.Kj, h, ← L_eq] at this

end LogicUnity.CrossRepo.PlainMeas
