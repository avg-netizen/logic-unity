import LogicUnity.CrossRepo.DeepTermCompare3Cofinal
import LogicUnity.CrossRepo.DeepTermCompare2Sup

/-! # The fragment `InF3` has supremum exactly Γ₀

A-R1001 (`DeepTermCompare3Cofinal.pend_sup`) proved that the `InF3` items `pend j` are
cofinal in Γ₀. Here the other half: **every `InF3` term has value below Γ₀**
(`InF3_lt_gamma0`), by the induction of `DeepTermCompare2Sup` run on the symbolic
operators `Q`, `T`, `P` of `DeepTermCompare3`: every parameter of a forest operator
(level, threshold, index) stays below Γ₀, and each unit value is `stepAt` of such
parameters, a binary Veblen value below Γ₀. Together: `sup3_eq_gamma0`. -/
namespace LogicUnity.CrossRepo.DeepTermCompare3

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2.Operators
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.FiniteArityVeblenCode (Code less plus power pred1 plus_spec power_spec
  pred1_spec good_zero eval_zero)
open LogicUnity.CrossRepo.DeepTermCompare2 (stepAt stepAt_lt pred1_lt)

local notation "cv" => LogicUnity.CrossRepo.FiniteArityVeblenCode.eval

theorem natC_lt (n : ℕ) : cv (natC n) < Γ₀ := by
  rw [(natC_spec n).2]; exact natCast_lt_gamma n

theorem cmax_lt {a b : Code} (ha : a.Good) (hb : b.Good) (la : cv a < Γ₀) (lb : cv b < Γ₀) :
    cv (cmax a b) < Γ₀ := by
  rw [(cmax_spec ha hb).2]; exact max_lt la lb

theorem plus_lt {a b : Code} (ha : a.Good) (hb : b.Good) (la : cv a < Γ₀) (lb : cv b < Γ₀) :
    cv (plus a b) < Γ₀ := by
  rw [(plus_spec a b ha hb).2]; exact prin_gam la lb

theorem power_lt {a : Code} (ha : a.Good) (la : cv a < Γ₀) : cv (power a) < Γ₀ := by
  rw [(power_spec ha).2]; exact opow_lt_gam la

theorem plus_nat_ne' {o : Code} (ho : o.Good) (o0 : o ≠ .zero) (j : ℕ) :
    plus o (natC (j + 1)) ≠ .zero := by
  apply ne_zero_of_eval
  rw [(plus_spec _ _ ho (natC_spec _).1).2]
  exact (lt_of_lt_of_le (LogicUnity.CrossRepo.FiniteArityVeblenCode.eval_pos_good ho o0)
    le_self_add).ne'

/-- The parameters of a symbolic operator lie below Γ₀. -/
def FOp3.Below : FOp3 → Prop
  | .Q _ => True
  | .T o τ c => cv o < Γ₀ ∧ cv τ < Γ₀ ∧ cv c < Γ₀
  | .P o τ c _ => cv o < Γ₀ ∧ cv τ < Γ₀ ∧ cv c < Γ₀

theorem FOp3.apply_lt {f : FOp3} {x : Code} (hf : f.Good) (hb : f.Below) (hx : x.Good)
    (lx : cv x < Γ₀) : cv (f.apply x) < Γ₀ := by
  obtain ⟨pg, -⟩ := power_spec hx
  have pl := power_lt hx lx
  cases f with
  | Q n =>
    cases n with
    | zero => exact plus_lt hx pg lx pl
    | succ n =>
      obtain ⟨g1, -, -⟩ := pred1_spec pg (power_ne_zero x)
      exact stepAt_lt (natC_spec _).1 (natC_succ_ne n) g1 hx (natC_lt _)
        (pred1_lt pg (power_ne_zero x) pl) lx
  | T o τ c =>
    obtain ⟨go, o0, gτ, gc⟩ := hf
    obtain ⟨lo, lτ, lc⟩ := hb
    exact stepAt_lt go o0 gc (cmax_spec hx gτ).1 lo lc (cmax_lt hx gτ lx lτ)
  | P o τ c k =>
    obtain ⟨go, o0, gτ, gc⟩ := hf
    obtain ⟨lo, lτ, lc⟩ := hb
    cases k with
    | zero =>
      exact stepAt_lt go o0 (plus_spec _ _ gc pg).1 (cmax_spec hx gτ).1 lo (plus_lt gc pg lc pl)
        (cmax_lt hx gτ lx lτ)
    | succ j =>
      obtain ⟨g1, -, -⟩ := pred1_spec pg (power_ne_zero x)
      have gm := (cmax_spec gτ gc).1
      exact stepAt_lt (plus_spec _ _ go (natC_spec _).1).1 (plus_nat_ne' go o0 j) g1
        (cmax_spec hx gm).1 (plus_lt go (natC_spec _).1 lo (natC_lt _))
        (pred1_lt pg (power_ne_zero x) pl) (cmax_lt hx gm lx (cmax_lt gτ gc lτ lc))

theorem FOp3.add_below {f : FOp3} {k : Code} (hf : f.Good) (hb : f.Below) (hk : k.Good)
    (k0 : k ≠ .zero) (lk : cv k < Γ₀) : (f.add k).Below := by
  cases f with
  | Q n => exact ⟨natC_lt _, by rw [eval_zero]; exact gam_pos, pred1_lt hk k0 lk⟩
  | T o τ c =>
    obtain ⟨-, -, -, gc⟩ := hf
    exact ⟨hb.1, hb.2.1, plus_lt gc hk hb.2.2 lk⟩
  | P o τ c j =>
    obtain ⟨go, -, gτ, gc⟩ := hf
    exact ⟨plus_lt go (natC_spec _).1 hb.1 (natC_lt _), cmax_lt gτ gc hb.2.1 hb.2.2,
      pred1_lt hk k0 lk⟩

theorem FOp3.mark_below {f : FOp3} {v : Code} (hf : f.Good) (hb : f.Below) (hv : v.Good)
    (lv : cv v < Γ₀) : (f.mark v).Below := by
  have z : cv Code.zero < Γ₀ := by rw [eval_zero]; exact gam_pos
  cases f with
  | Q n =>
    simp only [FOp3.mark]
    split
    · trivial
    · exact ⟨power_lt hv lv, z, z⟩
  | T o τ c =>
    obtain ⟨go, -, gτ, gc⟩ := hf
    simp only [FOp3.mark]
    split
    · exact hb
    · exact ⟨plus_lt go (power_spec hv).1 hb.1 (power_lt hv lv), cmax_lt gτ gc hb.2.1 hb.2.2, z⟩
  | P o τ c j =>
    obtain ⟨go, -, gτ, gc⟩ := hf
    simp only [FOp3.mark]
    split
    · exact hb
    · exact ⟨plus_lt go (power_spec hv).1 hb.1 (power_lt hv lv), cmax_lt gτ gc hb.2.1 hb.2.2, z⟩

theorem below_gamma3 : ∀ {z} (t : Term z), InF3 t = true →
    cv (nfp3 t).1 < Γ₀ ∧ (z = .forest → (nfp3 t).2.Below) := by
  intro z t
  induction t with
  | nil =>
    intro _
    exact ⟨by change cv Code.zero < Γ₀; rw [eval_zero]; exact gam_pos, fun _ => trivial⟩
  | node i k hi hk =>
    intro h
    simp only [InF3, Bool.and_eq_true] at h
    obtain ⟨li, bi⟩ := hi h.1
    obtain ⟨lk, -⟩ := hk h.2
    have si := nfp3_spec i h.1
    have sk := nfp3_spec k h.2
    obtain ⟨pg, -⟩ := power_spec sk.1
    have lp := power_lt sk.1 lk
    refine ⟨?_, fun hz => ?_⟩
    · change cv (plus (nfp3 i).1 (power (nfp3 k).1)) < Γ₀
      exact plus_lt si.1 pg li lp
    · change ((nfp3 i).2.add (power (nfp3 k).1)).Below
      exact FOp3.add_below (si.2.2.2 hz).1 (bi hz) pg (power_ne_zero _) lp
  | unit i l hi hl =>
    intro h
    simp only [InF3, Bool.and_eq_true] at h
    obtain ⟨li, -⟩ := hi h.1
    obtain ⟨-, bl⟩ := hl h.2
    have si := nfp3_spec i h.1
    have sl := nfp3_spec l h.2
    refine ⟨?_, fun hz => absurd hz (by decide)⟩
    change cv ((nfp3 l).2.apply (nfp3 i).1) < Γ₀
    exact FOp3.apply_lt (sl.2.2.2 rfl).1 (bl rfl) si.1 li
  | mark l b hl hb =>
    intro h
    simp only [InF3, Bool.and_eq_true] at h
    obtain ⟨-, bl⟩ := hl h.1
    obtain ⟨lb, -⟩ := hb h.2
    have sl := nfp3_spec l h.1
    have sb := nfp3_spec b h.2
    refine ⟨by change cv Code.zero < Γ₀; rw [eval_zero]; exact gam_pos, fun _ => ?_⟩
    change ((nfp3 l).2.mark (nfp3 b).1).Below
    exact FOp3.mark_below (sl.2.2.2 rfl).1 (bl rfl) sb.1 lb
  | copy => intro h; simp [InF3] at h
  | omega => intro h; simp [InF3] at h
  | om => intro h; simp [InF3] at h
  | kf => intro h; simp [InF3] at h

/-- **Upper half.** Every `InF3` term has value below Γ₀. -/
theorem InF3_lt_gamma0 {t : Term z} (h : InF3 t = true) : t.eval.val < Γ₀ := by
  rw [← nf3_val h]
  exact (below_gamma3 t h).1

/-- **The supremum of `InF3` is Γ₀.** -/
theorem sup3_eq_gamma0 : ⨆ t : {t : Items // InF3 t = true}, t.1.eval.val = Γ₀ := by
  apply le_antisymm
  · exact Ordinal.iSup_le fun t => (InF3_lt_gamma0 t.2).le
  · rw [← pend_sup]
    exact Ordinal.iSup_le fun j =>
      Ordinal.le_iSup (fun t : {t : Items // InF3 t = true} => t.1.eval.val)
        ⟨pend (j + 1), pend_inF3 _⟩

end LogicUnity.CrossRepo.DeepTermCompare3

#print axioms LogicUnity.CrossRepo.DeepTermCompare3.InF3_lt_gamma0
#print axioms LogicUnity.CrossRepo.DeepTermCompare3.sup3_eq_gamma0
