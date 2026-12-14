import LogicUnity.CrossRepo.DeepTermCompareCofinal

/-! # The ε-fragment comparison: a ζ₀ bound and executed examples

* `nf_lt_zeta`: every fragment value lies below `ζ₀ = φ(2,0)` (with `lt_tower` and the
  tower `tw`, whose values `ε₀, ε_{ε₀}, …` lie in the fragment, this places the fragment's
  values exactly in the ε-notation below ζ₀).
* `#eval` checks of `nf`, `cmp` and `cmp?` on concrete terms (EXECUTED; the comparison
  theorems are `cmp_spec` and `cmp_rank`). -/
namespace LogicUnity.CrossRepo.DeepTermCompare

open Ordinal Order LogicUnity.TrackA LogicUnity.Lanes.AstraA
open LogicUnity.CrossRepo.DeepItems (Term Items Roots Forest Body)
open LogicUnity.CrossRepo.EffectiveFiniteVeblen (Code less plus power plus_spec power_spec)

/-- ζ₀. -/
noncomputable def zeta : O := veblen 2 0

theorem zeta_eps : ε_ zeta = zeta := veblen_veblen_of_lt one_lt_two 0

theorem zeta_pow : ω^zeta = zeta := by
  rw [← veblen_zero_apply]; exact veblen_veblen_of_lt two_pos 0

theorem pow_lt_zeta {a : O} (h : a < zeta) : ω^a < zeta := by
  rw [← zeta_pow] at h ⊢
  exact (opow_lt_opow_iff_right one_lt_omega0).2 (zeta_pow ▸ h)

theorem add_lt_zeta {a b : O} (ha : a < zeta) (hb : b < zeta) : a + b < zeta := by
  have p := isPrincipal_add_omega0_opow zeta
  rw [zeta_pow] at p
  exact p ha hb

theorem eps_lt_zeta {a : O} (h : a < zeta) : ε_ a < zeta := by
  rw [← zeta_eps]; exact (veblen_right_strictMono 1) h

theorem one_lt_zeta : (1:O) < zeta :=
  (one_lt_omega0).trans ((omega0_lt_epsilon 0).trans_le
    (by rw [← zeta_eps]; exact (veblen_right_strictMono 1).monotone (zero_le)))

theorem iota_le {x : Code} (hx : x.Good) : cv (iota x) ≤ cv x + 1 := by
  obtain ⟨_,l⟩ := iota_spec x hx
  have mem : ε_ (cv x + 1) ∈ Above (cv x) :=
    ⟨(lt_add_one _).trans_le (right_le_veblen 1 _),omega0_opow_epsilon _⟩
  exact veblen_le_veblen_iff_right.1 (l.2 mem)

theorem hstep_lt_zeta {c x : Code} (hc : c.Good) (hx : x.Good) (c1 : cv c < zeta)
    (x1 : cv x < zeta) : cv (hstep c x) < zeta := by
  have i1 : cv (iota x) < zeta := (iota_le hx).trans_lt (add_lt_zeta x1 one_lt_zeta)
  have gi := (iota_spec x hx).1
  unfold hstep
  by_cases c0 : c = .zero
  · rw [if_pos c0]
    obtain ⟨pg,pv⟩ := power_spec hx
    rw [(plus_spec x _ hx pg).2,pv]
    exact add_lt_zeta x1 (pow_lt_zeta x1)
  rw [if_neg c0]
  obtain ⟨g1,e1,_⟩ := pred1_spec hc c0
  have p1 : cv (pred1 c) < zeta := (le_add_self.trans e1.le).trans_lt c1
  by_cases p0 : pred1 c = .zero
  · rw [if_pos p0,(epsAt_spec gi).2]
    exact eps_lt_zeta i1
  · rw [if_neg p0]
    obtain ⟨pg,pv⟩ := power_spec g1
    obtain ⟨sg,sv⟩ := plus_spec (iota x) _ gi pg
    rw [(epsAt_spec sg).2,sv,pv]
    exact eps_lt_zeta (add_lt_zeta i1 (pow_lt_zeta p1))

/-- **Every value of the fragment lies below ζ₀.** -/
theorem nf_lt_zeta : ∀ {z} (t : Term z), InF t = true → cv (nf t) < zeta := by
  intro z t
  induction t with
  | nil => intro _; exact veblen_pos
  | node i k hi hk =>
    intro h
    simp only [InF,Bool.and_eq_true] at h
    obtain ⟨pg,pv⟩ := power_spec (nf_good h.2)
    change cv (plus (nf i) (power (nf k))) < zeta
    rw [(plus_spec _ _ (nf_good h.1) pg).2,pv]
    exact add_lt_zeta (hi h.1) (pow_lt_zeta (hk h.2))
  | unit i l hi hl =>
    intro h
    simp only [InF,Bool.and_eq_true] at h
    exact hstep_lt_zeta (nf_good h.2) (nf_good h.1) (hl h.2) (hi h.1)
  | mark => intro h; simp [InF] at h
  | copy => intro h; simp [InF] at h
  | omega => intro h; simp [InF] at h
  | om => intro h; simp [InF] at h
  | kf => intro h; simp [InF] at h

theorem val_lt_zeta {t : Term z} (h : InF t = true) : t.eval.val < zeta :=
  nf_val h ▸ nf_lt_zeta t h

/-! ## Executed examples -/

/-- `unit nil (node nil nil)`: forest value 1, value `ε₀`. -/
def e0 : Items := .unit .nil (.node .nil .nil)
/-- `unit e0 (node nil nil)`: value `ε₁`. -/
def e1 : Items := .unit e0 (.node .nil .nil)
/-- `unit nil (node (node nil nil) nil)`: forest value 2, value `ε_ω`. -/
def eω : Items := .unit .nil (.node (.node .nil .nil) .nil)
/-- `node e0 e0`: value `ε₀ + ω^{ε₀} = ε₀·2`. -/
def e0twice : Items := .node e0 e0

#eval nf e0
#eval nf e1
#eval nf eω
#eval nf (tw 3)
#eval (cmp e1 eω, cmp eω e1, cmp e0twice e1, cmp e0twice e0, cmp (tw 3) (tw 2))
#eval cmp (root (tw 2)) (root eω)
#eval (cmp? (.omega : Items) e0, cmp? e0 e0)

end LogicUnity.CrossRepo.DeepTermCompare

#print axioms LogicUnity.CrossRepo.DeepTermCompare.nf_lt_zeta
#print axioms LogicUnity.CrossRepo.DeepTermCompare.val_lt_zeta
