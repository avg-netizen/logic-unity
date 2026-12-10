import LogicUnity.TrackA.TransferValues

/-!
# LogicUnity.TrackA.TransferBound

The upper bound for patterns with transfer rows (notes A-R24): every well-formed term of
`U3` has value — hence rank — below `φ(ω, 0)`.

The operator of a limit forest is bounded by a hierarchy over one of the steps `S k`
("least fixed point of `φ(k, ·)` above"): an ordinary limit row raises the index of the
hierarchy, a transfer marker raises the level `k` by one (`op3_bound`).

* `t3_lt_phiOmega` — `Ok x → t3 x < veblen ω 0`.
* `rank3_lt_phiOmega` — `Ok x → HasRankU3 x α → α < veblen ω 0`.
* `rank3_sup` — the ranks of well-formed terms are bounded by `veblen ω 0` and cofinal
  in it.
-/

namespace LogicUnity.TrackA

open Ordinal Order U3

/-! ### Comparison of hierarchies -/

/-- A hierarchy over a smaller step is smaller, if the larger step is monotone. -/
theorem Hier_le_of_le {g g' : Ordinal.{0} → Ordinal.{0}} (hle : ∀ x, g x ≤ g' x)
    (hmono : Monotone g') : ∀ c x : Ordinal.{0}, Hier g c x ≤ Hier g' c x := by
  intro c
  induction c using Ordinal.limitRecOn with
  | zero => intro x; rw [Hier_zero, Hier_zero]; exact hle x
  | add_one c ih =>
    intro x
    rw [Hier_add_one, Hier_add_one]
    apply Ordinal.iSup_le
    intro n
    have hn : ∀ n : ℕ, ∀ y, (Hier g c)^[n] y ≤ (Hier g' c)^[n] y := by
      intro n
      induction n with
      | zero => intro y; exact le_rfl
      | succ n ihn =>
        intro y
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
        exact (ih _).trans (Hier_mono hmono c (ihn y))
    exact (hn n x).trans (Ordinal.le_iSup (fun n : ℕ => (Hier g' c)^[n] x) n)
  | limit c hl ih =>
    intro x
    rw [Hier_limit g hl, Hier_limit g' hl]
    apply Ordinal.iSup_le
    intro μ
    exact (ih μ.1 μ.2 x).trans (Ordinal.le_iSup (fun ν : Set.Iio c => Hier g' ν.1 x) μ)

/-! ### The steps `S k` -/

theorem S_mono (k : ℕ) : Monotone (S k) := fun t t' h =>
  (S_isLeast k t).2 ⟨lt_of_le_of_lt h (lt_S k t'), (S_isLeast k t').1.2⟩

theorem D_le_S (k : ℕ) (t : Ordinal.{0}) : D k t ≤ S k t := by
  have := iter_le_S k t 1
  simpa using this

/-- Closed form of the hierarchy over `S k`, from index 1 on. -/
theorem Hier_S_eq (k : ℕ) {c : Ordinal.{0}} (hc : 1 ≤ c) (x : Ordinal.{0}) :
    ∃ β, β ≤ x + 1 ∧ Hier (S k) c x = veblen ((k : Ordinal.{0}) + 1) (β + ω ^ c) := by
  have hQ := S_isLeast k
  obtain ⟨β, hβ⟩ := fp_range_succ (hQ x).1.2
  refine ⟨β, veblen_le_veblen_iff_right.1 (hβ ▸ S_le hQ x), ?_⟩
  rw [← Hier_absorb (lt_S k) c hc x, ← hβ]
  exact Hier_closed (S k) (isNormal_veblen _) (S_veblen hQ) c β

/-- A bound valid for every index. -/
theorem Hier_S_le (k : ℕ) (c x : Ordinal.{0}) :
    Hier (S k) c x ≤ veblen ((k : Ordinal.{0}) + 1) (x + 1 + ω ^ c) := by
  rcases eq_or_ne c 0 with h0 | h0
  · subst h0
    rw [Hier_zero]
    exact (S_le (S_isLeast k) x).trans (veblen_le_veblen_iff_right.2 le_self_add)
  · obtain ⟨β, hβ, e⟩ := Hier_S_eq k (Order.one_le_iff_pos.2 (pos_iff_ne_zero.2 h0)) x
    rw [e]
    exact veblen_le_veblen_iff_right.2 (add_le_add_left hβ _)

/-- A transfer marker over a level-`k` hierarchy is bounded at level `k + 1`. -/
theorem diag_bound (k : ℕ) (c t : Ordinal.{0}) :
    Hier (S k) (c + ω ^ t) t ≤ Hier (S (k + 1)) (c + 1) t := by
  have h1 : (1 : Ordinal.{0}) ≤ c + 1 := le_add_self
  obtain ⟨β, _, e⟩ := Hier_S_eq (k + 1) h1 t
  set θ := Hier (S (k + 1)) (c + 1) t with hθ
  have hfix : veblen ((k : Ordinal.{0}) + 1) θ = θ := by
    rw [e, Nat.cast_succ]
    exact veblen_veblen_of_lt (lt_add_one _) _
  have hpow : ω ^ θ = θ := by
    have := veblen_eq_self_of_le (zero_le : (0 : Ordinal.{0}) ≤ (k : Ordinal.{0}) + 1) hfix
    rwa [veblen_zero_apply] at this
  have hprin : IsPrincipal (· + ·) θ := by rw [← hpow]; exact isPrincipal_add_omega0_opow θ
  have hopow : ∀ {y : Ordinal.{0}}, y < θ → ω ^ y < θ := fun {y} hy => by
    have := (opow_lt_opow_iff_right one_lt_omega0).2 hy
    rwa [hpow] at this
  have htθ : t < θ := lt_Hier (lt_S (k + 1)) _ t
  have hcθ : c < θ := by
    have h2 : c + 1 ≤ θ := by
      rw [e]
      exact ((right_le_opow (c + 1) one_lt_omega0).trans le_add_self).trans (right_le_veblen _ _)
    exact lt_of_lt_of_le (lt_add_one c) h2
  have h1θ : (1 : Ordinal.{0}) < θ := by
    have := hopow (lt_of_le_of_lt zero_le htθ)
    simpa using this
  have hidx : t + 1 + ω ^ (c + ω ^ t) < θ :=
    hprin (hprin htθ h1θ) (hopow (hprin hcθ (hopow htθ)))
  exact (Hier_S_le k _ t).trans (lt_of_lt_of_eq (veblen_lt_veblen_iff_right.2 hidx) hfix).le

/-! ### `φ(ω, 0)` -/

/-- `φ(ω, 0)`. -/
noncomputable def phiOmega : Ordinal.{0} := veblen ω 0

theorem veblen_nat_phiOmega (j : ℕ) : veblen (j : Ordinal.{0}) phiOmega = phiOmega :=
  veblen_veblen_of_lt (natCast_lt_omega0 j) 0

theorem opow_phiOmega : ω ^ phiOmega = phiOmega := by
  have := veblen_nat_phiOmega 0
  rwa [Nat.cast_zero, veblen_zero_apply] at this

theorem prin_phiOmega : IsPrincipal (· + ·) phiOmega := by
  rw [← opow_phiOmega]; exact isPrincipal_add_omega0_opow _

theorem opow_lt_phiOmega {y : Ordinal.{0}} (h : y < phiOmega) : ω ^ y < phiOmega := by
  have := (opow_lt_opow_iff_right one_lt_omega0).2 h
  rwa [opow_phiOmega] at this

theorem one_lt_phiOmega : (1 : Ordinal.{0}) < phiOmega := by
  have := opow_lt_phiOmega (veblen_pos : (0 : Ordinal.{0}) < veblen ω 0)
  simpa using this

theorem veblen_lt_phiOmega (j : ℕ) {y : Ordinal.{0}} (h : y < phiOmega) :
    veblen (j : Ordinal.{0}) y < phiOmega :=
  lt_of_lt_of_eq (veblen_lt_veblen_iff_right.2 h) (veblen_nat_phiOmega j)

/-! ### The bound -/

/-- Values of items are below `φ(ω, 0)`; operators of limit forests are bounded by a
hierarchy over some `S k` at an index below `φ(ω, 0)`. -/
theorem op3_bound (x : U3) :
    (Ok x → t3 x < phiOmega) ∧
    (OkF x → ∃ (k : ℕ) (c : Ordinal.{0}), c < phiOmega ∧ ∀ t, op3 x t ≤ Hier (S k) c t) := by
  induction x with
  | nil =>
    refine ⟨fun _ => veblen_pos, fun _ => ⟨0, 0, veblen_pos, fun t => ?_⟩⟩
    rw [Hier_zero]
    exact D_le_S 0 t
  | child i k ihi ihk =>
    refine ⟨fun h => ?_, fun h => ?_⟩
    · cases h with
      | child hi hk =>
        exact prin_phiOmega (ihi.1 hi) (opow_lt_phiOmega (ihk.1 hk))
    · cases h with
      | root hl hk =>
        obtain ⟨j, c, hc, hb⟩ := ihi.2 hl
        refine ⟨j, c + ω ^ t3 k, prin_phiOmega hc (opow_lt_phiOmega (ihk.1 hk)), fun t => ?_⟩
        show Hier (op3 i) (ω ^ t3 k) t ≤ _
        refine (Hier_le_of_le hb (Hier_mono (S_mono j) c) _ t).trans ?_
        rw [Hier_add (lt_S j) c _ t]
  | unit i l ihi ihl =>
    refine ⟨fun h => ?_, fun h => by cases h⟩
    cases h with
    | unit hi hl =>
      obtain ⟨j, c, hc, hb⟩ := ihl.2 hl
      have ht := ihi.1 hi
      show op3 l (t3 i) < phiOmega
      refine lt_of_le_of_lt ((hb _).trans (Hier_S_le j c _)) ?_
      have hidx : t3 i + 1 + ω ^ c < phiOmega :=
        prin_phiOmega (prin_phiOmega ht one_lt_phiOmega) (opow_lt_phiOmega hc)
      have := veblen_lt_phiOmega (j + 1) hidx
      rwa [Nat.cast_succ] at this
  | tr i ihi =>
    refine ⟨fun h => (by cases h), fun h => ?_⟩
    cases h with
    | tr hl =>
      obtain ⟨j, c, hc, hb⟩ := ihi.2 hl
      refine ⟨j + 1, c + 1, prin_phiOmega hc one_lt_phiOmega, fun t => ?_⟩
      show Hier (op3 i) (ω ^ t) t ≤ _
      refine (Hier_le_of_le hb (Hier_mono (S_mono j) c) _ t).trans ?_
      rw [Hier_add (lt_S j) c _ t]
      exact diag_bound j c t

/-- **Every pattern with transfer rows has value below `φ(ω, 0)`.** -/
theorem t3_lt_phiOmega {x : U3} (h : Ok x) : t3 x < veblen ω 0 := (op3_bound x).1 h

/-- **Every rank of a well-formed term is below `φ(ω, 0)`.** -/
theorem rank3_lt_phiOmega {x : U3} (h : Ok x) {α : Ordinal.{0}} (hα : HasRankU3 x α) :
    α < veblen ω 0 := by
  rw [(hasRankU3_iff h α).1 hα]; exact t3_lt_phiOmega h

/-- The ranks of well-formed terms have supremum exactly `φ(ω, 0)`: all are below it, and
they are cofinal in it. -/
theorem rank3_sup :
    (∀ (x : U3) (α : Ordinal.{0}), Ok x → HasRankU3 x α → α < veblen ω 0) ∧
    (∀ α : Ordinal.{0}, α < veblen ω 0 → ∃ x : U3, Ok x ∧ ∃ β, α < β ∧ HasRankU3 x β) :=
  ⟨fun _ _ h hα => rank3_lt_phiOmega h hα, fun _ h => transfer_ranks_cofinal h⟩

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.t3_lt_phiOmega
#print axioms LogicUnity.TrackA.rank3_sup
