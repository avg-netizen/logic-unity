import LogicUnity.TrackA.RankFour

/-!
# LogicUnity.TrackA.MarkerValues

Ranks of named marker forests (notes A-R30), by `theorem_J4` and the closed forms of
`MarkerHier.lean`.

* `rank_thetaOmega4` — a marker with a leaf child: `φ(ω, 0)`.
* `rank_omegaOmega4` — that marker, then a leaf limit row: `φ(ω, ω)`.
* `rank_omegaSucc4` — that marker, a marker, a leaf limit row: `φ(ω + 1, 0)`.
* `rank_tower` — the tower: the child of the marker carries a unit whose marker has a
  child, …: `φ(ω,0), φ(φ(ω,0),0), …`.
* `tower_cofinal` — the ranks of well-formed marker forests are cofinal in `Γ₀`.
-/

namespace LogicUnity.TrackA

open Ordinal Order U4

/-- Over the start operator, `MH` is `DD`. -/
theorem MH_start : ∀ i : Ordinal.{0}, MH (fun t : Ordinal.{0} => t + ω ^ t) i = DD i := by
  intro i
  induction i using Ordinal.limitRecOn with
  | zero => rw [MH_zero, DD_zero]
  | add_one i ih => rw [MH_add_one, DD_add_one, ih]
  | limit l hl ih =>
    funext t
    rw [MH_limit _ hl, DD_limit hl]
    have e : (fun μ : Set.Iio l => MH (fun t : Ordinal.{0} => t + ω ^ t) μ.1 t)
        = fun μ : Set.Iio l => DD μ.1 t := funext fun μ => by rw [ih μ.1 μ.2]
    rw [e]

theorem eps_of_veblen {a : Ordinal.{0}} (ha : 0 < a) (b : Ordinal.{0}) :
    ω ^ veblen a b = veblen a b := by
  have := veblen_veblen_of_lt (o₁ := 0) (o₂ := a) ha b
  rwa [veblen_zero_apply] at this

/-- Root, child, and on the child the items `X`. -/
def place4 (X : U4) : U4 := .child .nil (.child .nil X)

theorem ok_place4 {X : U4} (h : Ok X) : Ok (place4 X) := Ok.child Ok.nil (Ok.child Ok.nil h)

theorem t4_place4 (X : U4) : t4 (place4 X) = ω ^ ω ^ t4 X := by
  show (0 : Ordinal.{0}) + ω ^ ((0 : Ordinal.{0}) + ω ^ t4 X) = _
  rw [zero_add, zero_add]

/-- A unit at an empty node whose limit forest is one marker with a leaf child. -/
def markerLeaf : U4 := .unit .nil (.tr .nil (.child .nil .nil))

theorem ok_markerLeaf : Ok markerLeaf :=
  Ok.unit Ok.nil (OkF.tr OkF.nil (Ok.child Ok.nil Ok.nil))

theorem t4_markerLeaf : t4 markerLeaf = veblen ω 0 := by
  show MH (fun t : Ordinal.{0} => t + ω ^ t) (ω ^ ((0 : Ordinal.{0}) + ω ^ (0 : Ordinal.{0}))) 0 = _
  rw [opow_zero, zero_add, opow_one, MH_start]
  exact DD_omega_zero

/-- **`Θ_ω` as a marker forest has rank `φ(ω, 0)`.** -/
theorem rank_thetaOmega4 : HasRankU4 (place4 markerLeaf) (veblen ω 0) := by
  have h := theorem_J4 (ok_place4 ok_markerLeaf)
  rwa [t4_place4, t4_markerLeaf, eps_of_veblen omega0_pos, eps_of_veblen omega0_pos] at h

/-- The marker with a leaf child, then a leaf limit row. -/
def omegaOmega : U4 := .unit .nil (.child (.tr .nil (.child .nil .nil)) .nil)

/-- **Rank `φ(ω, ω)`.** -/
theorem rank_omegaOmega4 : HasRankU4 (place4 omegaOmega) (veblen ω ω) := by
  have hok : Ok omegaOmega :=
    Ok.unit Ok.nil (OkF.root (OkF.tr OkF.nil (Ok.child Ok.nil Ok.nil)) Ok.nil)
  have hv : t4 omegaOmega = veblen ω ω := by
    show Hier (MH (fun t : Ordinal.{0} => t + ω ^ t)
      (ω ^ ((0 : Ordinal.{0}) + ω ^ (0 : Ordinal.{0})))) (ω ^ (0 : Ordinal.{0})) 0 = _
    rw [opow_zero, zero_add, opow_one, MH_start]
    exact value_omega_omega
  have h := theorem_J4 (ok_place4 hok)
  rwa [t4_place4, hv, eps_of_veblen omega0_pos, eps_of_veblen omega0_pos] at h

/-- The marker with a leaf child, a plain marker, then a leaf limit row. -/
def omegaSucc : U4 := .unit .nil (.child (.tr (.tr .nil (.child .nil .nil)) .nil) .nil)

/-- **Rank `φ(ω + 1, 0)`.** -/
theorem rank_omegaSucc4 : HasRankU4 (place4 omegaSucc) (veblen (ω + 1) 0) := by
  have hok : Ok omegaSucc :=
    Ok.unit Ok.nil (OkF.root (OkF.tr (OkF.tr OkF.nil (Ok.child Ok.nil Ok.nil)) Ok.nil) Ok.nil)
  have hv : t4 omegaSucc = veblen (ω + 1) 0 := by
    show Hier (MH (MH (fun t : Ordinal.{0} => t + ω ^ t)
      (ω ^ ((0 : Ordinal.{0}) + ω ^ (0 : Ordinal.{0})))) (ω ^ (0 : Ordinal.{0})))
      (ω ^ (0 : Ordinal.{0})) 0 = _
    rw [opow_zero, zero_add, opow_one,
      MH_add (fun t => lt_add_of_pos_right t (opow_pos t omega0_pos)), MH_start]
    exact value_omega_succ
  have h := theorem_J4 (ok_place4 hok)
  have hpos : (0 : Ordinal.{0}) < ω + 1 := lt_of_lt_of_le omega0_pos le_self_add
  rwa [t4_place4, hv, eps_of_veblen hpos, eps_of_veblen hpos] at h

/-! ### The tower -/

/-- `G_0`: a marker with a leaf child; `G_(n+1)`: a marker whose child carries `G_n`. -/
def gamTerm : ℕ → U4
  | 0 => markerLeaf
  | n + 1 => .unit .nil (.tr .nil (.child .nil (gamTerm n)))

theorem ok_gamTerm : ∀ n, Ok (gamTerm n)
  | 0 => ok_markerLeaf
  | n + 1 => Ok.unit Ok.nil (OkF.tr OkF.nil (Ok.child Ok.nil (ok_gamTerm n)))

theorem gamSeq_limit (n : ℕ) : IsSuccLimit (gamSeq n) := by
  obtain ⟨a, ha, hlt, _⟩ := gamSeq_facts n
  have := isSuccLimit_opow_left isSuccLimit_omega0 (lt_trans ha hlt).ne'
  rwa [gamSeq_eps] at this

theorem t4_gamTerm : ∀ n, t4 (gamTerm n) = gamSeq n
  | 0 => t4_markerLeaf
  | n + 1 => by
    show MH (fun t : Ordinal.{0} => t + ω ^ t)
      (ω ^ ((0 : Ordinal.{0}) + ω ^ t4 (gamTerm n))) 0 = veblen (gamSeq n) 0
    rw [t4_gamTerm n, zero_add, gamSeq_eps, gamSeq_eps, MH_start]
    exact DD_limit_zero (gamSeq_limit n)

/-- **The tower has ranks `φ(ω,0), φ(φ(ω,0),0), …`.** -/
theorem rank_tower (n : ℕ) : HasRankU4 (place4 (gamTerm n)) (gamSeq n) := by
  have h := theorem_J4 (ok_place4 (ok_gamTerm n))
  rwa [t4_place4, t4_gamTerm, gamSeq_eps, gamSeq_eps] at h

/-- **The ranks of well-formed marker forests are cofinal in `Γ₀`.** -/
theorem tower_cofinal {α : Ordinal.{0}} (h : α < Γ₀) :
    ∃ x : U4, Ok x ∧ ∃ β, α < β ∧ HasRankU4 x β := by
  rw [← iSup_gamSeq] at h
  obtain ⟨n, hn⟩ := Ordinal.lt_iSup_iff.1 h
  exact ⟨place4 (gamTerm n), ok_place4 (ok_gamTerm n), _, hn, rank_tower n⟩

end LogicUnity.TrackA

#print axioms LogicUnity.TrackA.rank_omegaSucc4
#print axioms LogicUnity.TrackA.tower_cofinal
