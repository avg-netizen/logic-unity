import NewTopM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**One new point without relations is legal over every model** (compare `pt_leg`). So each model of the class has a larger one. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N K : Sr (Num M)} {V₀ x d : Num M}

/-- V₀ is the one point x, with d for the end of N. -/
structure PtM (V₀ d x : Num M) : Prop where
  c0 : Ops.cp 0 V₀ = d
  c1 : Ops.cp 1 V₀ = Ops.sg x
  n1 : ∀ y t, ¬ p1 V₀ y t
  n2 : ∀ y t, ¬ p2 V₀ y t
  nx : ∀ y t, ¬ px V₀ y t
  nm : ∀ y, ¬ mu V₀ y

theorem pt_ex (d x : Num M) : ∃ V₀, PtM V₀ d x := by
  obtain ⟨o, ho⟩ := (mem_ex (M := M)).1
  obtain ⟨V, h0, h1, h2, h3, h4, h5⟩ := mk6 d (Ops.sg x) o o o o
  exact ⟨V, h0, h1, fun _ _ k => by unfold p1 at k; rw [h2] at k; exact ho _ k, fun _ _ k => by unfold p2 at k; rw [h3] at k; exact ho _ k,
    fun _ _ k => by unfold px at k; rw [h4] at k; exact ho _ k, fun _ k => by unfold mu at k; rw [h5] at k; exact ho _ k⟩

theorem sg_one {i j : Num M} (h : below i j) : ¬ below j (Ops.ln (Ops.sg x)) := fun k => by
  obtain ⟨z, z1, z2, z3⟩ := sg_pl x
  exact z1 i (z3 j k ▸ h)

variable (h : PtM V₀ d x) (hd : ¬ N.E d) (hx : ¬ N.E x) (hn : ¬ x = d)
include h
theorem PtM.nw {y : Num M} : nw V₀ y ↔ y = x := by unfold Pat.nw; rw [h.c1]; exact mem_sg
theorem PtM.ql {y z : Num M} : ¬ ql V₀ y z := by rintro ⟨i, j, hij, hj, -⟩; rw [h.c1] at hj; exact sg_one hij hj

include hd hx hn
theorem PtM.sta : StaM N V₀ := by
  refine ⟨by rw [h.c0]; exact hd, ⟨.inr rfl, fun y hy k => ?_, fun i j hij hj => absurd hj (by rw [h.c1]; exact sg_one hij), fun _ _ k => absurd k (h.n1 _ _), fun _ _ _ k => absurd k (h.n1 _ _),
    fun _ _ k => absurd k (h.n2 _ _), fun _ _ k => absurd k (h.nx _ _), fun _ k => absurd k (h.nm _), fun _ _ _ _ k => absurd k (h.n1 _ _), fun _ _ _ k => absurd k (h.n2 _ _),
    fun _ _ _ _ k => absurd k (h.n2 _ _), fun _ _ _ k => absurd k (h.nx _ _), fun _ _ _ _ k => absurd k (h.nx _ _), fun _ _ _ k => absurd k (h.nm _), fun _ _ k => absurd k (h.nm _),
    fun _ _ _ k => absurd k (h.n2 _ _)⟩, h.nm⟩
  rw [h.nw.1 hy] at k
  exact k.elim hx fun e => hn (e.trans h.c0)

theorem PtM.no (hN : GdM N) : (∀ l, ¬ (stS N V₀).R1 x l) ∧ ∀ y, ¬ (stS N V₀).R2 y x := by
  constructor
  · rintro l ⟨⟨-, -, ⟨k | k, -⟩ | ⟨-, ⟨t, k, -⟩ | ⟨k, -⟩⟩⟩, -⟩
    · exact hx k
    · exact hn (k.trans h.c0)
    · exact h.n1 _ _ k
    · exact h.nm _ k
  · rintro y ⟨(k | k) | ⟨-, z, -, k⟩ | k, -⟩
    · exact hx (hN.laws.s2 _ _ k).2.1
    · exact hn (k.1.trans h.c0)
    · exact h.nx _ _ k
    · exact h.n2 _ _ k

/-- **One new point is legal.** -/
theorem PtM.leg (hD : DnS N) (hN : GdM N) (hW : WfM N) : LegM N V₀ := by
  have st := h.sta hd hx hn
  obtain ⟨no1, no2⟩ := h.no hd hx hn hN
  obtain ⟨I, E0⟩ := st_inv hD hN st
  have E0 : ∀ y, (stS N V₀).E y → N.E y ∨ y = x := fun y k => ((E0 y).1 k).imp_right h.nw.1
  refine ⟨st, fun V r => ?_⟩
  have all : ∀ n, V n = V₀ := by
    have dV := r.dt
    refine Dn₁.ind (R := fun n => V n = V₀) (by dn) r.z fun n ih => ?_
    rcases r.st n with ⟨m, -⟩ | ⟨-, k⟩
    · exfalso
      obtain ⟨⟨k1, k2, -⟩, m⟩ := m
      simp only [ih] at k1 m
      have e := (E0 _ k1).resolve_left k2
      rw [show Md1 (stS N V₀) (r.e n) ↔ _ from Iff.rfl] at m
      rcases m with ⟨b, q, -⟩ | ⟨b, q, -⟩ | ⟨j, -, a, -, -, q, -⟩ | ⟨c, -, q, -⟩
      · exact no1 _ (e ▸ q)
      · rw [e] at q
        rcases E0 b (I.laws.s2 _ _ q).2.1 with g | g
        · exact hx (hC' I g q)
        · exact no2 _ (g ▸ q)
      · exact no2 _ (e ▸ q)
      · exact no2 _ (e ▸ q)
    · exact k.trans ih
  have J := r.invF
  have E1 : ∀ y, (frS N V).E y → N.E y ∨ y = x := fun y ⟨n, k⟩ => E0 y (by rwa [all n] at k)
  refine ⟨fun P dP ⟨y, hy, py⟩ => ?_, fun c u hc hu ⟨n, k⟩ => ?_⟩
  · by_cases q : ∃ y, N.E y ∧ P y
    · obtain ⟨y, y1, y2, y3⟩ := hW P dP q
      exact ⟨y, J.E y y1, y2, fun z hz pz k => y3 z (hN.lin.s _ _ ((J.lt _ _ y1).1 k)).1 pz ((J.lt _ _ y1).1 k)⟩
    · have k : ∀ z, (frS N V).E z → P z → z = x := fun z hz pz => (E1 z hz).resolve_left fun g => q ⟨z, g, pz⟩
      exact ⟨y, hy, py, fun z hz pz g => J.lin.irr y (by rwa [k z hz pz, ← k y hy py] at g)⟩
  · rw [all n] at k
    rcases E0 u (I.laws.s2 _ _ k).2.1 with g | g
    · exact absurd g hu
    · exact absurd (g ▸ k) (no2 _)
omit h hd hx hn

/-- A legal task gives a larger model of the class. -/
theorem KlM.extend {B : Sr (Num M)} {X : Num M} (k : KlM B X N) (lg : LegM N V₀) : ∃ V, Run N V₀ V ∧ KlM B X (frS N V) ∧ SubM N (frS N V) := by
  obtain ⟨V, r, md, sb⟩ := k.mod.extend lg
  exact ⟨V, r, ⟨md, k.sub.trans sb, fun x hx g hg q => by
    have gE := r.invF.gE _ hg
    exact sb.upR2 k.mod.gd.laws (k.rel x hx g hg ((sb.lt _ _ gE).1 q))⟩, sb⟩

#print axioms PtM.leg
end QiOutside
