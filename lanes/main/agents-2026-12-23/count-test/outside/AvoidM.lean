import RenT
import StepM

/-! Not part of our library: this file needs modules of outside projects, which are only in the sandbox on the T14.

**A larger model that avoids given numbers**, and one step of the chain. -/
namespace QiOutside

open Pat
open Z2BM4.DiagramColumns (Num Real zero succ pair member below)

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

variable {M : Str} [T : Tru M] [Th0 M] {N N' K S B : Sr (Num M)} {σ f : Num M → Num M} {V₀ W D R L X x y t : Num M}

/-- An involution that moves the points of N' in the list R to free numbers, and nothing else in N' or in L. -/
theorem swap_ex (hD : DnS N') (hL : LinS N') (fr : Fre N') (R L : Num M) :
    ∃ σ : Num M → Num M, Ivl σ ∧ (∀ x, N'.E x → ¬ Ops.mem x R → σ x = x) ∧ (∀ x, ¬ N'.E x → Ops.mem x L → σ x = x) ∧ (∀ x, Ops.mem x R → ¬ N'.E (σ x)) ∧ Fre (trS σ N') := by
  obtain ⟨R', hR'⟩ := sep_ex hD.E R
  obtain ⟨G, g1, g2⟩ := srt hD hL R' fun x hx => ((hR' x).1 hx).2
  have hG : ∀ x, Ops.mem x G ↔ Ops.mem x R ∧ N'.E x := fun x => (g1 x).trans (hR' x)
  have gi : ∀ i j, below i j → below j (Ops.ln G) → ¬ Ops.gt G i = Ops.gt G j := fun i j hij hj e => hL.irr _ (e ▸ g2 i j hij hj)
  obtain ⟨L', hL'⟩ := uni_ex R L
  obtain ⟨b, hb⟩ := bd_m L'
  let K' : Sr (Num M) := { N' with E := fun x => N'.E x ∨ Ops.mem x L' }
  obtain ⟨w, w1, w2, w3⟩ := new_ex (K := K') (.or (Dn.rel₁ hD.E (.last _)) (Dn.rel₂ dn_mem (.last _) (.const _ _))) (fun c => by
    obtain ⟨m, m1, m2⟩ := mx_ex b c
    obtain ⟨x, x1, x2⟩ := fr m
    exact ⟨x, lt_tr _ _ _ m2 x1, fun g => g.elim x2 fun g => num_irr _ (lt_tr _ _ _ (hb _ g) (lt_tr _ _ _ m1 x1))⟩) (Ops.ln G)
  have w1 : Ops.ln w = Ops.ln G := w1
  have wN : ∀ x, Ops.mem x w → ¬ N'.E x := fun x hx k => w2 x hx (.inl k)
  have wL : ∀ x, Ops.mem x w → ¬ Ops.mem x L' := fun x hx k => w2 x hx (.inr k)
  have wG : ∀ x, Ops.mem x w → ¬ Ops.mem x G := fun x hx k => wN x hx ((hG x).1 k).2
  obtain ⟨σ, dσ, s1, s2⟩ := dt_ite (P := fun x => Ops.mem x G) (Dn.rel₂ dn_mem (.last _) (.const _ _)) (dt_rn (w := w) gi) (dt_rn (G := w) (w := G) w3)
  have a1 : ∀ i, below i (Ops.ln G) → σ (Ops.gt G i) = Ops.gt w i := fun i hi => by rw [s1 _ ((mem_pl _ _).2 ⟨i, hi, rfl⟩), rn_new gi hi]
  have a2 : ∀ i, below i (Ops.ln G) → σ (Ops.gt w i) = Ops.gt G i := fun i hi => by
    have hi' : below i (Ops.ln w) := by rwa [w1]
    rw [s2 _ (wG _ ((mem_pl _ _).2 ⟨i, hi', rfl⟩)), rn_new w3 hi']
  have a3 : ∀ x, ¬ Ops.mem x G → ¬ Ops.mem x w → σ x = x := fun x h1 h2 => by rw [s2 x h1, rn_old h2]
  have w4 : ∀ x, Ops.mem x w → ∃ i, below i (Ops.ln G) ∧ Ops.gt w i = x := fun x hx => by rw [← w1]; exact (mem_pl _ _).1 hx
  refine ⟨σ, ⟨dσ, fun x => ?_⟩, fun x h1 h2 => a3 x (fun k => h2 ((hG x).1 k).1) fun k => wN x k h1, fun x h1 h2 => a3 x (fun k => h1 ((hG x).1 k).2) fun k => wL x k ((hL' x).2 (.inr h2)), fun x hx => ?_, fun c => ?_⟩
  · by_cases h1 : Ops.mem x G
    · obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 h1; rw [a1 i hi, a2 i hi]
    · by_cases h2 : Ops.mem x w
      · obtain ⟨i, hi, rfl⟩ := w4 x h2; rw [a2 i hi, a1 i hi]
      · rw [a3 x h1 h2, a3 x h1 h2]
  · by_cases h1 : Ops.mem x G
    · obtain ⟨i, hi, rfl⟩ := (mem_pl _ _).1 h1; rw [a1 i hi]; exact wN _ ((mem_pl _ _).2 ⟨i, by rwa [w1], rfl⟩)
    · rw [a3 x h1 fun k => wL x k ((hL' x).2 (.inl hx))]; exact fun k => h1 ((hG x).2 ⟨hx, k⟩)
  · obtain ⟨b1, h1⟩ := bd_m G
    obtain ⟨b2, h2⟩ := bd_m w
    obtain ⟨m1, k1, k2⟩ := mx_ex b1 b2
    obtain ⟨m2, k3, k4⟩ := mx_ex m1 c
    obtain ⟨x, x1, x2⟩ := fr m2
    refine ⟨x, lt_tr _ _ _ k4 x1, ?_⟩
    have big : ∀ {z}, below z m1 → ¬ z = x := fun h e => num_irr _ (lt_tr _ _ _ (e ▸ h) (lt_tr _ _ _ k3 x1))
    rw [tE, a3 x (fun k => big (lt_tr _ _ _ (h1 _ k) k1) rfl) fun k => big (lt_tr _ _ _ (h2 _ k) k2) rfl]; exact x2

/-- **A larger model can be taken outside a given list R of numbers that are not in N**; it realizes the same tasks over N, and tasks with parameters in N that were illegal stay so. -/
theorem KlM.avoid (h : KlM B X N') (hB : LinS B) (hX : ∀ x, Ops.mem x X → B.E x) (hN : GdM N) (hBN : SubM B N) (hs' : SubM N N') (R : Num M) (hR : ∀ x, Ops.mem x R → ¬ N.E x) (V₀ : Num M) :
    ∃ N'', KlM B X N'' ∧ SubM N N'' ∧ (∀ x, Ops.mem x R → ¬ N''.E x) ∧
      (∀ W D, (∀ x, Pm W x → N.E x) → (∃ f, Rz N N' W D f) → ∃ f, Rz N N'' W D f) ∧
      ((∀ x, Pm V₀ x → N.E x) → ¬ N'.E (Ops.cp 0 V₀) → (∀ x, nw V₀ x → ¬ N'.E x) → ¬ LegM N' V₀ → ¬ LegM N'' V₀) := by
  obtain ⟨L, hL⟩ := (mem_ex (M := M)).2 (Ops.cp 1 V₀) (Ops.cp 0 V₀)
  obtain ⟨σ, hs, s1, s2, s3, s4⟩ := swap_ex h.mod.dN h.mod.gd.lin h.mod.fre R L
  have fN : ∀ x, N.E x → σ x = x := fun x hx => s1 x (hs'.sub _ hx) fun k => hR x k hx
  have sb : SubM N (trS σ N') := by have := hs.sub hs'; rwa [hs.fix hN fN] at this
  refine ⟨trS σ N', ⟨h.mod.tr hs s4, hBN.trans sb, fun x hx g hg k => ?_⟩, sb, s3, fun W D hW ⟨f, df, rf, hf⟩ => ⟨fun x => σ (f x), dt_comp hs.dt df, ?_, fun x hx => ⟨fun y hy => ?_, fun k => ?_⟩⟩, fun hP hd hn il lg => ?_⟩
  · have xN := hBN.sub _ (hX x hx)
    rw [tL, fN x xN] at k; rw [tR2, fN x xN]; exact h.rel x hx _ hg k
  · refine ⟨fun x hx => ?_, fun x y k => ?_, fun x t k => ?_, fun x y k => ?_, fun x y k => ?_, fun x hx => by rw [rf.fx x hx]; exact fN x (hW x hx)⟩
    · rw [tE, hs.i]; exact rf.E x hx
    · rw [tL, hs.i, hs.i]; exact rf.lt _ _ k
    · rw [tR1, hs.i, ← mp_mp hs.dt df (dt_comp hs.dt df), hs.mm]; exact rf.r1 _ _ k
    · rw [tR2, hs.i, hs.i]; exact rf.r2 _ _ k
    · rw [tR2, hs.i, hs.i]; exact rf.rx _ _ k
  · rw [tL, hs.i, fN y hy]; exact (hf x hx).1 y hy
  · rw [tG, hs.i]; exact (hf x hx).2 k
  · -- V₀ is not changed by σ
    have ok := lg.1.ok
    have fw : ∀ {x}, nw V₀ x → σ x = x := fun hx => s2 _ (hn _ hx) ((hL _).2 (.inl hx))
    have fw' : ∀ {x}, nw V₀ (σ x) → σ x = x := fun hx => by have := fw hx; rw [hs.i] at this; exact this.symm
    have fp : ∀ {x}, Pm V₀ x → σ x = x := fun hx => fN _ (hP _ hx)
    have fp' : ∀ {x}, Pm V₀ (σ x) → σ x = x := fun hx => by have := fp hx; rw [hs.i] at this; exact this.symm
    have ft : ∀ {x t}, p1 V₀ x t → mp σ t = t := fun {x t} k => mp_id hs.dt fun i hi => by
      by_cases q : nw V₀ (Ops.gt t i)
      · exact fw q
      · exact fp ⟨q, .inr ⟨x, t, i, k, hi, rfl⟩⟩
    have np : ∀ {x y}, px V₀ x y → ¬ nw V₀ x := fun {x y} k q => by
      have d := (ok.sx _ _ k).2
      have : (topS (trS σ N') (Hi (trS σ N')) (Ops.cp 0 V₀)).E x := d.elim (fun d => .inl (hs.laws h.mod.gd.laws |>.s2 _ _ d).1) fun d => .inl ((hs.gd h.mod.gd).gE _ d.2.1)
      exact ok.new _ q this
    refine il (Rt.leg' hs (V₁ := V₀) ⟨(s2 _ hd ((hL _).2 (.inr rfl))).symm, (mp_id hs.dt fun i hi => fw ((mem_pl _ _).2 ⟨i, hi, rfl⟩)).symm, fun x t => ⟨fun k => ?_, fun k => ?_⟩, fun x y => ⟨fun k => ?_, fun k => ?_⟩,
      fun x y => ⟨fun k => ?_, fun k => ?_⟩, fun x => ⟨fun k => absurd k (lg.1.mu x), fun k => absurd k (lg.1.mu _)⟩⟩ lg)
    · rw [fw (ok.s1 _ _ k).1, ft k]; exact k
    · have := ft k; rw [hs.mm] at this; rw [fw' (ok.s1 _ _ k).1, ← this] at k; exact k
    · have q := ql_mem' (ok.s2 _ _ k).1; rw [fw q.1, fw q.2]; exact k
    · have q := ql_mem' (ok.s2 _ _ k).1; rw [fw' q.1, fw' q.2] at k; exact k
    · rw [fp ⟨np k, .inl ⟨y, k⟩⟩, fw (ok.sx _ _ k).1]; exact k
    · rw [fp' ⟨np k, .inl ⟨_, k⟩⟩, fw' (ok.sx _ _ k).1] at k; exact k

/-- **One step of the chain exists**: for each model N of the class, each task number t and each list R of numbers that are not in N there is a next model outside R, as `ChM` wants it. -/
theorem KlM.next (h : KlM B X N) (hB : LinS B) (hX : ∀ x, Ops.mem x X → B.E x) (R : Num M) (hR : ∀ x, Ops.mem x R → ¬ N.E x) (t : Num M) :
    ∃ N'', KlM B X N'' ∧ SubM N N'' ∧ (∀ x, Ops.mem x R → ¬ N''.E x) ∧
      (∀ W D, t = Ops.pr (Ops.pr W D) (zero M) → Tw W → (∀ x, Pm W x → N.E x) → ∀ N', KlM B X N' → SubM N N' → (∃ f, Rz N N' W D f) → ∃ f, Rz N N'' W D f) ∧
      ∀ V₀ D, t = Ops.pr (Ops.pr V₀ D) (succ (zero M)) → (∀ x, Pm V₀ x → N.E x) → ∀ N', KlM B X N' → SubM N N' → ¬ N'.E (Ops.cp 0 V₀) → (∀ x, nw V₀ x → ¬ N'.E x) → ¬ LegM N' V₀ → ¬ LegM N'' V₀ := by
  have z : ¬ zero M = succ (zero M) := fun e => by
    have k : below (zero M) (succ (zero M)) := below_succ.2 (.inr rfl)
    rw [← e] at k; exact not_below_zero _ k
  by_cases h1 : ∃ W D N', t = Ops.pr (Ops.pr W D) (zero M) ∧ (∀ x, Pm W x → N.E x) ∧ KlM B X N' ∧ SubM N N' ∧ ∃ f, Rz N N' W D f
  · obtain ⟨W, D, N', rfl, hP, k, s, q⟩ := h1
    obtain ⟨N'', a, b, c, d, -⟩ := k.avoid hB hX h.mod.gd h.sub s R hR W
    refine ⟨N'', a, b, c, fun W' D' e _ _ _ _ _ _ => ?_, fun V₀ D' e => absurd (pr_inj _ _ _ _ e).2 z⟩
    obtain ⟨e1, e2⟩ := pr_inj _ _ _ _ (pr_inj _ _ _ _ e).1
    rw [← e1, ← e2]; exact d W D hP q
  · by_cases h2 : ∃ V₀ D N', t = Ops.pr (Ops.pr V₀ D) (succ (zero M)) ∧ (∀ x, Pm V₀ x → N.E x) ∧ KlM B X N' ∧ SubM N N' ∧ ¬ N'.E (Ops.cp 0 V₀) ∧ (∀ x, nw V₀ x → ¬ N'.E x) ∧ ¬ LegM N' V₀
    · obtain ⟨V₀, D, N', rfl, hP, k, s, q1, q2, q3⟩ := h2
      obtain ⟨N'', a, b, c, -, d⟩ := k.avoid hB hX h.mod.gd h.sub s R hR V₀
      refine ⟨N'', a, b, c, fun W' D' e => absurd (pr_inj _ _ _ _ e).2.symm z, fun V₁ D' e _ _ _ _ _ _ _ => ?_⟩
      rw [← (pr_inj _ _ _ _ (pr_inj _ _ _ _ e).1).1]; exact d hP q1 q2 q3
    · exact ⟨N, h, SubM.self h.mod.gd.laws, hR, fun W D e _ hP N' k s q => absurd ⟨W, D, N', e, hP, k, s, q⟩ h1, fun V₀ D e hP N' k s q1 q2 q3 => absurd ⟨V₀, D, N', e, hP, k, s, q1, q2, q3⟩ h2⟩

#print axioms swap_ex
#print axioms KlM.avoid
#print axioms KlM.next
end QiOutside
