import LogicUnity.CrossRepo.RealizeSeedDilator

/-!
# The top layer of any seed collapse

At a greatest index the range test holds on the whole power. In particular
a one-collapse is a genuine fixed point, with its seed strictly above the
point that indexes it. The full semantic order cannot have a numerical coding.
-/

namespace LogicUnity.CrossRepo.MixedIter
open LogicUnity.CrossRepo.SubtleOmega
open LogicUnity.CrossRepo.RnDilatorIteratedCollapse

variable {Ω : Type} [LinearOrder Ω] {U : NormalMeasure Ω}
  {ν X : Type} [LinearOrder ν] [LinearOrder X]

variable (c : NuCollapse ν (seedPredilator U) X)

theorem label_mono {x y : X} (e : c.piFst x = c.piFst y) :
    x < y ↔ c.piSnd x < c.piSnd y := by
  rw [←c.pi.lt_iff_lt, c.pi_eq x,c.pi_eq y,Prod.Lex.toLex_lt_toLex]
  simp [e]

theorem top_support (a : ν) (m : ∀ b, b ≤ a) {x : X} (h : c.piFst x = a) :
    ∀ y ∈ support (uniform U X) (c.piSnd x), y < x := by
  intro y hy
  rcases (m (c.piFst y)).lt_or_eq with l|e
  · apply c.pi.lt_iff_lt.mp
    rw [c.pi_eq x,c.pi_eq y]
    exact Prod.Lex.toLex_lt_toLex.mpr (.inl (h ▸ l))
  · have s := e.trans h.symm
    refine (label_mono c s).mpr (c.G_lt_self x (c.piSnd y) ?_)
    refine c.mem_G_iff.mpr ⟨y,hy,?_⟩
    rw [c.GD_of_le s.ge]
    exact Finset.mem_insert_self ..

theorem top_range (a : ν) (m : ∀ b, b ≤ a) (p : Power U X) :
    ∃! x, c.pi x = toLex (a,p) := by
  have a₀ : ∃ x, c.pi x = toLex (a,p) := by
    apply (c.range_pi a p).mpr
    intro q hq
    obtain ⟨x,hx,g⟩ := c.mem_G_iff.mp hq
    have h : c.piFst x = a := by
      refine le_antisymm (m _) (le_of_not_gt fun l => ?_)
      rw [c.GD_of_lt l] at g
      exact Finset.notMem_empty _ g
    have l : c.piSnd x < seed (uniform U X) x :=
      (lt_seed_iff _ _ _).mpr (top_support c a m h)
    have b : seed (uniform U X) x ≤ p :=
      le_of_not_gt fun w => lt_irrefl _ ((lt_seed_iff _ _ _).mp w x hx)
    rw [c.GD_of_le h.ge] at g
    have d : q ≤ c.piSnd x := by
      rcases Finset.mem_insert.mp g with e|t
      · exact e.le
      · rw [← h] at t
        exact (c.G_lt_self x _ t).le
    exact lt_of_le_of_lt d (l.trans_le b)
  obtain ⟨x,hx⟩ := a₀
  exact ⟨x,hx,fun y hy => c.pi.injective (hy.trans hx.symm)⟩

noncomputable def layerIso (a : ν) (m : ∀ b, b ≤ a) :
    {x : X // c.piFst x = a} ≃o Power U X where
  toFun x := c.piSnd x.1
  invFun p := ⟨(top_range c a m p).choose,congrArg (fun q => (ofLex q).1)
    (top_range c a m p).choose_spec.1⟩
  left_inv x := Subtype.ext ((top_range c a m (c.piSnd x.1)).choose_spec.2 x.1
    ((c.pi_eq x.1).trans (congrArg (fun b => toLex (b,c.piSnd x.1)) x.2))).symm
  right_inv p := congrArg (fun q => (ofLex q).2) (top_range c a m p).choose_spec.1
  map_rel_iff' := by
    intro x y
    change c.piSnd x.1 ≤ c.piSnd y.1 ↔ x.1 ≤ y.1
    rw [←not_lt,←not_lt, label_mono c (y.2.trans x.2.symm)]

section One
variable (d : NuCollapse (Fin 1) (seedPredilator U) X)

noncomputable def unroll : X ≃o Power U X where
  toFun x := d.piSnd x
  invFun p := (top_range d 0 (fun b => (Subsingleton.elim b 0).le) p).choose
  left_inv x := ((top_range d 0 (fun b => (Subsingleton.elim b 0).le)
    (d.piSnd x)).choose_spec.2 x ((d.pi_eq x).trans
      (congrArg (fun b => toLex (b,d.piSnd x)) (Subsingleton.elim _ 0)))).symm
  right_inv p := congrArg (fun q => (ofLex q).2)
    (top_range d 0 (fun b => (Subsingleton.elim b 0).le) p).choose_spec.1
  map_rel_iff' := by
    intro x y
    change d.piSnd x ≤ d.piSnd y ↔ x ≤ y
    rw [←not_lt,←not_lt,label_mono d (x := y) (y := x) (Subsingleton.elim _ _)]

theorem unroll_lt (x : X) : unroll d x < seed (uniform U X) x :=
  (lt_seed_iff _ _ _).mpr (top_support d 0 (fun b => (Subsingleton.elim b 0).le)
    (x := x) (Subsingleton.elim _ _))

/-- An honest increasing Bachmann–Howard map with full range. -/
noncomputable def seedBH : BHCollapse (seedPredilator U) X where
  theta := (unroll d).symm
  mono _ _ l _ := (unroll d).symm.strictMono l
  supp_lt p := (lt_seed_iff (uniform U X) p ((unroll d).symm p)).mp
    (by simpa using unroll_lt d ((unroll d).symm p))

end One
end LogicUnity.CrossRepo.MixedIter

#print axioms LogicUnity.CrossRepo.MixedIter.top_range
#print axioms LogicUnity.CrossRepo.MixedIter.layerIso
#print axioms LogicUnity.CrossRepo.MixedIter.unroll
#print axioms LogicUnity.CrossRepo.MixedIter.unroll_lt
#print axioms LogicUnity.CrossRepo.MixedIter.seedBH
