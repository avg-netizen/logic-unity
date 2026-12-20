import LogicUnity.CrossRepo.RealizeTapePointwisePatch

/-!
# Short periods throughout an interval from one endpoint period

Take a table at height m, with a row a such that 2^p divides a+1
and the period at a divides 2^q. If p−q begins a return chain to p,
the rows strictly between a+1−2^p and a+1 all have period dividing
2^p. In particular this works for any positive multiple p of the
power of two q.

The proof uses the segment decomposition from Dougherty, *Critical
points in an algebra of elementary embeddings, II*, Section 4,
https://arxiv.org/pdf/math/9503204#page=12. We only need a width
bound, so an image of the reference table of height p+q suffices.
Its endpoints can repeat.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise.Width

open Proofs.III25 LogicUnity.TrackA LaverFBridge AppFiniteCriticalAction AppDyadicCritical

variable {m n p q a b i j k r x y z X Y Z : ℕ}

/-- Period bounds on the intervening rows force a consecutive run. -/
theorem run (h : In m x) (d : 2^p ∣ x) (u : x+2^p ≤ 2^m)
    (w : ∀ k, 0 < k → k < 2^p → Hit m (x+k) p) (v : In p i) :
    cell m x i = x+i := by
  have e := Nat.two_pow_pos p
  induction i with
  | zero => exact (Nat.lt_irrefl _ v.1).elim
  | succ i ih =>
    have b := v.2
    by_cases t : i = 0
    · subst i;exact (value_source _).first h.1 (by omega)
    have a := w i (by omega) b
    have c := h.1
    have z : red p (x+1) = 1 := Endpt.one_more (x:=x) ⟨h,d⟩
    rw [cell,(value_source _).next h.1 (by omega) (by omega) (by omega)]
    change cell m (cell m x i) (x+1) = _
    rw [ih ⟨by omega,by omega⟩,a.period ⟨by omega,by omega⟩ ⟨by omega,by omega⟩,z]
    exact (value_source _).first (by omega) (by omega)

theorem standard (h : Returns p (p-q)) (l : q ≤ p) (d : 0 < q) (v : In q i) :
    cell (p+q) (2^p-1) i = 2^p*i := by
  have b : 1 < 2^p := Nat.one_lt_two_pow (by omega)
  have g := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_add_right p q)
  have j := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_add_left q p)
  induction i with
  | zero => exact (Nat.lt_irrefl _ v.1).elim
  | succ i ih =>
    have e := v.2
    by_cases r : i = 0
    · subst i
      rw [cell,(value_source _).first (by omega) (by omega),Nat.sub_add_cancel b.le,Nat.mul_one]
    have u : 2^p*i+2^p ≤ 2^(p+q) := by
      rw [←Nat.mul_succ,pow_add]
      exact Nat.mul_le_mul_left _ e
    have a := Nat.mul_pos (Nat.two_pow_pos p) (by omega : 0 < i)
    have w : In (p+q) (2^p*i) := ⟨a,by omega⟩
    have o : Endpt (p+q) p (2^p*i) := ⟨w,dvd_mul_right _ _⟩
    have m : ∀ k, 0 < k → k < 2^p → Hit (p+q) (2^p*i+k) p := by
      intro k k₀ k₁
      have z : 2^p*i+k ≡ k [MOD 2^p] := by
        simpa only [Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr o.dvd).add_right k
      have f : In p k := ⟨k₀,k₁.le⟩
      apply short_hit h ⟨by omega,by omega⟩ (Nat.le_add_right _ _) l le_rfl
      rw [red_eq (by omega) k₀ z,f.fix]
      exact k₁.ne
    rw [cell,(value_source _).next (by omega) (by omega) (by omega) (by omega),
      Nat.sub_add_cancel b.le]
    change cell (p+q) (cell (p+q) (2^p-1) i) (2^p) = _
    rw [ih ⟨by omega,by omega⟩,run w o.dvd u m (In.pow le_rfl),Nat.mul_succ]

def base (p : ℕ) := 2^p-1

theorem std_start (h : Returns p (p-q)) (l : q ≤ p) (d : 0 < q) :
    Start (p+q) p q (base p) := by
  have b : 1 < 2^p := Nat.one_lt_two_pow (by omega)
  have g := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_add_right p q)
  unfold base
  exact ⟨Nat.le_add_right ..,l,d,⟨by omega,by omega⟩,by omega,
    by rw [Nat.sub_add_cancel b.le],(standard h l d (In.pow le_rfl)).trans (pow_add ..).symm⟩

/-- Pair corresponding elements of the reference and target intervals. -/
def Link (m p q a x X : ℕ) : Prop :=
  ∃ i k, In q i ∧ In p k ∧
    x = off p (cell (p+q) (base p) i) k ∧ X = off p (cell m a i) k

theorem Link.top (s : Start m p q a) (h : Returns p (p-q))
    (u : Link m p q a (2^(p+q)) X) : X = 2^m := by
  obtain ⟨i,k,v,w,e,rfl⟩ := u
  have z := (std_start h s.bound s.pos).endpt v
  have r := z.off_red w
  rw [←e,show red p (2^(p+q)) = 2^p from
    (positiveResidue_top_iff (Nat.two_pow_pos _) (Nat.two_pow_pos _)).mpr
      (pow_dvd_pow 2 (Nat.le_add_right ..))] at r
  subst k
  rw [show off p (cell (p+q) (base p) i) (2^p) = cell (p+q) (base p) i from
    Nat.sub_add_cancel z.low,base,standard h s.bound s.pos v,pow_add] at e
  have o : i = 2^q := Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos p) e.symm
  exact (Nat.sub_add_cancel (s.endpt v).low).trans (o.symm ▸ s.hit)

private def Meets (m p q a x X : ℕ) : Prop :=
  (red p x ≠ 2^p → Hit m X p) ∧
    ∀ y Y, Link m p q a y Y → Link m p q a (cell (p+q) x y) (cell m X Y)

private theorem meets {x X : ℕ} (s : Start m p q a) (h : Returns p (p-q))
    (t : Patch m p q a) (u : Link m p q a x X) : Meets m p q a x X := by
  have r := std_start h s.bound s.pos
  obtain ⟨i,k,v,w,b,c⟩ := u
  have z := r.endpt v
  have Z := s.endpt v
  rcases w.2.eq_or_lt with e|e
  · subst k
    rw [show off p (cell (p+q) (base p) i) (2^p) = _ from Nat.sub_add_cancel z.low] at b
    rw [show off p (cell m a i) (2^p) = _ from Nat.sub_add_cancel Z.low] at c
    subst x X
    refine ⟨fun g => (g ((positiveResidue_top_iff (Nat.two_pow_pos _) z.val.1).mpr
      z.dvd)).elim,?_⟩
    rintro _ _ ⟨j,l,d,f,rfl,rfl⟩
    exact ⟨cell q i j,l,v.mul d,f,
      (r.short_patch h le_rfl i j v d l f).trans (congrArg (fun y => off p y l) (r.closed v d)),
      (t i j v d l f).trans (congrArg (fun y => off p y l) (s.closed v d))⟩
  have vx : In (p+q) x := b.symm ▸ z.inside w
  have vX : In m X := c.symm ▸ Z.inside w
  have xl : x < 2^(p+q) := by have := z.sum k;have := z.val.2;omega
  have XL : X < 2^m := by have := Z.sum k;have := Z.val.2;omega
  have step : Link m p q a (x+1) (X+1) := by
    subst x X
    exact ⟨i,k+1,v,⟨Nat.succ_pos _,e⟩,rfl,rfl⟩
  have run' : ∀ j, In p j → Link m p q a (cell (p+q) x j) (cell m X j) := by
    intro j g
    induction j with
    | zero => exact (Nat.lt_irrefl _ g.1).elim
    | succ j ih =>
      by_cases l : j = 0
      · subst j
        rw [cell,cell,(value_source _).first vx.1 xl,(value_source _).first vX.1 XL]
        exact step
      have f : In p j := ⟨by omega,(Nat.le_succ _).trans g.2⟩
      have y := g.mono (Nat.le_add_right p q)
      have Y := g.mono s.at_level
      have d := vx.lt (f.mono (Nat.le_add_right p q)) xl
      have z' := (vx.mul (f.mono (Nat.le_add_right p q))).2
      rw [cell,cell,(value_source _).next vx.1 xl f.1 y.2,
        (value_source _).next vX.1 XL f.1 Y.2]
      exact (meets s h t (ih f)).2 _ _ step
  have ip := In.pow (le_refl p)
  have g := short_hit h vx (Nat.le_add_right ..) s.bound le_rfl (by
    rw [b,z.off_red w];exact e.ne)
  have l := run' _ ip
  rw [g] at l
  have o : Hit m X p := l.top s h
  refine ⟨fun _ => o,?_⟩
  rintro _ _ ⟨j,n,d,f,rfl,rfl⟩
  have a₀ := r.endpt d
  have a₁ := s.endpt d
  rw [g.period vx (a₀.inside f),o.period vX (a₁.inside f),
    a₀.off_red f,a₁.off_red f]
  exact run' _ f
termination_by 2^(p+q)-x
decreasing_by omega

theorem Start.inside (s : Start m p q a) (h : Returns p (p-q)) (t : Patch m p q a) :
    Inside m p a := by
  intro k w e
  have z := std_start h s.bound s.pos
  have b : cell m a 1 = a+1 := (value_source _).first s.val.1 s.lt
  have l : Link m p q a (off p (cell (p+q) (base p) 1) k) (off p (a+1) k) :=
    ⟨1,k,In.one _,w,rfl,by rw [b]⟩
  exact (meets s h t l).1 (by rw [(z.endpt (In.one q)).off_red w];exact e.ne)

theorem Start.both {m a : ℕ} (s : Start m p q a) (h : Returns p (p-q)) :
    Inside m p a ∧ Patch m p q a := by
  have t : Patch m p q a := by
    rcases le_or_gt m (p+q) with l|l
    · exact s.short_patch h l
    cases m with
    | zero => omega
    | succ m =>
      have b : p ≤ m := by omega
      refine s.patch_step b ((Start.both (s.project b (Nat.le_succ m)) h)).2 ?_
      intro y e v
      exact (Start.both v h).1
  exact ⟨s.inside h t,t⟩
termination_by (m,2^m-a)
decreasing_by
  · subst_vars; exact Prod.Lex.left _ _ (by omega)
  · subst_vars; apply Prod.Lex.right; have := v.lt;omega

end LogicUnity.CrossRepo.RealizeTapePointwise.Width

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Width.Start.both
