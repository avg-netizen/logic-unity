-- Origin: logic-unity, module LogicUnity.CrossRepo.RnShift313; 374 of 411 lines, cut by cut.py.
-- Author: no record of the author, added 2026-12-15.
import Mathlib.Computability.Halting
import Mathlib.Computability.TuringDegree
import Mathlib.Data.Nat.Count
import Mathlib.ModelTheory.Order
import Mathlib.Order.WellQuasiOrder
import Mathlib.SetTheory.Ordinal.Principal
import Mathlib.SetTheory.Ordinal.Rank
import Mathlib.SetTheory.Ordinal.Veblen
import Mathlib.Tactic.DeriveCountable
import Mathlib.Tactic.DeriveEncodable
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Order
import Alexander313.Carlson.ContinuityAnchors
import Alexander313.Carlson.CoveringRigidity
import Alexander313.Carlson.Tallness

/-! # RnShift313

21 of the 21 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.RnShift313:
`O`, `edge`, `covRel`, `Live`, `Frame`, `Frame.holds`, `placed`, `oldUp`, `atOld`, `atNew`, `placemono`,
`Middle`, `Shift`, `oldSource`, `Frame.extend`, `Shift.chain`, `Shift.restrict`, `unchanged`.
-/

noncomputable section

namespace LogicUnity.CrossRepo.RnShift313

open Alexander313.Carlson Alexander313.Carlson.Str

abbrev O := Ordinal.{0}

variable {P Q T : Str O} {a b : O}

def edge (k : Lvl) : O → O → Prop := (Str.ofOrdinals ∅).rel k

theorem covRel {g} (h : P.CoveringR g) (k : Lvl) {x y : O} (hx : x ∈ P.U) (hy : y ∈ P.U)
    (r : P.rel k x y) : edge k (g x) (g y) := by
  cases k
  · exact h.2.1 x hx y hy r
  · exact h.2.2 x hx y hy r

theorem edgeTrans {x y z : O} {k} (h : edge k x y) (j : edge k y z) : edge k x z := by
  cases k
  · exact R1_trans h j
  · exact R2_trans h j

def Live (a y : O) := ∀ z : O, a ≤ z → z ≤ y → R1 a z

/-- The ordinary realization may push the last two regions arbitrarily
high relative to a. This permits new points immediately below a.
The second map h records the desired images in regions 0 and 1, and
takes the value b on regions 2 and 3. Region 2 is still accessible from
a in the ordinary covering. Edges from region 1 cannot reach region 3,
and no second edge leaves region 1 for either higher region. -/
structure Frame (a b : O) (P : Str O) (d : O → ℕ) (h : O → O) : Prop where
  pos : 0 < a
  ab : a < b
  two : R2 a b
  mono : ∀ x ∈ P.U, ∀ y ∈ P.U, x ≤ y → d x ≤ d y
  lo : ∀ x ∈ P.U, d x = 0 → h x < a
  mid : ∀ x ∈ P.U, d x = 1 → h x < b
  high : ∀ x ∈ P.U, 2 ≤ d x → h x = b
  ord : ∀ x ∈ P.U, ∀ y ∈ P.U, d y ≤ 1 → x < y → h x < h y
  one : ∀ x ∈ P.U, ∀ y ∈ P.U, P.r₁ x y → R1 (h x) (h y)
  rel : ∀ x ∈ P.U, ∀ y ∈ P.U, d y ≤ 2 → P.r₂ x y → R2 (h x) (h y)
  stop : ∀ x ∈ P.U, ∀ y ∈ P.U, d x = 1 → 2 ≤ d y → P.r₂ x y → False
  reach : ∀ x ∈ P.U, ∀ y ∈ P.U, d x = 1 → P.r₁ x y → d y ≤ 2
  family : ∀ ξ : O, ξ < a → ∃ g, P.CoveringR g ∧
    (∀ x ∈ P.U, d x = 0 → g x = h x) ∧ (∀ x ∈ P.U, d x ≤ 1 → g x < a) ∧
    (∀ x ∈ P.U, 2 ≤ d x → ξ < g x) ∧ (∀ x ∈ P.U, d x = 2 → Live a (g x))

variable {d : O → ℕ} {h : O → O}

theorem Frame.holds (f : Frame a b P d h) {x y} (hx : x ∈ P.U) (hy : y ∈ P.U)
    (l : d y ≤ 2) {k} (r : P.rel k x y) : RnShift313.edge k (h x) (h y) := by
  cases k
  · exact f.one _ hx _ hy r
  · exact f.rel _ hx _ hy l r

def placed (P : Str O) (d : O → ℕ) (x : O) := d (up P.U x)

theorem oldUp {x : O} (hx : x ∈ P.U) : up P.U x = x :=
  (up_spec ⟨x,hx,le_rfl⟩).unique ⟨hx,le_rfl,fun _ _ l => l⟩

theorem atOld {x : O} (hx : x ∈ P.U) : placed P d x = d x := by
  rw [placed, oldUp hx]

theorem atNew {p x : O} (l : LeastGE P.U x p) : placed P d x = d p := by
  rw [placed,(up_spec ⟨p,l.1,l.2.1⟩).unique l]

theorem placemono (f : Frame a b P d h) (c : P.Continuous Q) {x y : O}
    (hx : x ∈ Q.U) (hy : y ∈ Q.U) (l : x ≤ y) : placed P d x ≤ placed P d y := by
  have u := up_spec (c.2.1 x hx)
  have v := up_spec (c.2.1 y hy)
  exact f.mono _ u.1 _ v.1 (u.2.2 _ v.1 (l.trans v.2.1))

/-- Only the middle region needs a new construction. -/
structure Middle (P Q : Str O) (d : O → ℕ) (h cut m : O → O) : Prop where
  old : ∀ x ∈ P.U, m x = h x
  above : ∀ p x, x ∈ Q.U → JustBelow P.U p x → d p = 1 → cut p < m x
  ord : ∀ x ∈ Q.U, ∀ y ∈ Q.U, placed P d x = 1 → placed P d y = 1 → x < y → m x < m y
  out : ∀ k, ∀ x ∈ Q.U, ∀ y ∈ Q.U, placed P d x = 1 → placed P d y = 1 →
    Q.rel k x y → edge k (m x) (m y)
  before : ∀ x ∈ P.U, ∀ y ∈ Q.U, d x = 0 → placed P d y = 1 → h x < m y
  into : ∀ k, ∀ x ∈ P.U, ∀ y ∈ Q.U, d x = 0 → placed P d y = 1 →
    Q.rel k x y → edge k (h x) (m y)

/-- The shifted images of points inserted immediately below a middle
anchor can be chosen above arbitrary prescribed lower bounds. This is
needed when another stage already occupies part of the gap. -/
def Shift (a b : O) (P Q : Str O) : Prop :=
  ∀ d h, Frame a b P d h → ∀ cut : O → O, (∀ p ∈ P.U, d p = 1 → 0 < h p → cut p < h p) →
    ∃ m, Middle P Q d h cut m

variable {cut m : O → O}

/-- A new point cannot be a second predecessor of its old anchor.
Replacing the anchor by this point would lower a covered base. -/
theorem rigid (q : Q.IsPattern) (v : P.Valid Q) {p x}
    (hx : x ∈ Q.U) (j : JustBelow P.U p x) (e : Q.r₂ x p) : False := by
  let g (y : O) := if y = p then x else y
  have m (y) (hy : y ∈ P.U) : g y ∈ Q.U := by
    unfold g
    split
    · exact hx
    · exact v.1.1 hy
  have le (y) (hy : y ∈ P.U) : g y ≤ y := by
    by_cases h : y = p
    · subst y; simpa [g] using j.2.1.le
    · simp [g,h]
  have sec (y) (hy : y ∈ P.U) : Q.r₂ (g y) y := by
    by_cases h : y = p
    · subst y; simpa [g] using e
    · simpa [g,h] using q.refl₂ y (v.1.1 hy)
  have ord (y) (hy : y ∈ P.U) (z) (_hz : z ∈ P.U) (l : y < z) : y < g z := by
    by_cases h : z = p
    · subst z; simpa [g] using j.2.2 y hy l
    · simpa [g,h] using l
  have step (k) (y) (hy : y ∈ P.U) (z) (hz : z ∈ P.U) (r : P.rel k y z) :
      Q.rel k (g y) (g z) := by
    have r' := (v.1.rel_iff hy hz k).mp r
    rcases (q.rel_le k (v.1.1 hy) (v.1.1 hz) r').lt_or_eq with l|rfl
    · have mid : Q.rel k y (g z) := by
        apply q.rel_between k (v.1.1 hy) (m z hz) (v.1.1 hz) (ord y hy z hz l).le _ r'
        cases k
        · exact le z hz
        · exact q.sub₂ _ (m z hz) _ (v.1.1 hz) (sec z hz)
      apply q.rel_trans k (m y hy) (v.1.1 hy) (m z hz) _ mid
      cases k
      · exact q.sub₂ _ (m y hy) _ (v.1.1 hy) (sec y hy)
      · exact sec y hy
    · exact q.rel_refl k (m y hy)
  have u : P.CoversInto Q g :=
    ⟨m,fun y hy z hz l => (le y hy).trans_lt (ord y hy z hz l),step .one,step .two⟩
  have l := v.le_of_coversInto (every_pattern_covered P (q.mono v.1)) u j.1
  exact j.2.1.not_ge (by simpa [g] using l)

theorem oldSource (c : P.Continuous Q) (q : Q.IsPattern) (v : P.Valid Q)
    {x y : O} (hx : x ∈ Q.U) (hy : y ∈ Q.U) (l : up P.U x < y) (r : Q.r₂ x y) :
    x ∈ P.U := by
  by_contra n
  have p := up_spec (c.2.1 _ hx)
  exact rigid q v hx (justBelow_of_leastGE p n)
    (c.factor_rel_cross q (k := .two) hx hy p (up_spec (c.2.1 _ hy)) l r).1

/-- Complete the new middle values to a frame. Keep the ordinary values
of the new fixed prefix independent of the final cutoff. Rigidity forces
each second edge crossing an anchor to start at an old point. -/
theorem Frame.extend (f : Frame a b P d h) (c : P.Continuous Q)
    (q : Q.IsPattern) (v : P.CofinallyValid Q) (j : Middle P Q d h cut m) :
    ∃ t, Frame a b Q (placed P d) t ∧ (∀ x ∈ P.U, t x = h x) ∧
      ∀ x ∈ Q.U, placed P d x = 1 → t x = m x := by
  classical
  let D := placed P d
  obtain ⟨g,cg,fg,lg,_,_⟩ := f.family 0 f.pos
  obtain ⟨u,cu,fu⟩ := v.valid.2 g cg
  let t (x : O) := if D x = 0 then u x else if D x = 1 then m x else b
  have low (x) (e : D x = 0) : t x = u x := if_pos e
  have mov (x) (e : D x = 1) : t x = m x := by simp [t,e]
  have big (x) (e : 2 ≤ D x) : t x = b := by
    simp [t,show D x ≠ 0 by omega,show D x ≠ 1 by omega]
  have fix (x) (hx : x ∈ P.U) : t x = h x := by
    have w : D x = d x := atOld hx
    rcases (show D x = 0 ∨ D x = 1 ∨ 2 ≤ D x by omega) with l|l|l
    · rw [low x l,fu x hx,fg x hx (w.symm.trans l)]
    · rw [mov x l,j.old x hx]
    · rw [big x l,f.high x hx (w ▸ l)]
  have l0 (x) (hx : x ∈ Q.U) (e : D x = 0) : t x < a := by
    have p := up_spec (c.2.1 x hx)
    rw [low x e]
    apply (IsCovering.le_of_le cu hx (c.1.1 p.1) p.2.1).trans_lt
    rw [fu _ p.1]
    exact lg _ p.1 (le_of_eq e |>.trans (by decide : 0 ≤ 1))
  have leAnc (x) (hx : x ∈ Q.U) (e : D x = 1) : t x ≤ h (up P.U x) := by
    have p := up_spec (c.2.1 x hx)
    rcases p.2.1.lt_or_eq with l|l
    · rw [mov x e,← j.old _ p.1]
      exact (j.ord x hx _ (c.1.1 p.1) e ((atOld p.1).trans e) l).le
    · exact (congrArg t l).le.trans (fix _ p.1).le
  have toAnc (k : Lvl) (x) (hx : x ∈ Q.U) (e : D x ≤ 1)
      (r : Q.rel k x (up P.U x)) : edge k (t x) (h (up P.U x)) := by
    have p := up_spec (c.2.1 x hx)
    rcases (show D x = 0 ∨ D x = 1 by omega) with l|l
    · rw [low x l,← fg _ p.1 l,← fu _ p.1]
      exact covRel cu _ hx (c.1.1 p.1) r
    · rw [mov x l,← j.old _ p.1]
      exact j.out k x hx _ (c.1.1 p.1) l ((atOld p.1).trans l) r
  have mono : ∀ x ∈ Q.U, ∀ y ∈ Q.U, x ≤ y → D x ≤ D y :=
    fun _ hx _ hy => placemono f c hx hy
  have crossing {x y : O} (hx : x ∈ Q.U) (hy : y ∈ Q.U) (l : D x < D y) :
      up P.U x < y := by
    have p := up_spec (c.2.1 x hx)
    exact lt_of_not_ge fun n => l.not_ge ((mono _ hy _ (c.1.1 p.1) n).trans_eq (atOld p.1))
  have rel (k : Lvl) (x) (hx : x ∈ Q.U) (y) (hy : y ∈ Q.U)
      (r : Q.rel k x y) (lim : k = .two → D y ≤ 2) : edge k (t x) (t y) := by
    have p := up_spec (c.2.1 x hx)
    have z := up_spec (c.2.1 y hy)
    have le := mono _ hx _ hy (q.rel_le k hx hy r)
    by_cases high : 2 ≤ D x
    · rw [big x high,big y (high.trans le)]
      cases k
      · exact R1_refl b
      · exact R2_refl b
    by_cases l : 2 ≤ D y
    · obtain ⟨r1,r2⟩ := c.factor_rel_cross q hx hy p z (crossing hx hy (by omega)) r
      rw [big y l,← f.high _ z.1 l]
      apply edgeTrans (toAnc k _ hx (by omega) r1)
      cases k
      · exact f.one _ p.1 _ z.1 r2
      · exact f.rel _ p.1 _ z.1 (lim rfl) r2
    rcases (show D y = 0 ∨ D y = 1 by omega) with e|e
    · rw [low y e,low x (by omega)]
      exact covRel cu k hx hy r
    rw [mov y e]
    rcases (show D x = 0 ∨ D x = 1 by omega) with n|n
    · have lxy := crossing hx hy (by omega)
      have r1 := (c.factor_rel_cross q hx hy p z lxy r).1
      cases k
      · have t1 := (c.factor_rel_cross q hx hy p z lxy r).2
        have w := q.convex₁ _ (c.1.1 p.1) _ hy _ (c.1.1 z.1) lxy.le z.2.1
          ((c.1.2 _ p.1 _ z.1).1.mp t1)
        exact edgeTrans (toAnc .one _ hx (by omega) r1) (j.into .one _ p.1 y hy n e w)
      · have ho := oldSource c q v.valid hx hy lxy r
        rw [fix _ ho]
        exact j.into .two _ ho y hy ((atOld ho).symm.trans n) e r
    · rw [mov x n]
      exact j.out k x hx y hy n e r
  refine ⟨t,⟨f.pos,f.ab,f.two,mono,l0,?_,fun x _ => big x,?_,?_,?_,?_,?_,?_⟩,fix,fun x _ => mov x⟩
  · intro x hx e
    exact (leAnc _ hx e).trans_lt (f.mid _ (up_spec (c.2.1 _ hx)).1 e)
  · intro x hx y hy lim xy
    change D y ≤ 1 at lim
    have uxy := mono _ hx _ hy xy.le
    rcases (show D y = 0 ∨ D y = 1 by omega) with l|l
    · rw [low _ l,low _ (by omega)]
      exact cu.1 x hx y hy xy
    rw [mov _ l]
    rcases (show D x = 0 ∨ D x = 1 by omega) with z|z
    · have p := up_spec (c.2.1 _ hx)
      rw [low _ z]
      apply (IsCovering.le_of_le cu hx (c.1.1 p.1) p.2.1).trans_lt
      rw [fu _ p.1,fg _ p.1 z]
      exact j.before _ p.1 y hy z l
    · rw [mov _ z]
      exact j.ord x hx y hy z l xy
  · exact fun x hx y hy r => rel .one x hx y hy r (by simp)
  · exact fun x hx y hy l r => rel .two x hx y hy r (fun _ => l)
  · intro x hx y hy l n r
    have p := up_spec (c.2.1 x hx)
    have z := up_spec (c.2.1 y hy)
    exact f.stop _ p.1 _ z.1 l n (c.rel_up_of_rel q .two hx hy p z r)
  · intro x hx y hy l r
    have p := up_spec (c.2.1 x hx)
    have z := up_spec (c.2.1 y hy)
    exact f.reach _ p.1 _ z.1 l (c.rel_up_of_rel q .one hx hy p z r)
  intro ξ hξ
  obtain ⟨g',cg',fg',lg',hg',ag'⟩ := f.family ξ hξ
  let cut' := fun x => if 2 ≤ d x then ξ else (0 : O)
  obtain ⟨w,cw,fw,bw⟩ := v.2 g' cg' cut' (by
    intro x hx l
    unfold cut'
    split
    · exact hg' x hx (by assumption)
    · exact l)
  let s (x) := if D x = 0 then u x else w x
  have sl (x) (e : D x = 0) : s x = u x := if_pos e
  have sh (x) (e : D x ≠ 0) : s x = w x := if_neg e
  have cap (x) (hx : x ∈ Q.U) (e : D x = 0) : u (up P.U x) = w (up P.U x) := by
    have p := up_spec (c.2.1 x hx)
    rw [fu _ p.1,fw _ p.1,fg _ p.1 e,fg' _ p.1 e]
  have across (k) (x) (hx : x ∈ Q.U) (y) (hy : y ∈ Q.U) (r : Q.rel k x y) :
      edge k (s x) (s y) := by
    have l := mono _ hx _ hy (q.rel_le k hx hy r)
    by_cases n : D y = 0
    · rw [sl _ n,sl _ (by omega)]
      exact covRel cu k hx hy r
    rw [sh _ n]
    by_cases z : D x = 0
    · rw [sl _ z]
      have p := up_spec (c.2.1 x hx)
      have lxy := crossing hx hy (by omega)
      cases k
      · have v' := up_spec (c.2.1 y hy)
        obtain ⟨r1,r2⟩ := c.factor_rel_cross q (k := .one) hx hy p v' lxy r
        have w' := q.convex₁ _ (c.1.1 p.1) _ hy _ (c.1.1 v'.1) lxy.le v'.2.1
          ((c.1.2 _ p.1 _ v'.1).1.mp r2)
        have r0 := covRel cu .one hx (c.1.1 p.1) r1
        rw [cap x hx z] at r0
        exact edgeTrans r0 (covRel cw .one (c.1.1 p.1) hy w')
      · have ho := oldSource c q v.valid hx hy lxy r
        have eq := cap x hx z
        rw [oldUp ho] at eq
        rw [eq]
        exact covRel cw .two hx hy r
    · rw [sh _ z]
      exact covRel cw k hx hy r
  refine ⟨s,⟨?_,across .one,across .two⟩,fun x _ e => (sl _ e).trans (low _ e).symm,?_,?_,?_⟩
  · intro x hx y hy xy
    have l := mono _ hx _ hy xy.le
    by_cases n : D y = 0
    · rw [sl _ n,sl _ (by omega)]
      exact cu.1 _ hx _ hy xy
    rw [sh _ n]
    by_cases z : D x = 0
    · rw [sl _ z]
      have p := up_spec (c.2.1 x hx)
      apply (IsCovering.le_of_le cu hx (c.1.1 p.1) p.2.1).trans_lt
      rw [cap x hx z]
      exact cw.1 _ (c.1.1 p.1) _ hy (crossing hx hy (by omega))
    · rw [sh _ z]
      exact cw.1 _ hx _ hy xy
  · intro x hx l
    change D x ≤ 1 at l
    by_cases n : D x = 0
    · rw [sl _ n,← low _ n]
      exact l0 _ hx n
    rw [sh _ n]
    have p := up_spec (c.2.1 x hx)
    apply (IsCovering.le_of_le cw hx (c.1.1 p.1) p.2.1).trans_lt
    rw [fw _ p.1]
    exact lg' _ p.1 l
  · intro x hx l
    change 2 ≤ D x at l
    rw [sh _ (by omega)]
    by_cases n : x ∈ P.U
    · rw [fw _ n]
      exact hg' _ n ((atOld n : D x = d x) ▸ l)
    have p := up_spec (c.2.1 x hx)
    have h1 := bw _ _ hx (justBelow_of_leastGE p n)
    simpa only [cut',if_pos (show 2 ≤ d (up P.U x) from l)] using h1
  · intro x hx l
    change D x = 2 at l
    rw [sh _ (by omega)]
    have p := up_spec (c.2.1 x hx)
    intro z az zy
    apply ag' _ p.1 l z az
    rw [← fw _ p.1]
    exact zy.trans (IsCovering.le_of_le cw hx (c.1.1 p.1) p.2.1)

theorem composeTag (c : P.Continuous Q) (z : Q.Continuous T) {x}
    (hx : x ∈ T.U) : placed Q (placed P d) x = placed P d x := by
  have t := up_spec (z.2.1 _ hx)
  have s := up_spec ((c.trans z).2.1 _ hx)
  unfold placed; rw [(up_spec (c.2.1 _ t.1)).unique (leastGE_through c.1.1 s t)]

/-- Cutoffs for a later stage come from the least old upper bounds. -/
theorem Shift.chain (l : Shift a b P Q) (r : Shift a b Q T)
    (c : P.Continuous Q) (z : Q.Continuous T) (q : Q.IsPattern) (v : P.CofinallyValid Q) :
    Shift a b P T := by
  intro d h f cut hc
  obtain ⟨m,j⟩ := l _ _ f cut hc
  obtain ⟨t,w,fix,eq⟩ := f.extend c q v j
  let B := placed P d
  let C := fun x => cut (up P.U x)
  have limit (x) (hx : x ∈ Q.U) (l : B x = 1) (p : 0 < t x) : C x < t x := by
    by_cases m : x ∈ P.U
    · unfold C
      rw [oldUp m,fix x m]
      rw [fix x m] at p
      exact hc x m ((atOld m).symm.trans l) p
    rw [eq x hx l]
    exact j.above _ x hx (justBelow_of_leastGE (up_spec (c.2.1 x hx)) m) l
  obtain ⟨s,k⟩ := r _ _ w C limit
  have tr (x) (hx : x ∈ T.U) (e : placed P d x = 1) :
      placed Q B x = 1 := (composeTag c z hx).trans e
  refine ⟨s,fun x hx => (k.old _ (c.1.1 hx)).trans (fix _ hx),?_,
    fun x hx y hy dx dy => k.ord x hx y hy (tr x hx dx) (tr y hy dy),
    fun i x hx y hy dx dy => k.out i x hx y hy (tr x hx dx) (tr y hy dy),?_,?_⟩
  · intro p x hx e l
    have a1 : LeastGE P.U x p :=
      ⟨e.1,e.2.1.le,fun y hy hxy => le_of_not_gt fun n => hxy.not_gt (e.2.2 _ hy n)⟩
    by_cases n : x ∈ Q.U
    · rw [k.old _ n,eq x n ((atNew a1).trans l)]
      exact j.above _ x n e l
    have a2 := up_spec (z.2.1 _ hx)
    have a3 := leastGE_through c.1.1 a1 a2
    have u := k.above _ x hx (justBelow_of_leastGE a2 n) ((atNew a3).trans l)
    unfold C at u
    rwa [(up_spec (c.2.1 _ a2.1)).unique a3] at u
  · intro x hx y hy dx dy
    rw [← fix x hx]
    exact k.before _ (c.1.1 hx) y hy ((atOld hx).trans dx) (tr y hy dy)
  · intro i x hx y hy dx dy
    rw [← fix x hx]
    exact k.into i _ (c.1.1 hx) y hy ((atOld hx).trans dx) (tr y hy dy)

theorem Shift.restrict (l : Shift a b P T) (i : Q.IsSub T) (sub : P.U ⊆ Q.U) : Shift a b P Q := by
  intro d h f cut hc
  obtain ⟨m,j⟩ := l _ _ f cut hc
  exact ⟨m,j.old,fun p x hx => j.above p x (i.1 hx),
    fun x hx y hy => j.ord _ (i.1 hx) _ (i.1 hy),
    fun k x hx y hy u v r => j.out k _ (i.1 hx) _ (i.1 hy) u v ((i.rel_iff hx hy k).mp r),
    fun x hx y hy => j.before x hx _ (i.1 hy),
    fun k x hx y hy u v r => j.into k x hx _ (i.1 hy) u v
      ((i.rel_iff (sub hx) hy k).mp r)⟩

theorem unchanged (c : P.IsSub Q) (f : Frame a b P d h)
    (e : ∀ x ∈ Q.U, placed P d x = 1 → x ∈ P.U) : Middle P Q d h cut h := by
  have eq (x) (hx : x ∈ Q.U) (z : placed P d x = 1) : d x = 1 :=
    (atOld (e x hx z)).symm.trans z
  exact ⟨fun _ _ => rfl, fun _ x hx j l => (j.not_mem (e x hx
      ((atNew ⟨j.1,j.2.1.le,fun y hy t => le_of_not_gt fun n => t.not_gt (j.2.2 y hy n)⟩).trans l))).elim,
    fun x hx y hy z w => f.ord _ (e x hx z) _ (e y hy w) (eq _ hy w).le,
    fun k x hx y hy z w r => f.holds (e x hx z) (e y hy w) ((eq _ hy w).le.trans (by decide : 1 ≤ 2))
      ((c.rel_iff (e x hx z) (e y hy w) k).mpr r),
    fun x hx y hy z w => f.ord _ hx _ (e y hy w) (eq _ hy w).le
      (lt_of_not_ge fun t => by have := f.mono _ (e y hy w) _ hx t; have := eq y hy w; omega),
    fun k x hx y hy _ w r => f.holds hx (e y hy w) ((eq _ hy w).le.trans (by decide : 1 ≤ 2))
      ((c.rel_iff hx (e y hy w) k).mpr r)⟩

end LogicUnity.CrossRepo.RnShift313

end
