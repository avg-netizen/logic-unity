import LogicUnity.CrossRepo.RealizeGroundCuts

/-!
# Lifting all increasing slot maps along the orbit of one moving map

Use the half-open intervals between consecutive orbit points. Translate
an interval into its target by iterating the given map. Points before
the orbit or above the entire orbit remain fixed.
-/

namespace LogicUnity.CrossRepo.RealizeIntervals

open LogicUnity.TrackA AppRibbonCopy LaverFBridge RealizeAbstractTables
open RealizeLaverLists SubtleOmega MixedIter FactLogic LaverDoughertyJech

universe u v w
variable {I : Type v} [LinearOrder I] {m n : ℕ} {x y : I} {a b : ℕ → ℕ}

structure Orbit (I : Type v) [LinearOrder I] where
  step : I → I
  first : I
  mono : StrictMono step
  up : first < step first

namespace Orbit

variable (o : Orbit I)

def point (n : ℕ) := o.step^[n] o.first

theorem increasing : StrictMono o.point :=
  strictMono_nat_of_lt_succ fun n => o.mono.iterate n o.up

def In (x : I) (n : ℕ) := o.point n ≤ x ∧ x < o.point (n+1)

theorem start (n : ℕ) : o.In (o.point n) n := ⟨le_rfl,o.increasing (Nat.lt_succ_self n)⟩

theorem trichotomy (x : I) : x < o.first ∨ (∃ n, o.In x n) ∨ ∀ n, o.point n ≤ x := by
  by_cases h : x < o.first
  · exact .inl h
  by_cases z : ∃ i, x < o.point i
  · right;left
    have e := Nat.find_spec z
    cases k : Nat.find z with
    | zero => rw [k] at e;exact (h e).elim
    | succ n =>
      rw [k] at e
      exact ⟨n,le_of_not_gt (Nat.find_min z (by omega : n < Nat.find z)),e⟩
  exact .inr (.inr (fun i => le_of_not_gt fun l => z ⟨i,l⟩))

theorem ordering (p : o.In x m) (q : o.In y n) (h : m < n) : x < y :=
  p.2.trans_le ((o.increasing.monotone h).trans q.1)

theorem lower (p : o.In x m) : o.first ≤ x :=
  (o.increasing.monotone (Nat.zero_le m)).trans p.1

theorem slot_le (p : o.In x m) (q : o.In y n) (h : x ≤ y) : m ≤ n :=
  le_of_not_gt fun t => h.not_gt (o.ordering q p t)

theorem unique (p : o.In x m) (q : o.In x n) : m = n :=
  le_antisymm (o.slot_le p q le_rfl) (o.slot_le q p le_rfl)

open Classical in
noncomputable def move (a : ℕ → ℕ) (x : I) : I :=
  if h : ∃ n, o.In x n then o.step^[a h.choose - h.choose] x else x

theorem inside (a : ℕ → ℕ) (p : o.In x n) : o.move a x = o.step^[a n - n] x := by
  have q : ∃ k, o.In x k := ⟨n,p⟩
  rw [move,dif_pos q,o.unique q.choose_spec p]

theorem outside (a : ℕ → ℕ) (p : ¬ ∃ n, o.In x n) : o.move a x = x := by
  rw [move,dif_neg p]

theorem before (a : ℕ → ℕ) (p : x < o.first) : o.move a x = x :=
  o.outside a fun ⟨_,d⟩ => p.not_ge (o.lower d)

theorem after (a : ℕ → ℕ) (p : ∀ n, o.point n ≤ x) : o.move a x = x :=
  o.outside a fun ⟨_,d⟩ => d.2.not_ge (p _)

theorem moved (h : StrictMono a) (n : ℕ) : o.move a (o.point n) = o.point (a n) := by
  rw [o.inside a (o.start n),point,←Function.iterate_add_apply,Nat.sub_add_cancel h.le_apply]
  rfl

theorem lands (h : StrictMono a) (p : o.In x n) : o.In (o.move a x) (a n) := by
  rw [o.inside a p]
  have e : o.step^[a n - n] (o.point (n+1)) = o.point (a n+1) := by
    rw [point,←Function.iterate_add_apply,←Nat.add_assoc,Nat.sub_add_cancel h.le_apply]
    rfl
  have b := (o.mono.iterate (a n-n)).monotone p.1
  rw [←o.inside a (o.start n),o.moved h] at b
  exact ⟨b,((o.mono.iterate _) p.2).trans_eq e⟩

theorem strict (h : StrictMono a) : StrictMono (o.move a) := by
  intro x y l
  rcases o.trichotomy x with u|⟨i,u⟩|u
  · rw [o.before a u]
    rcases o.trichotomy y with v|⟨j,v⟩|v
    · rwa [o.before a v]
    · exact u.trans_le (o.lower (o.lands h v))
    rwa [o.after a v]
  · rcases o.trichotomy y with v|⟨j,v⟩|v
    · exact (v.not_ge ((o.lower u).trans l.le)).elim
    · rcases (o.slot_le u v l.le).eq_or_lt with rfl|e
      · rw [o.inside a u,o.inside a v]
        exact o.mono.iterate _ l
      exact o.ordering (o.lands h u) (o.lands h v) (h e)
    rw [o.after a v]
    exact (o.lands h u).2.trans_le (v _)
  rwa [o.after a u,o.after a (fun i => (u i).trans l.le)]

theorem unit (x : I) : o.move id x = x := by
  unfold move
  split <;> simp

theorem compose (h : StrictMono a) (g : StrictMono b) (x : I) :
    o.move (a ∘ b) x = o.move a (o.move b x) := by
  by_cases u : ∃ n, o.In x n
  · obtain ⟨n,p⟩ := u
    rw [o.inside _ p,o.inside _ (o.lands g p),o.inside b p,←Function.iterate_add_apply]
    have t : n ≤ b n := g.le_apply
    have s : b n ≤ a (b n) := h.le_apply
    rw [Function.comp_apply,show a (b n) - b n + (b n - n) = a (b n) - n by omega]
  rw [o.outside _ u,o.outside b u,o.outside a u]

theorem faithful (h : StrictMono a) (g : StrictMono b) (e : o.move a = o.move b) : a = b := by
  funext i
  apply o.increasing.injective
  rw [←o.moved h,←o.moved g,e]

theorem fixes (a : ℕ → ℕ) (c : ∀ i < n, a i = i) (l : x < o.point n) : o.move a x = x := by
  by_cases u : ∃ k, o.In x k
  · obtain ⟨k,p⟩ := u
    have b := o.increasing.lt_iff_lt.mp (p.1.trans_lt l)
    rw [o.inside a p,c _ b,Nat.sub_self,Function.iterate_zero_apply]
  exact o.outside a u

theorem respects {L : Type*} {S : I → L} (e : ∀ i, S (o.step i) = S i) (a : ℕ → ℕ) (x : I) :
    S (o.move a x) = S x := by
  have p (n : ℕ) : S (o.step^[n] x) = S x := by
    induction n with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply',e,ih]
  unfold move
  split
  · exact p _
  rfl

end Orbit

end LogicUnity.CrossRepo.RealizeIntervals

#print axioms LogicUnity.CrossRepo.RealizeIntervals.Orbit.trichotomy
#print axioms LogicUnity.CrossRepo.RealizeIntervals.Orbit.moved
#print axioms LogicUnity.CrossRepo.RealizeIntervals.Orbit.strict
#print axioms LogicUnity.CrossRepo.RealizeIntervals.Orbit.unit
#print axioms LogicUnity.CrossRepo.RealizeIntervals.Orbit.compose
#print axioms LogicUnity.CrossRepo.RealizeIntervals.Orbit.faithful
#print axioms LogicUnity.CrossRepo.RealizeIntervals.Orbit.fixes
#print axioms LogicUnity.CrossRepo.RealizeIntervals.Orbit.respects
