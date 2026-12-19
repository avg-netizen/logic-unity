import LogicUnity.CrossRepo.JointPinsProductIndex

/-!
# Reading names and their products on an ordered critical sequence

The only observations are the exact return graph on seeds. The value
at the omitted argument of an r-name is not specified.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
namespace Products
universe u v
variable {X : Type u} [LinearOrder X] {s : ℕ → X} {f : Name → X → X}
  {a b c : Name}


structure Axis (s : ℕ → X) (f : Name → X → X) : Prop where
  inc : StrictMono s
  read : ∀ a i j, f a (s i) = s j ↔ a.acts i j

namespace Axis
variable (v : Axis s f)
include v

theorem fixed (a : Name) {i : ℕ} (l : i < a.cut) : f a (s i) = s i := by
  apply (v.read _ _ _).mpr
  cases a <;> exact .inl ⟨l,rfl⟩

theorem first (a : Name) : f a (s a.cut) = s (a.cut+a.jump) := by
  apply (v.read _ _ _).mpr
  cases a <;> simp [Name.acts,Name.cut,Name.jump]

theorem moves (a : Name) : s a.cut < f a (s a.cut) := by
  rw [v.first]
  exact v.inc (Nat.lt_add_of_pos_right a.positive)

theorem after (a : Name) {i : ℕ} (l : a.cut+a.jump ≤ i) : f a (s i) = s (i+1) := by
  apply (v.read _ _ _).mpr
  cases a <;> simp [Name.acts,Name.cut,Name.jump] at * <;> omega

theorem of_values (h : f a (s a.cut) = f b (s a.cut))
    (k : f a (s b.cut) = f b (s b.cut)) : a = b := by
  rcases lt_trichotomy a.cut b.cut with l|l|l
  · exact ((v.moves a).ne' (h.trans (v.fixed _ l))).elim
  · have t := v.first b
    rw [v.first a] at h
    rw [l,t] at h
    have e := v.inc.injective h
    exact Name.cut_jump l (by omega)
  exact ((v.moves b).ne' (k.symm.trans (v.fixed _ l))).elim

theorem faithful : Function.Injective f :=
  fun _ _ h => v.of_values (congrFun h _) (congrFun h _)

theorem equal_at {i j : ℕ} (h : f a (s i) = s j) :
    a.acts i j := (v.read _ _ _).mp h

end Axis

def Square (f : Name → X → X) (a b c : Name) (x : X) :=
  f c (f a x) = f a (f b x)

structure Probe (s : ℕ → X) (f : Name → X → X) (a b c : Name) : Prop where
  cut : f a (s b.cut) = s c.cut
  first : Square f a b c (s b.cut)
  previous : Square f a b c (s (a.cut-1))

namespace Probe
variable (v : Axis s f) (p : Probe s f a b c)
include v p

theorem next : f a (s (b.cut+b.jump)) = s (c.cut+c.jump) := by
  have e := p.first
  rw [Square,p.cut,v.first,v.first] at e
  exact e.symm

theorem near : a.cut ≤ b.cut+b.jump := by
  by_contra! l
  have h := v.inc.injective ((v.fixed a ((Nat.le_add_right _ _).trans_lt l)).symm.trans p.cut)
  have k := v.inc.injective ((v.fixed a l).symm.trans (p.next v))
  have t : b = c := Name.cut_jump h (by omega)
  have u : b.cut+b.jump ≤ a.cut-1 := by omega
  have w : a.cut-1 < a.cut := by omega
  have d := p.previous
  rw [Square,←t,v.fixed _ w,v.after _ u,show a.cut-1+1=a.cut by omega] at d
  exact (v.moves a).ne d

theorem recognized : a.prod b = some c :=
  Name.arithmetic (v.equal_at p.cut) (v.equal_at (p.next v)) (p.near v)

end Probe


end Products

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Axis.first
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Axis.faithful
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Probe.next
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Probe.near
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Products.Probe.recognized
