import LogicUnity.CrossRepo.RealizePairTests
import LogicUnity.CrossRepo.RealizePairLeast
import LogicUnity.CrossRepo.RealizeMixedLogic

/-!
# Exactly which slot actions realize the original pair?

Treat the iterate and the first collapse together. In either representation
the comparison must preserve both old functions on all old points.
-/

namespace LogicUnity.CrossRepo.RealizePair
open SubtleOmega FactLogic ImageMover CompletionLos
open TriplesMeasureSeeds
open JointPins (up succ_strict)
open AlgebraBetweenSeedObstruction

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {U : NormalMeasure Ω}
  {Y : Type v} [LinearOrder Y] [WellFoundedLT Y]
  {p j k r : ℕ → ℕ}

local notation "s" => seed (M:=U)

theorem shift_el (U : NormalMeasure Ω) {f} (m : StrictMono (f : ℕ → ℕ)) :
    Elementary (shift U f m) := by
  open MixedIter in
    have a := (emb_el (uniform U ℕ) (uniform U ℕ) m (fun _ => rfl)).comp
      (prefix_elementary U)
    intro φ w
    have e : prefixIso U ∘ (shift U f m ∘ w) =
        (emb (uniform U ℕ) (uniform U ℕ) m (fun _ => rfl) ∘ prefixIso U) ∘ w :=
      funext fun _ => prefix_shift _ _ _ _
    rw [←prefix_elementary U φ (shift U f m ∘ w),e]
    exact a φ w

theorem shift_cofinal (U : NormalMeasure Ω) {f} (m : StrictMono (f : ℕ → ℕ)) (x : IterUlt U) :
    ∃ y, x < shift U f m y := by
  refine Quotient.inductionOn x fun a => ?_
  exact ⟨_,(arity_le_lt_seed U a.fn).trans_le (shift_strictMono U _ m).le_apply⟩

structure Representation (U : NormalMeasure Ω) (Y : Type v) [LinearOrder Y] [WellFoundedLT Y] where
  into : IterUlt U → Y
  push : ∀ f : ℕ → ℕ, StrictMono f → Y → Y
  incl : Elementary into
  cofinal : ∀ y, ∃ x, y < into x
  el : ∀ {f} (m : StrictMono f), Elementary (push f m)
  commute : ∀ {f} (m : StrictMono f) x, push f m (into x) = into (shift U f m x)
  mul : ∀ {f g} (m : StrictMono f) (n : StrictMono g) x,
    push f m (push g n x) = push (f ∘ g) (m.comp n) x
  low : ∀ {f} (m : StrictMono f) {n}, (∀ i < n, f i = i) →
    ∀ y < into (seed (M:=U) n), push f m y = y

def iterate (U : NormalMeasure Ω) : Representation U (IterUlt U) where
  into := id
  push := shift U
  incl := fun _ _ => Iff.rfl
  cofinal := by
    intro x
    exact Quotient.inductionOn x fun a => ⟨_,arity_le_lt_seed U a.fn⟩
  el := shift_el U
  commute := fun _ _ => rfl
  mul m n x := (shift_comp U _ _ m n x).symm
  low m _ l := fun _ a => shift_fix_lt_seed U _ m _ l a

namespace Representation
variable (D : Representation U Y)

def includeOld (m : StrictMono p) := D.into ∘ shift U p m

theorem along (m : StrictMono p) (i) :
    D.push p m (D.into (s i)) = D.into (s (p i)) := by rw [D.commute,shift_seed]

theorem axis (m : StrictMono p) (i) :
    D.includeOld m (s i) = D.into (s (p i)) := by rw [includeOld,Function.comp_apply,shift_seed]

theorem mover (m : StrictMono j) {n} (l : ∀ i < n, j i = i) (e : n < j n) :
    MoverI (D.push j m) (D.into (s n)) := by
  apply (D.el m).mover (D.low m l)
  rw [D.along]
  exact D.incl.mono (seed_strictMono U e)

theorem square {a b c d : ℕ → ℕ} (u : StrictMono a) (w : StrictMono b)
    (x : StrictMono c) (y : StrictMono d) :
    (∀ z, D.push a u (D.push b w z) = D.push c x (D.push d y z)) ↔
      ∀ i, a (b i) = c (d i) := by
  constructor
  · intro h i
    have e := h (D.into (s i))
    rw [D.along,D.along,D.along,D.along] at e
    exact (seed_strictMono U).injective (D.incl.mono.injective e)
  · intro h z
    have e : a ∘ b = c ∘ d := funext h
    rw [D.mul,D.mul]
    congr 2

theorem actOld {f g} (m : StrictMono p) (a : StrictMono f) (b : StrictMono g)
    (e : ∀ i, f (p i) = p (g i)) (x) :
    D.push f a (D.includeOld m x) = D.includeOld m (shift U g b x) := by
  have q : f ∘ p = p ∘ g := funext e
  rw [includeOld,Function.comp_apply,Function.comp_apply,D.commute,←shift_comp,←shift_comp]
  congr 2

theorem realize (h : Plan p j k r) : Extension (D.includeOld h.mono)
    (D.push j h.strictJ) (D.push k h.strictK) (D.push r h.strictR) where
  incl := D.incl.comp (shift_el U _)
  cofinal y := by
    obtain ⟨x,a⟩ := D.cofinal y
    obtain ⟨w,b⟩ := shift_cofinal U h.mono x
    exact ⟨w,a.trans (D.incl.mono b)⟩
  jEl := D.el _
  kEl := D.el _
  rEl := D.el _
  jMove := by rw [D.axis]; exact D.mover _ h.fixJ h.highJ
  kMove := by rw [D.axis]; exact D.mover _ h.fixK h.highK
  rMove := by rw [D.axis]; exact D.mover _ h.fixR h.highR
  oldJ := D.actOld h.mono _ succ_strict h.next
  oldK := D.actOld h.mono _ kShift_strictMono h.k_old
  kj := (D.square _ _ _ _).mpr h.kj
  rk := (D.square _ _ _ _).mpr h.rk

theorem criterion (m : StrictMono p) (a : StrictMono j) (b : StrictMono k) (c : StrictMono r) :
    Extension (D.includeOld m) (D.push j a) (D.push k b) (D.push r c) ↔ Plan p j k r := by
  refine ⟨fun e => ⟨m,a,b,c,?_,?_,?_,(D.square _ _ _ _).mp e.kj,
    (D.square _ _ _ _).mp e.rk⟩, fun h => D.realize h⟩
  · intro n
    have h := e.oldJ (s n)
    rw [D.axis,D.along,up,shift_seed,D.axis] at h
    exact (seed_strictMono U).injective (D.incl.mono.injective h)
  · intro i l
    have h := e.jMove.fix (D.into (s i)) (by rw [D.axis];exact D.incl.mono (seed_strictMono U l))
    rw [D.along] at h
    exact (seed_strictMono U).injective (D.incl.mono.injective h)
  · intro i l
    have h := e.kMove.fix (D.into (s i)) (by rw [D.axis];exact D.incl.mono (seed_strictMono U l))
    rw [D.along] at h
    exact (seed_strictMono U).injective (D.incl.mono.injective h)

theorem exists_iff (p : ℕ → ℕ) :
    (∃ (m : StrictMono p) (j k r : ℕ → ℕ) (a : StrictMono j) (b : StrictMono k) (c : StrictMono r),
      Extension (D.includeOld m) (D.push j a) (D.push k b) (D.push r c)) ↔ Spacing p := by
  constructor
  · rintro ⟨m,_,_,_,a,b,c,w⟩
    exact ((D.criterion m a b c).mp w).spacing
  intro h
  have v := h.canonical
  exact ⟨h.mono,_,_,_,v.strictJ,v.strictK,v.strictR,D.realize v⟩

end Representation

end LogicUnity.CrossRepo.RealizePair

#print axioms LogicUnity.CrossRepo.RealizePair.shift_el
#print axioms LogicUnity.CrossRepo.RealizePair.iterate
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.realize
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.criterion
#print axioms LogicUnity.CrossRepo.RealizePair.Representation.exists_iff
