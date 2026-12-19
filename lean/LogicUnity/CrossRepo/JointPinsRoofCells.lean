import LogicUnity.CrossRepo.JointPinsSignedSlide

/-!
# The two upper coordinates vary independently

Let the interval [a,b] admit the width-one row fixing q, with
a < b. Any nonempty proper output list through q then permits
its bound to move anywhere in that interval. The proper input
list need not lie below q. Dually an input interval only needs
control of the input list.
-/

namespace LogicUnity.CrossRepo.JointPinsRoom

open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsFullDemandReduction
open JointPinsOpusRestart JointPinsStageOneBarriers JointPinsStageTwoTest
open SubtleOmega

universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (hreg : OmegaRegular Ω)
local notation "S" => Subtype.val (iterCore hreg 1)
local notation "C" => coreLimit hreg
variable {a b c d p q : Ω} {n m i k : ℕ} {x y : ℕ → Ω}
local notation "o" => botElem hreg
variable (u : Supply Ω)
open JointPinsSlidingDichotomy (PosCopy)
open JointPinsStageOneParamThreshold (E_lower_param)
variable {F G : Finset Ω} {f g : Ω → Ω} {z : Ω} {t : Ω}

open JointPinsSlidingDichotomy JointPinsParamClosureEquiv JointPinsStageOneParamThreshold
open JointPinsLaneTwoSidedPin


def At (n : ℕ) (x y : ℕ → Ω) (a b : Ω) :=
  E n (Function.update x n a) (Function.update y n b)

def Prefix (n : ℕ) (x : ℕ → Ω) (p : Ω) :=
  (∀ i j, i < j → j < n → x i < x j) ∧ ∀ i < n, x i ≤ p

omit [WellFoundedLT Ω] in
theorem Prefix.inc (r : Prefix n x q) (h : q < a) :
    ∀ i j, i < j → j ≤ n → Function.update x n a i < Function.update x n a j := by
  intro i j t u
  rw [Function.update_of_ne (t.trans_le u).ne]
  rcases u.eq_or_lt with rfl|g
  · rw [Function.update_self]
    exact (r.2 i t).trans_lt h
  rw [Function.update_of_ne g.ne]
  exact r.1 i j t g

theorem At.comp (v : At n x y a b) {w : ℕ → Ω} (h : At n y w b c) :
    At n x w a c := E.comp v h

theorem At.weaken (h : At n x y a b) (v : 0 < n) (ac : a ≤ c) (cd : c ≤ d)
    (db : d ≤ b) (t : ∀ i < n, y i < d) : At n x y c d := by
  unfold At at *
  have w := h.weaken (e:=c) (c:=d) (by simpa using ac) cd (by simpa using db)
    (fun i j => by rw [Function.update_of_ne j.ne];exact t i j) (.inl v)
  simpa only [Function.update_idem] using w

theorem Age.fixed (h : Age q a b) (v : 0 < n) (w : Prefix n x q) :
    At n x x a b := by
  classical
  have z := h.lo
  have u := h.le
  refine unfold_E.mpr ⟨⟨w.inc z,w.inc (z.trans_le u),?_⟩,?_⟩
  · intro i j
    rcases j.eq_or_lt with rfl|j
    · simpa using u
    simp only [Function.update_of_ne j.ne,le_refl]
  intro F l
  rw [Function.update_self] at l
  obtain ⟨f,g⟩ := E.respond h F l
  have m (y) (j : y ∈ F) (s : y ≤ q) : f y = y := by
    rcases s.lt_or_eq with s|rfl
    · exact g.fix _ j s
    exact g.pin 0 (by decide) j
  refine ⟨f,g.mono,?_,?_,?_,g.keep⟩
  · rw [Function.update_of_ne v.ne]
    exact fun _ i t => m _ i (t.le.trans (w.2 _ v))
  · intro i j
    rcases j.eq_or_lt with rfl|j
    · rw [Function.update_self]
      exact fun t => (lt_irrefl _ (l _ t)).elim
    rw [Function.update_of_ne j.ne,Function.update_of_ne j.ne]
    exact fun t => m _ t (w.2 i j)
  rw [Function.update_self]
  exact g.bound

theorem Age.outputs (h : Age q a b) (v : 0 < n) (w : Prefix n x q)
    (s : b ≤ c) : At n x y b c ↔ At n x y a c := by
  refine ⟨fun t => (h.fixed v w).comp t,fun t => t.weaken v h.le s le_rfl ?_⟩
  intro i u
  simpa only [Function.update_of_ne u.ne,Function.update_self] using
    (E.shape t).right i n u le_rfl

theorem Age.inputs (h : Age q a b) (v : 0 < n) (w : Prefix n y q)
    (s : c ≤ a) : At n x y c a ↔ At n x y c b :=
  ⟨fun t => t.comp (h.fixed v w),
   fun t => t.weaken v le_rfl s h.le (fun _ j => (w.2 _ j).trans_lt h.lo)⟩

theorem Age.both (h : Age q a b) (v : 0 < n) (w : Prefix n x q) (s : Prefix n y q)
    (l : a ≤ c) (t : c ≤ d) (g : d ≤ b) :
    At n x y c d ↔ At n x y a b := by
  have e := h.fixed v w
  have f := h.fixed v s
  have r : At n x x a c := e.weaken v le_rfl l (t.trans g)
    (fun _ j => (w.2 _ j).trans_lt (h.lo.trans_le l))
  have j : At n y y d b := f.weaken v (l.trans t) g le_rfl
    (fun _ i => (s.2 _ i).trans_lt (h.lo.trans_le h.le))
  exact ⟨fun k => (r.comp k).comp j,
    fun k => k.weaken v l t g (fun _ i => (s.2 _ i).trans_lt (h.lo.trans_le (l.trans t)))⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Prefix.inc
#print axioms LogicUnity.CrossRepo.JointPinsRoom.At.comp
#print axioms LogicUnity.CrossRepo.JointPinsRoom.At.weaken
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Age.fixed
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Age.outputs
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Age.inputs
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Age.both
