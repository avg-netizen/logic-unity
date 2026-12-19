import LogicUnity.CrossRepo.ImageCoreChangeTop

/-!
# Terminal invariance through the full completion operator

Suppose a bounds every proper entry of suitable continuations
with head p. If two roofs both allow positive finite copies
fixing the points below a, they give identical truth values
on every prefix below a with this head.
-/

namespace LogicUnity.CrossRepo.ImageCoreBlocks

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse ImageCorePosCollapseAndTruncation

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}
local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg


def Safe (p d : Ω) :=
  ∀ {xs : List Ω} {c : Ω} {l : ℕ}, xs.head? = some p →
    Fact (xs ++ [c]) l → Suitable (xs ++ [c]) l → ∀ x ∈ xs, x < d

theorem Local.change (ad : a ≤ d) (ac : a ≤ c)
    (k : Local a d c) (b : Local a c d) (u : Safe p a)
    (head : xs.head? = some p) (v : ∀ y ∈ xs, y < a)
    (h : Fact (xs ++ [c]) l) : Fact (xs ++ [d]) l := by
  let G : Set (List Ω × ℕ) := {w | ∃ z : List Ω,
    w.1 = z ++ [d] ∧ z.head? = some p ∧ (∀ y ∈ z, y < a) ∧ Fact (z ++ [c]) w.2}
  suffices r : G ≤ Φ (BelowR Fact d) d G from
    coinduct d G r (xs ++ [d],l) ⟨xs,rfl,head,v,h⟩
  rintro ⟨_,m⟩ ⟨z,rfl,e,t,g⟩
  have top : (z ++ [c]).getLast? = some c := by simp
  obtain ⟨w,r⟩ := fact_unfold top g
  refine ⟨by simp,Local.basic w t ad ac b k,?_⟩
  intro s us j
  have n : z.length = 2*m := by simpa using s.1
  have sm : Suitable (z ++ [c]) m := ⟨by simp [n],s.2⟩
  obtain ⟨ys,y,f⟩ := r sm us (req_change n (by have := s.2;omega)
    (fun x i => (t x i).trans_le ac) j)
  rw [final_eq n] at f
  have q : (expand z us ys m).head? = some p := expand_head (by have := s.2;omega) e
  have z' : Suitable (expand z us ys m ++ [c]) (m+us.length) :=
    ⟨by simp [expand_len n y.1],s.2.trans (Nat.le_add_right ..)⟩
  have l' := u q f z'
  exact ⟨ys,answer_smaller n y (fun _ i => (l' _ i).trans_le ad),
    _,final_eq n,q,l',f⟩

theorem Local.constant (ad : a ≤ d) (ac : a ≤ c)
    (k : Local a d c) (b : Local a c d) (u : Safe p a)
    (head : xs.head? = some p) (v : ∀ y ∈ xs, y < a) :
    Fact (xs ++ [c]) l ↔ Fact (xs ++ [d]) l :=
  ⟨Local.change ad ac k b u head v,Local.change ac ad b k u head v⟩

theorem change (k : PosCovers a d) (b : PosCovers a c) (u : Safe p a)
    (head : xs.head? = some p) (v : ∀ y ∈ xs, y < a)
    (h : Fact (xs ++ [c]) l) : Fact (xs ++ [d]) l :=
  Local.change (le_of_posCovers k) (le_of_posCovers b) (.of_covers k) (.of_covers b) u head v h

theorem constant (k : PosCovers a d) (b : PosCovers a c) (u : Safe p a)
    (head : xs.head? = some p) (v : ∀ y ∈ xs, y < a) :
    Fact (xs ++ [c]) l ↔ Fact (xs ++ [d]) l :=
  ⟨change k b u head v,change b k u head v⟩

theorem down (k : PosCoreI d) (b : d ≤ c) (u : Safe p d)
    (head : xs.head? = some p) (v : ∀ y ∈ xs, y < d)
    (h : Fact (xs ++ [c]) l) : Fact (xs ++ [d]) l :=
  change k (posCovers_mono_right b k) u head v h

theorem terminal (k : PosCoreI d) (b : d ≤ c) (u : Safe p d)
    (head : xs.head? = some p) (v : ∀ y ∈ xs, y < d) :
    Fact (xs ++ [c]) l ↔ Fact (xs ++ [d]) l :=
  ⟨down k b u head v,ImageCoreLiftAndInvariance.fact_lift_of_posCoreI k b v⟩

include reg

theorem safe_next (ca : (Set.Iio a).Countable) (b : a ≤ p) (t : p < posNext a) :
    Safe p (posNext a) := by
  intro xs c l e h s
  obtain ⟨w,rfl⟩ := List.head?_eq_some_iff.mp e
  have m := s.1
  have n := s.2
  have v : l+1 < ((p :: w) ++ [c]).length := by omega
  have d := below_all reg ca h v b t
  simpa only [List.dropLast_concat] using d

theorem safe_noncore (cp : (Set.Iio p).Countable) (b : p < d)
    (v : ¬PosCoreI p) (k : PosCoreI d) : Safe p d := by
  have t : p < posNext p := (posNext_spec reg cp).1.lt_of_ne
    (fun z => v ((posNext_eq_iff reg cp).mp z.symm))
  have m := (posNext_spec reg cp).2.2.1 d (posCovers_mono_left b.le k)
  intro xs c l e h s x y
  exact (safe_next reg cp le_rfl t e h s _ y).trans_le m

theorem least_safe (b : p < leastPosCoreI reg) : Safe p (leastPosCoreI reg) :=
  safe_noncore reg ((Iio_leastPosCoreI_countable reg).mono (fun _ s => s.trans b)) b
    (fun k => b.not_ge (leastPosCoreI_le reg k)) (leastPosCoreI_posCoreI reg)

theorem least_terminal (b : leastPosCoreI reg ≤ c)
    (v : ∀ y ∈ xs, y < leastPosCoreI reg) :
    Fact (xs ++ [c]) l ↔ Fact (xs ++ [leastPosCoreI reg]) l := by
  cases xs with
  | nil =>
    apply ImageCoreLiftAndInvariance.fact_tail_iff_of_posCoreI (leastPosCoreI_posCoreI reg) b v
    simp [Suitable]
    omega
  | cons p w =>
    exact terminal (leastPosCoreI_posCoreI reg) b (least_safe reg (v p List.mem_cons_self)) rfl v


end LogicUnity.CrossRepo.ImageCoreBlocks


#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Local.change
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Local.constant
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.change
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.constant
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.down
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.terminal
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.safe_next
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.safe_noncore
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.least_safe
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.least_terminal
