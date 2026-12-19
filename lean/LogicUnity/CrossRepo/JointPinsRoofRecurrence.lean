import LogicUnity.CrossRepo.JointPinsMotionChain

/-!
# Testing reach to the next point using just the moving rows on one roof

The only tests needed at a are those with both roofs a and
at least one moved interior coordinate. The bound for the
replacement roof must be common to the finite diagram.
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


def Fits (a : Ω) (F : Finset Ω) (n : ℕ) (x y : ℕ → Ω) : Prop :=
  E n x y ∧ x n = a ∧ y n = a ∧
  (∀ i < n, x i ∈ F ∧ y i ∈ F) ∧ ∃ i < n, x i < y i

def Repeats (a : Ω) (F : Finset Ω) (b : Ω) : Prop :=
  ∀ n x y, Fits a F n x y → E n (Function.update x n b) (Function.update y n b)

def Recurrent (a : Ω) : Prop :=
  ∀ F : Finset Ω, (∀ p ∈ F, p < a) → ∃ b < a, (∀ p ∈ F, p < b) ∧ Repeats a F b

theorem Fits.map (d : Fits a F n x y) (h : PosCopy c a (insert a F) f)
    (l : ∀ p ∈ F, p < a) :
    E n (Function.update x n (f a)) (Function.update y n (f a)) := by
  classical
  obtain ⟨e,u,v,s,_⟩ := d
  have mem (i) (b : i ≤ n) : x i ∈ insert a F ∧ y i ∈ insert a F := by
    rcases b.eq_or_lt with rfl|b
    · simp [u,v]
    simp [(s i b).1,(s i b).2]
  refine (h.keep _ _ _ e mem).congr ?_ ?_
  · intro i b
    rcases b.eq_or_lt with rfl|b
    · simp [u]
    rw [Function.comp_apply,Function.update_of_ne b.ne]
    exact h.fix _ (mem i b.le).1 (l _ (s i b).1)
  intro i b
  rcases b.eq_or_lt with rfl|b
  · simp [v]
  rw [Function.comp_apply,Function.update_of_ne b.ne]
  exact h.fix _ (mem i b.le).2 (l _ (s i b).2)

theorem recurrent (r : Reach a c) (b : a < c) : Recurrent a := by
  classical
  intro F l
  obtain ⟨f,h⟩ := r.respond (insert a F) (fun p m => by
    rcases Finset.mem_insert.mp m with rfl|m
    exacts [b,(l p m).trans b])
  have s : a ∈ insert a F := Finset.mem_insert_self _ _
  refine ⟨f a,h.bound _ s,?_,fun _ _ _ t => t.map ⟨h.mono,h.fix,h.bound,h.keep⟩ l⟩
  intro p m
  have z : p ∈ insert a F := Finset.mem_insert.mpr (.inr m)
  exact (h.fix _ z (l p m)).symm.trans_lt (h.mono _ z _ s (l p m))

theorem Repeats.keep (d : Repeats a F b) (l : ∀ p ∈ F, p < b) (h : b < a)
    (fo : ∀ p ∈ F, f p = p) (fa : f a = b)
    (e : E n x y) (mem : ∀ i ≤ n, x i ∈ insert a F ∧ y i ∈ insert a F) :
    E n (f ∘ x) (f ∘ y) := by
  classical
  have lo {p} (i : p ∈ insert a F) : p ≤ a :=
    (Finset.mem_insert.mp i).elim (fun eq => eq.le) fun s => ((l p s).trans h).le
  have below {p} (i : p ∈ insert a F) (u : p < a) : p ∈ F :=
    (Finset.mem_insert.mp i).resolve_left u.ne
  have sm (i) (u : i < n) : x i ∈ F ∧ y i ∈ F :=
    ⟨below (mem i u.le).1 ((e.shape.left i n u le_rfl).trans_le (lo (mem n le_rfl).1)),
      below (mem i u.le).2 ((e.shape.right i n u le_rfl).trans_le (lo (mem n le_rfl).2))⟩
  have idX (i) (u : i < n) : (f ∘ x) i = x i := fo _ (sm i u).1
  have idY (i) (u : i < n) : (f ∘ y) i = y i := fo _ (sm i u).2
  rcases (lo (mem n le_rfl).2).eq_or_lt with y'|y'
  case inr =>
    refine e.congr ?_ ?_
    · intro i u
      rcases u.eq_or_lt with rfl|u
      · exact (fo _ (below (mem _ le_rfl).1 ((e.shape.le _ le_rfl).trans_lt y'))).symm
      exact (idX i u).symm
    intro i u
    rcases u.eq_or_lt with rfl|u
    · exact (fo _ (below (mem _ le_rfl).2 y')).symm
    exact (idY i u).symm
  have yb : (f ∘ y) n = b := (congrArg f y').trans fa
  have Y (i) (u : i ≤ n) : Function.update y n b i = (f ∘ y) i := by
    rcases u.eq_or_lt with rfl|u
    · exact (Function.update_self ..).trans yb.symm
    exact (Function.update_of_ne u.ne _ _).trans (idY _ u).symm
  rcases (lo (mem n le_rfl).1).eq_or_lt with x'|x'
  · have X (i) (u : i ≤ n) : Function.update x n b i = (f ∘ x) i := by
      rcases u.eq_or_lt with rfl|u
      · exact (Function.update_self ..).trans ((congrArg f x').trans fa).symm
      exact (Function.update_of_ne u.ne _ _).trans (idX _ u).symm
    by_cases p : ∃ i < n, x i < y i
    · exact (d n x y ⟨e,x',y',sm,p⟩).congr X Y
    have t : E n (Function.update x n b) (Function.update x n b) := by
      apply E.refl
      intro i j ij jn
      rw [Function.update_of_ne (ij.trans_le jn).ne]
      rcases jn.eq_or_lt with rfl|jn
      · rw [Function.update_self]; exact l _ (sm i ij).1
      rw [Function.update_of_ne jn.ne]; exact e.shape.left i j ij jn.le
    refine t.congr X fun i u => Eq.trans ?_ (Y i u)
    rcases u.eq_or_lt with rfl|u
    · simp
    rw [Function.update_of_ne u.ne,Function.update_of_ne u.ne]
    exact (e.shape.le _ u.le).eq_or_lt.resolve_right fun z => p ⟨_,u,z⟩
  have xl := below (mem n le_rfl).1 x'
  refine (e.weaken le_rfl (l _ xl).le (h.le.trans_eq y'.symm)
    (fun i u => l _ (sm i u).2) (.inr rfl)).congr ?_ Y
  intro i u
  rcases u.eq_or_lt with rfl|u
  · exact (Function.update_self ..).trans (fo _ xl).symm
  exact (Function.update_of_ne u.ne _ _).trans (idX _ u).symm

theorem next_iff (k : a ⋖ c) : Reach a c ↔ Recurrent a := by
  classical
  refine ⟨fun h => recurrent h k.lt,fun h => unfold_E.mpr ⟨⟨by omega,by omega,
    fun _ _ => k.lt.le⟩,?_⟩⟩
  intro G r
  let F := G.filter (· < a)
  obtain ⟨b,ba,l,d⟩ := h F (fun _ m => (Finset.mem_filter.mp m).2)
  let f := fun p => if p = a then b else p
  have fa : f a = b := if_pos rfl
  have fo (p) (m : p ∈ F) : f p = p := if_neg ((l _ m).trans ba).ne
  have low (p) (j : p ∈ G) : p ≤ a := k.le_of_lt (r _ j)
  have sm (p) (j : p ∈ G) (u : p < a) : p ∈ F := Finset.mem_filter.mpr ⟨j,u⟩
  have g {p} (j : p ∈ G) : p ∈ insert a F :=
    Finset.mem_insert.mpr ((low p j).eq_or_lt.imp_right (sm _ j))
  refine ⟨f,?_,fun p j u => fo _ (sm _ j u),fun _ _ m => (lt_irrefl c (r _ m)).elim,
    ?_,fun _ _ _ e i => d.keep l ba fo fa e (fun _ w => ⟨g (i _ w).1,g (i _ w).2⟩)⟩
  · intro p i q j u
    have m := sm _ i (u.trans_le (low _ j))
    rw [fo _ m]
    rcases (low _ j).eq_or_lt with rfl|w
    · rw [fa]; exact l _ m
    rw [fo _ (sm _ j w)]
    exact u
  intro p i
  rcases (low _ i).eq_or_lt with rfl|w
  · exact fa.trans_lt ba
  exact (fo _ (sm _ i w)).trans_lt w


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.Fits.map
#print axioms LogicUnity.CrossRepo.JointPinsRoom.recurrent
#print axioms LogicUnity.CrossRepo.JointPinsRoom.Repeats.keep
#print axioms LogicUnity.CrossRepo.JointPinsRoom.next_iff
