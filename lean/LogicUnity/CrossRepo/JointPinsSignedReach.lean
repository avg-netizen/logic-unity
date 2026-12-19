import LogicUnity.CrossRepo.JointPinsNegativeTest

/-!
# Simultaneous reflection of negative rows with low left coordinates

Every reach has responses correct in both directions for all
rows with low interior outputs and head at most the cut. At
the immediate successor this includes every row.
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


def ReflectLeft (a : Ω) (F : Finset Ω) (f : Ω → Ω) :=
  ∀ n x y, On F n x y → Left a n x → E n (f ∘ x) (f ∘ y) → E n x y

def Signed (a : Ω) (F : Finset Ω) (f : Ω → Ω) :=
  PosCopy a a F f ∧ ∀ n x y, On F n x y → (E n x y ↔ E n (f ∘ x) (f ∘ y))

def ReflectLocked (G F : Finset Ω) (f : Ω → Ω) :=
  ∀ n x y, On F n x y → Locked G f n x → E n (f ∘ x) (f ∘ y) → E n x y

theorem locked_hull (a b : Ω) (l : ∀ v ∈ F, v < c) :
    ∃ G : Finset Ω, F ⊆ G ∧ (∀ p ∈ G, p < c) ∧
      ∀ f, PosCopy a b G f → ReflectLocked G F f := by
  classical
  rcases F.eq_empty_or_nonempty with rfl|h
  · refine ⟨∅,Finset.Subset.refl _,l,fun f _ n x y t => ?_⟩
    exact (Finset.notMem_empty _ (t n le_rfl).1).elim
  obtain ⟨k,w,_,s,_⟩ := diagram h
  let L (r : RowReq (k+1)) := padIdx w (w 0) r.2.1
  let R (r : RowReq (k+1)) := padIdx w (w 0) r.2.2
  have ll (r : RowReq (k+1)) : R r r.1.1 < c := by
    apply l
    change R r _ ∈ (F : Set Ω)
    rw [←s]
    simp only [R,padIdx,dif_pos (Nat.lt_succ_self _)]
    exact Set.mem_range_self _
  choose B low keep using fun r => failure_locked (x:=L r) (ll r) a b
  let G := F ∪ Finset.univ.biUnion B
  have sub : F ⊆ G := Finset.subset_union_left
  have sb (r : RowReq (k+1)) : B r ⊆ G :=
    fun v j => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r,Finset.mem_univ _,j⟩)
  refine ⟨G,sub,?_,?_⟩
  · intro y m
    rcases Finset.mem_union.mp m with j|j
    · exact l _ j
    obtain ⟨r,_,b⟩ := Finset.mem_biUnion.mp j
    exact low r _ b
  intro f u n x y v left e
  have d := pull_shape (u.restrict sub) v e.shape
  have idx {p} (j : p ∈ F) : ∃ i, w i = p := by
    change p ∈ Set.range w
    rw [s]
    exact j
  choose I ei using fun i : Fin (n+1) => idx (v i.val (Nat.le_of_lt_succ i.isLt)).1
  choose J ej using fun i : Fin (n+1) => idx (v i.val (Nat.le_of_lt_succ i.isLt)).2
  have si : StrictMono (w ∘ I) := by
    intro i j b
    rw [Function.comp_apply,Function.comp_apply,ei,ei]
    exact d.left _ _ b (Nat.le_of_lt_succ j.isLt)
  have ni : Function.Injective I := fun _ _ g => si.injective (congrArg w g)
  have sn : n < k+1 := by simpa using Fintype.card_le_of_injective I ni
  let r : RowReq (k+1) := ⟨⟨n,sn⟩,I,J⟩
  have ex (i) (j : i ≤ n) : L r i = x i := by
    simp only [L,r,padIdx,dif_pos (Nat.lt_succ_of_le j)]
    exact ei ⟨i,_⟩
  have ey (i) (j : i ≤ n) : R r i = y i := by
    simp only [R,r,padIdx,dif_pos (Nat.lt_succ_of_le j)]
    exact ej ⟨i,_⟩
  have onR : On G n (L r) (R r) := by
    intro i j
    rw [ex _ j,ey _ j]
    exact ⟨sub (v _ j).1,sub (v _ j).2⟩
  have leftR : Locked G f n (L r) := by
    refine ⟨fun _ j h => left.1 _ j (h.trans_eq (ex 0 (Nat.zero_le _))),?_,?_⟩
    · intro i b
      rw [ex _ b.le]
      exact left.2.1 _ b
    rw [ex n le_rfl]
    exact left.2.2
  have er : E n (f ∘ L r) (f ∘ R r) :=
    e.congr (fun i j => congrArg f (ex _ j).symm) (fun i j => congrArg f (ey _ j).symm)
  exact (keep r G f (sb r) u onR leftR er).congr ex ey

theorem failure_hull (a : Ω) (l : ∀ v ∈ F, v < c) :
    ∃ G : Finset Ω, F ⊆ G ∧ (∀ p ∈ G, p < c) ∧
      ∀ f, PosCopy a a G f → ReflectLeft a F f := by
  obtain ⟨G,s,t,g⟩ := locked_hull a a l
  refine ⟨G,s,t,?_⟩
  intro f h n x y u v
  have m : On G n x y := fun _ i => ⟨s (u _ i).1,s (u _ i).2⟩
  exact g _ h n x y u (left_locked h m v)

theorem signed_reach (r : Reach a c) (l : ∀ v ∈ F, v < c) :
    ∃ f, PosCopy a a F f ∧ ReflectLeft a F f := by
  obtain ⟨G,s,v,t⟩ := failure_hull a l
  obtain ⟨f,h⟩ := r.respond G v
  have p : PosCopy a a G f := ⟨h.mono,h.fix,h.bound,h.keep⟩
  exact ⟨f,p.restrict s,t f p⟩

theorem left_of_next (k : a ⋖ c) (l : ∀ v ∈ F, v < c) (u : PosCopy a a F f)
    (s : On F n x y) (e : E n (f ∘ x) (f ∘ y)) : Left a n x :=
  ⟨k.le_of_lt (l _ (s _ (Nat.zero_le _)).1),
    fun i t => ((pull_shape u s e.shape).left i n t le_rfl).trans_le
      (k.le_of_lt (l _ (s _ le_rfl).1))⟩

theorem signed_next_iff (k : a ⋖ c) :
    Reach a c ↔ ∀ F : Finset Ω, (∀ v ∈ F, v ≤ a) → ∃ f, Signed a F f := by
  constructor
  · intro r F l
    have w := fun p h => (l p h).trans_lt k.lt
    obtain ⟨f,h,z⟩ := signed_reach r w
    exact ⟨f,h,fun n x y s => ⟨fun d => h.keep n x y d s,
      fun e => z _ _ _ s (left_of_next k w h s e) e⟩⟩
  intro v
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => k.lt.le⟩,?_⟩
  intro F l
  obtain ⟨f,h,_⟩ := v F (fun p t => k.le_of_lt (l p t))
  exact ⟨f,h.mono,h.fix,fun _ _ j => (lt_irrefl c (l c j)).elim,h.bound,h.keep⟩

theorem signed_core_iff [NoMaxOrder Ω] :
    Core a ↔ ∀ F : Finset Ω, ∃ f, PosCopy a a F f ∧ ReflectLeft a F f := by
  classical
  constructor
  · intro v F
    let G := insert a F
    have m : G.Nonempty := ⟨a,by simp [G]⟩
    obtain ⟨c,l⟩ := exists_gt (G.max' m)
    have d (p) (h : p ∈ G) := (Finset.le_max' _ _ h).trans_lt l
    exact signed_reach (v c (d a (by simp [G]))) (fun p i => d p (by simp [G,i]))
  intro v c t
  refine unfold_E.mpr ⟨⟨by omega,by omega,fun _ _ => t.le⟩,?_⟩
  intro F l
  obtain ⟨f,h,_⟩ := v F
  exact ⟨f,h.mono,h.fix,fun _ _ j => (lt_irrefl c (l c j)).elim,h.bound,h.keep⟩


end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.locked_hull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.failure_hull
#print axioms LogicUnity.CrossRepo.JointPinsRoom.signed_reach
#print axioms LogicUnity.CrossRepo.JointPinsRoom.left_of_next
#print axioms LogicUnity.CrossRepo.JointPinsRoom.signed_next_iff
#print axioms LogicUnity.CrossRepo.JointPinsRoom.signed_core_iff
