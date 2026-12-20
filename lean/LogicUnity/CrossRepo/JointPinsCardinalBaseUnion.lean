import LogicUnity.CrossRepo.JointPinsCardinalBaseCharts

/-!
# Finite amalgamation of increasing sequences

An arbitrary finite family of ground coordinates lies on a common
increasing sequence. Matching an initial segment of an input then
gives an honest increasing reindexing of all the natural numbers.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {i j n : ℕ} {r h : Ω → Ω}


theorem covers (v : D ∈ M.U) (F : Finset Ω) (m : ∀ x ∈ F, x ∈ D) :
    ∃ t, Good D t ∧ ∀ x ∈ F, x ∈ Set.range t := by
  classical
  obtain ⟨a,u⟩ := M.U.nonempty_of_mem v
  let G := insert a F
  have l : G.Nonempty := ⟨a,Finset.mem_insert_self _ _⟩
  have b (x) (e : x ∈ G) : x ∈ D := (Finset.mem_insert.mp e).elim (fun q => q.symm ▸ u) (m x)
  obtain ⟨y,h,z⟩ := M.above v (G.max' l)
  obtain ⟨w,k,e⟩ := starts v h
  let f : Fin G.card ↪o Ω := G.orderEmbOfFin rfl
  have g (i) : f i ∈ G := G.orderEmbOfFin_mem _ i
  let t (i : ℕ) := if c : i < G.card then f ⟨i,c⟩ else w i
  refine ⟨t,⟨fun i j a => ?_,fun i => ?_⟩,fun x h => ?_⟩
  · unfold t
    split_ifs with u v
    · exact f.strictMono (show (⟨i,u⟩ : Fin G.card) < ⟨j,v⟩ from a)
    · exact (Finset.le_max' G _ (g _)).trans_lt
        (z.trans_le (e.symm.trans_le (k.1.monotone (Nat.zero_le j))))
    · omega
    exact k.1 a
  · unfold t
    split
    · exact b _ (g _)
    exact k.2 i
  have p : x ∈ Set.range f := by
    rw [show f = G.orderEmbOfFin rfl from rfl,Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_of_mem h
  obtain ⟨i,rfl⟩ := p
  exact ⟨i.val,by simp [t,i.isLt]⟩

theorem subindex (w : StrictMono t) (l : StrictMono u)
    (g : ∀ i < n, t i ∈ Set.range u) :
    ∃ p : ℕ → ℕ, StrictMono p ∧ ∀ i < n, u (p i) = t i := by
  choose f e using fun i : Fin n => g i.val i.isLt
  let N := Finset.univ.sup f
  let p (i : ℕ) := if b : i < n then f ⟨i,b⟩ else N + i + 1
  refine ⟨p,fun i j h => ?_,fun i h => ?_⟩
  · unfold p
    split_ifs with a b
    · apply l.lt_iff_lt.mp
      rw [e,e]
      exact w h
    · have d : f ⟨i,a⟩ ≤ N := Finset.le_sup (f:=f) (Finset.mem_univ _)
      omega
    · omega
    omega
  simp only [p,dif_pos h]
  exact e _

def band (t : ℕ → Ω) (n : ℕ) : Finset Ω := (Finset.range n).image t

theorem band_mem (w : Good D t) (x : Ω) (h : x ∈ band t n) : x ∈ D := by
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
  exact w.2 i

theorem band_at (t : ℕ → Ω) (a : i < n) : t i ∈ band t n :=
  Finset.mem_image_of_mem _ (Finset.mem_range.mpr a)

structure Map (D : Set Ω) (r : Ω → Ω) : Prop where
  mono : StrictMonoOn r D
  maps : Set.MapsTo r D D

theorem Map.good (a : Map D r) (w : Good D t) : Good D (r ∘ t) :=
  ⟨fun i j l => a.mono (w.2 i) (w.2 j) (w.1 l),fun i => a.maps (w.2 i)⟩

theorem Map.comp (a : Map D r) (b : Map D h) : Map D (r ∘ h) :=
  ⟨fun _ w _ z l => a.mono (b.maps w) (b.maps z) (b.mono w z l),a.maps.comp b.maps⟩

end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.covers
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.subindex
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.band_mem
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.band_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Map.good
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.Map.comp


/-!
# The ground hull of the whole selected set

Every finite subset of the union of the charts can be read on
one chart. This makes the union closed under the actual witness
operations of the ground order, including witnesses of failures.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom.CardinalGap
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic Cardinal
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
local notation "I" => IterUlt M

local notation "s" => seed (M:=M)
namespace Ground
open Direct ImageCore
variable {H : Set (IterUlt M)} {D S : Set Ω} {ι : Type u} {R : ι → Extra Ω}
variable {t : ℕ → Ω} {p q : ℕ → ℕ} {c : Cardinal.{u}}

open Families.Blocks.Wide (Trials trial valid)
variable {d : Ω}

variable {u : ℕ → Ω}

variable {i j n : ℕ} {r h : Ω → Ω}

variable (v : Checks M d H D R)


def arena (H : Set I) (D : Set Ω) := {x | ∃ t, Good D t ∧ ∃ a : H, sample t a = x}

theorem belongs (w : Good D t) (x : H) : sample t x ∈ arena H D := ⟨t,w,x,rfl⟩

theorem sample_agree (x : H) (h : ∀ i < (rep x.val).arity, t i = u i) :
    sample t x = sample u x := val_congr _ h

include v

theorem seed_subset : D ⊆ arena H D := by
  intro a m
  obtain ⟨t,w,rfl⟩ := starts v.large m
  exact ⟨t,w,v.point 0,v.seed w 0⟩

theorem read_on (w : Good D t) (l : Good D u) (x : H)
    (m : ∀ a ∈ band t (rep x.val).arity, a ∈ Set.range u) :
    ∃ a : H, sample u a = sample t x := by
  obtain ⟨p,d,e⟩ := subindex (n:=(rep x.val).arity) w.1 l.1 (fun _ b => m _ (band_at t b))
  exact ⟨v.act d x,(v.reindex l d x).trans (sample_agree x e)⟩

theorem finite (F : Finset Ω) (m : ∀ x ∈ F, x ∈ arena H D) :
    ∃ t, Good D t ∧ ∀ x ∈ F, ∃ a : H, sample t a = x := by
  classical
  choose f w a e using fun x : F => m x.val x.property
  let L (x : F) := band (f x) (rep (a x).val).arity
  obtain ⟨t,b,g⟩ := covers v.large (Finset.univ.biUnion L) (by
    intro y h
    obtain ⟨x,_,q⟩ := Finset.mem_biUnion.mp h
    exact band_mem (w x) y q)
  refine ⟨t,b,fun x h => ?_⟩
  let z : F := ⟨x,h⟩
  obtain ⟨k,r⟩ := read_on v (w z) b (a z)
    (fun y l => g y (Finset.mem_biUnion.mpr ⟨z,Finset.mem_univ z,l⟩))
  exact ⟨k,r.trans (e z)⟩

omit v in
theorem pull_list (L : List Ω) (m : ∀ a ∈ L, ∃ x : H, sample t x = a) :
    ∃ K : List H, K.map (sample t) = L := by
  induction L with
  | nil => exact ⟨[],rfl⟩
  | cons a L ih =>
    obtain ⟨x,rfl⟩ := m a List.mem_cons_self
    obtain ⟨K,rfl⟩ := ih (fun z q => m z (List.mem_cons_of_mem _ q))
    exact ⟨x::K,rfl⟩

theorem native : Native (arena H D) := by
  classical
  apply native_of_witness d
  intro a L K N l k n y e
  obtain ⟨t,w,m⟩ := finite v (L ++ K ++ N).toFinset (by
    intro z h
    simp only [List.mem_toFinset,List.mem_append] at h
    exact h.elim (fun r => r.elim (l _) (k _)) (n z))
  obtain ⟨A,rfl⟩ := pull_list (H:=H) (t:=t) L (fun x u => m x (by simp [u]))
  obtain ⟨B,rfl⟩ := pull_list (H:=H) (t:=t) K (fun x u => m x (by simp [u]))
  obtain ⟨C,rfl⟩ := pull_list (H:=H) (t:=t) N (fun x u => m x (by simp [u]))
  obtain ⟨i,b,q⟩ := List.mem_iff_getElem.mp e
  let X := A.map Subtype.val
  let Y := B.map Subtype.val
  let Z := C.map Subtype.val
  have g (P : List H) : ∀ x ∈ P.map Subtype.val, x ∈ H := by
    intro x h
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp h
    exact z.property
  refine ⟨t,w,⟨_,v.closed a i X Y Z (g A) (g B) (g C)⟩,?_⟩
  have h : run t (name d a i X Y Z) = atList d a i X Y Z t := v.close t w (⟨(a,i)⟩,A,B,C)
  apply h.trans
  simp only [atList,X,Y,Z,List.map_map,show run (M:=M) t ∘ (Subtype.val : H → I) = sample t from rfl]
  simpa [List.getD_eq_getElem?_getD,b] using q

end Ground

end LogicUnity.CrossRepo.JointPinsRoom.CardinalGap

#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.seed_subset
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.read_on
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.finite
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.pull_list
#print axioms LogicUnity.CrossRepo.JointPinsRoom.CardinalGap.Ground.native

