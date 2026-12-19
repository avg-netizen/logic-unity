import LogicUnity.CrossRepo.JointPinsPairImages

/-!
# Simultaneous translated application on a prescribed signed domain

The composition equations are global. The five families in LawsAt
give partial application data. They do not define all products.
-/
namespace LogicUnity.CrossRepo.JointPinsRoom
open JointPins SubtleOmega TriplesMeasureSeeds CompletionLos DotBetweenSeedApplication
open FactLogic
set_option linter.unusedSectionVars false
universe u v
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω] {M : NormalMeasure Ω}
open Cardinal
local notation "I" => IterUlt M
namespace PairSlots
variable {H : Set (IterUlt M)} {q r : ℕ → ℕ} {i n a b : ℕ}
variable {g : Ω → Ω → Ω → Ω} {t : ℕ → Ω}
local notation "s" => seed (M:=M)
variable {f : H → IterUlt M}
open RealizePair (slots slots_seed slots_shift slot_agree range_iff)
local notation "K" => omitSlot M
open RealizePair (atSeed pair iterate)
local notation "Ft" => SubtleOmega.Fact
variable {A : Set (IterUlt M)} {F : ℕ → IterUlt M → IterUlt M}


structure Tower (H A : Set I) (F : ℕ → I → I) : Prop extends ApplicationDomain H A (F 0) where
  equations : ∀ x, LawsAt K F x
  inverse : ∀ {q : ℕ → ℕ} (u : StrictMono q) (x : I), shift M _ u x ∈ A ↔ x ∈ A
  invariant : ∀ n x, F n x ∈ A ↔ x ∈ A
  signed : ∀ n, DiagramOn A (F n)
  fix : ∀ n, ∀ x < s n, F n x = x
  start : ∀ n, F n (s n) = s (n+2)
  endpt : ∀ n i, n+2 ≤ i → F n (s i) = s (i+1)
  trace : ∀ n, ∀ x ∈ H, F n x ∈ H ↔ n+1 ∉ slots x
  support : ∀ n, ∀ x ∈ H, slots (F n x) = (slots x).biUnion (changeAt n)
  top : ∀ n, ∀ x ∈ H, x < s (n+3) → x < F n (s (n+1))
  split : ∀ n, let d := F n (s (n+1))
               F n d = K (n+2) d ∧ F n d < K (n+1) d ∧ K (n+1) d < K n d
  replies : ∀ n, RepliesAt A n (F n)
  depends : ∀ n, ∀ x ∈ A, s (n+1) ≤ x → x < s (n+2) → {n,n+1,n+2} ⊆ slots (F n x)
  obstruction : ∀ n, ¬ StrictMono (F n)

theorem Copy.tower (v : Copy H f) : Tower H (Set.range f) v.action :=
  ⟨v.application,v.global,fun u => v.preimage u,v.returns,v.diagram,fun _ _ => v.fixed,
    v.critical,v.subsequent,fun n _ => v.returns_small n,fun n _ => v.old_support n,
    fun n _ => v.high_old n,v.split_at,v.replies,fun n _ => v.includes n,v.no_global⟩

theorem translated_domain {B : Set I} {κ : Cardinal.{u}} (l : ℵ₀ ≤ κ)
    (b : #B ≤ κ) (m : κ ≤ #Ω) :
    ∃ (H A : Set I) (F : ℕ → I → I), B ⊆ H ∧ #A ≤ κ ∧ Tower H A F := by
  obtain ⟨H,h,g,f,v⟩ := copy l b m
  exact ⟨H,Set.range f,_,h,mk_range_le.trans g,v.tower⟩

namespace Tower
variable (d : Tower H A F)
include d

theorem fresh_support (n : ℕ) : slots (F n (s (n+1))) = {n,n+1,n+2} := by
  rw [d.support _ _ (d.small.seeds _),slots_seed,Finset.singleton_biUnion,changeAt,if_pos rfl]

theorem signed_gap (n : ℕ) : s (n+2) < F n (s (n+1)) ∧ F n (s (n+1)) < s (n+3) := by
  have m (i j : ℕ) (l : i < j) := ((d.signed n).order (d.seeds i) (d.seeds j)).mp
    (seed_strictMono M l)
  exact ⟨(d.start n).symm.trans_lt (m _ _ (Nat.lt_succ_self n)),
    (m _ _ (Nat.lt_succ_self (n+1))).trans_eq (d.endpt n _ le_rfl)⟩

theorem triple_at (n : ℕ) : Ft [s (n+2),F n (s (n+1)),s (n+3)] 1 := by
  have a : Ft [s n,s (n+1),s (n+2)] 1 :=
    seed_fact (M:=M) (L:=[n,n+1,n+2]) (by simp) (by decide) (by simp)
  have t := ((d.signed n).facts [s n,s (n+1),s (n+2)] 1 (by simp [d.seeds])).mp a
  simpa only [List.map_cons,List.map_nil,d.start,d.endpt n _ le_rfl] using t

theorem all_escape (n : ℕ) {U V : List I}
    (a : Answer (BelowR Ft (s (n+3))) (packetAt n (F n)) 2 U V) :
    ∀ y ∈ V, y ∉ H := by
  intro y hy w
  exact (d.top n y w ((a.2.2.1 y hy).2 (s (n+3)) (by simp [packetAt]))).not_gt
    ((a.2.2.1 y hy).1 (F n (s (n+1))) (by simp [packetAt]))

theorem answers_at (n : ℕ) {U : List I} (l : ∀ x ∈ U, x ∈ A)
    (h : ReqAt (packetAt n (F n)) 2 U) :
    Answer (BelowR Ft (s (n+3))) (packetAt n (F n)) 2 U (U.map (F n)) ∧
    Ft (fList (packetAt n (F n)) U (U.map (F n)) 2) (2 + U.length) ∧
    ∀ y ∈ U.map (F n), y ∈ A \ H ∧ {n,n+1,n+2} ⊆ slots y := by
  obtain ⟨a,g⟩ := (d.replies n).2 U l h
  refine ⟨a,g,fun y hy => ?_⟩
  have w := d.all_escape n a y hy
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
  have t := h.2.2 x hx
  exact ⟨⟨(d.invariant _ _).mpr (l _ hx),w⟩,d.depends n _ (l _ hx)
    (t.1 (s (n+1)) (by simp [packetAt])).le
    (t.2 (s (n+2)) (by simp [packetAt]))⟩

end Tower


end PairSlots

end LogicUnity.CrossRepo.JointPinsRoom

#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Copy.tower
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.translated_domain
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Tower.fresh_support
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Tower.signed_gap
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Tower.triple_at
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Tower.all_escape
#print axioms LogicUnity.CrossRepo.JointPinsRoom.PairSlots.Tower.answers_at
