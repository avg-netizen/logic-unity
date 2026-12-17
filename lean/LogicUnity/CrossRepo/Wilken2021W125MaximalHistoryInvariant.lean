import LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep

namespace LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W82CountableBlockKappaDepth
open LogicUnity.CrossRepo.Wilken2021W109EpsilonKappaMacro
open LogicUnity.CrossRepo.Wilken2021W116EvaluationReferenceStability
open LogicUnity.CrossRepo.Wilken2021W122NoNamedDestination
open LogicUnity.CrossRepo.Wilken2021W124ArbitrarySegmentNuStep
noncomputable section

def Link (r q : List O) : Prop := ∀ u, r=[u] → tEnd (headVal q) ≤ tEnd u

theorem chain_links {g : Grid} : g.IsChain Link ↔ SingleLinks g := by
  constructor
  · intro C p u r q E
    rw [E,List.append_assoc] at C
    exact (List.isChain_cons_cons.1 (List.isChain_append.1 C).2.1).1 u rfl
  · intro S
    induction g with
    | nil => simp
    | cons a g ih =>
      cases g with
      | nil => simp
      | cons b g =>
        refine List.isChain_cons_cons.2 ⟨?_,ih ?_⟩
        · intro u h
          subst a
          exact S [] u b g rfl
        · intro p u r q E
          exact S (a::p) u r q (by simp [E])

theorem links_kappa {g : Grid} (S : SingleLinks g) (x : O)
    (tail : ∀ u, g.getLast?=some [u] → tEnd x ≤ tEnd u) :
    SingleLinks (g++[[x]]) := by
  apply chain_links.1
  refine List.isChain_append.2 ⟨chain_links.2 S,by simp,?_⟩
  intro a ha b hb u h
  have B : [x]=b := by simpa using hb
  subst a
  rw [← B]
  exact tail u (by simpa using ha)

theorem links_same_last (p : Grid) {r w : List O} (S : SingleLinks (p++[r]))
    (head : headVal r=headVal w) : SingleLinks (p++[w]) := by
  obtain ⟨A,_,I⟩ := List.isChain_append.1 (chain_links.2 S)
  apply chain_links.1
  refine List.isChain_append.2 ⟨A,by simp,?_⟩
  intro a ha b hb u h
  have B : w=b := by simpa using hb
  rw [← B,← head]
  exact I a ha r (by simp) u h

structure Good (g : Grid) : Prop where
  nonempty : g ≠ []
  rows : ∀ r∈g,r ≠ []
  pos : ∀ r∈g,∀ x∈r,x ≠ 0
  nu : NuRegularRows g
  links : SingleLinks g
  firstCap : tEnd (firstVal g) ≤ upsilon ((initialSegment g).1+1)

private theorem tEnd_le_all (x : O) : tEnd x ≤ x := by
  by_cases z : x=0
  · subst x
    have no : ¬ ∃ q : O×O, IsLastSplit q.1 q.2 (0:O) := by
      rintro ⟨⟨a,b⟩,e,_,p,_⟩
      have B : b ≤ 0 := (le_add_self : b ≤ a+b).trans_eq e.symm
      exact p (le_antisymm B zero_le)
    rw [tEnd,lastSplit,dif_neg no]
  · exact tEnd_le z

theorem good_regular (c : IndexChain) (κ : KappaNuUpsilon c) (NZ : c.rows≠[[0]]) :
    Good c.rows :=
  ⟨c.nonempty,c.nonemptyRow,κ.2.1.2.2.2.1.resolve_left NZ,κ.1,singleton_links_regular c κ,
    (tEnd_le_all _).trans κ.2.1.2.1⟩

theorem good_kappa {g : Grid} (G : Good g) (x : O) (nz : x ≠ 0)
    (tail : ∀ u, g.getLast?=some [u] → tEnd x ≤ tEnd u) :
    Good (g++[[x]]) := by
  refine ⟨by simp,?_,?_,?_,links_kappa G.links x tail,?_⟩
  · intro a h
    rcases List.mem_append.1 h with h | h
    · exact G.rows a h
    · rw [List.mem_singleton.1 h]; simp
  · intro a h b hb
    rcases List.mem_append.1 h with h | h
    · exact G.pos a h b hb
    · have eq : b=x := List.mem_singleton.1 (List.mem_singleton.1 h ▸ hb)
      exact eq.symm ▸ nz
  · intro a h
    rcases List.mem_append.1 h with h | h
    · exact G.nu a h
    · rw [List.mem_singleton.1 h]; simp
  · rw [initial_append G.nonempty [[x]]]
    exact (show firstVal (g++[[x]])=firstVal g from by
      cases g with
      | nil => exact (G.nonempty rfl).elim
      | cons => rfl) ▸ G.firstCap

theorem good_nu (p : Grid) (pre : List O) (u v : O)
    (G : Good (p++[pre++[u]])) (N : NuRegularRows (p++[pre++[u,v]])) (nz : v ≠ 0) :
    Good (p++[pre++[u,v]]) := by
  have E : headVal (pre++[u])=headVal (pre++[u,v]) := by cases pre <;> rfl
  refine ⟨by simp,?_,?_,N,links_same_last p G.links E,?_⟩
  · intro a h
    rcases List.mem_append.1 h with h | h
    · exact G.rows a (List.mem_append_left _ h)
    · rw [List.mem_singleton.1 h]; simp
  · intro a h b hb
    rcases List.mem_append.1 h with h | h
    · exact G.pos a (List.mem_append_left _ h) b hb
    · have R : a=(pre++[u])++[v] := by simpa using List.mem_singleton.1 h
      rw [R] at hb
      rcases List.mem_append.1 hb with M | M
      · exact G.pos _ (by simp) _ M
      · rw [List.mem_singleton.1 M]; exact nz
  · have I : (initialSegment (p++[pre++[u]])).1=(initialSegment (p++[pre++[u,v]])).1 := by
      simp only [initialSegment,same_head_first p E]
    rw [← I,← same_head_first p E]
    exact G.firstCap

theorem wide_tail_vacuous (p : Grid) (pre : List O) (u v z : O) :
    ∀ a, (p++[pre++[u,v]]).getLast?=some [a] → z ≤ tEnd a := by
  intro a h
  have F : pre++[u,v]=[a] := by simpa [List.getLast?_append] using h
  have L := congrArg List.length F
  simp at L

theorem singleton_tail_bound (p : Grid) (u z : O) (B : z ≤ tEnd u) :
    ∀ a, (p++[[u]]).getLast?=some [a] → z ≤ tEnd a := by
  intro a h
  have E : u=a := by simpa [List.getLast?_append] using h
  exact E ▸ B
end
end LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
#print axioms chain_links
#print axioms good_regular
#print axioms good_kappa
#print axioms good_nu
