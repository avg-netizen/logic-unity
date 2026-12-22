import LogicUnity.CrossRepo.DotJointPinsReachLimitCatalog

namespace LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorCatalog
open JointPins JointPinsClosure JointPinsCoreLocation SubtleOmega
open DotJointPinsReachLimitAncestralCase DotJointPinsReachLimitCatalog
universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {d j a : Ω} {F : Finset Ω}

def LeastUnmarkedAncestor (d j : Ω) (r : RowData Ω) (a : Ω) :=
  OriginOrSelf d j a ∧ ¬Marked (Response r.1 r.2.1 r.2.2 E E) (r.2.2 r.1) a a ∧
  ∀ b < a, OriginOrSelf d j b → Marked (Response r.1 r.2.1 r.2.2 E E) (r.2.2 r.1) b b

theorem response_prefix_iff {n : ℕ} {x y u v : ℕ → Ω} {f : Ω → Ω}
    (H : ∀ i ≤ n, x i = u i ∧ y i = v i) :
    Response n x y E E F f ↔ Response n u v E E F f := by
  have move {x y u v : ℕ → Ω} (H : ∀ i ≤ n, x i = u i ∧ y i = v i)
      (P : Response n x y E E F f) : Response n u v E E F f :=
    ⟨P.mono,fun _ m q => P.fix _ m (q.trans_eq (H _ (Nat.zero_le _)).1.symm),
      fun i s m => by rw [← (H _ s).2,← (H _ s).1]; exact P.pin _ s (by rwa [(H _ s).2]),
      fun _ m => (P.bound _ m).trans_eq (H _ le_rfl).1,P.keep⟩
  exact ⟨move H,move (fun i s => ⟨(H _ s).1.symm,(H _ s).2.symm⟩)⟩

theorem marked_prefix_iff {n : ℕ} {x y u v : ℕ → Ω}
    (H : ∀ i ≤ n, x i = u i ∧ y i = v i) :
    Marked (Response n x y E E) (y n) a a ↔ Marked (Response n u v E E) (v n) a a := by
  have move {x y u v : ℕ → Ω} (H : ∀ i ≤ n, x i = u i ∧ y i = v i)
      (P : Marked (Response n x y E E) (y n) a a) : Marked (Response n u v E E) (v n) a a := by
    obtain ⟨S,L,T⟩ := P
    exact ⟨S,fun _ m => (L _ m).trans_eq (H _ le_rfl).2,
      fun _ _ W I => T _ _ ((response_prefix_iff H).mpr W) I⟩
  exact ⟨move H,move (fun i s => ⟨(H _ s).1.symm,(H _ s).2.symm⟩)⟩

theorem least_unmarked_prefix_iff {r q : RowData Ω} (H : PrefixEq r q) :
    LeastUnmarkedAncestor d j r a ↔ LeastUnmarkedAncestor d j q a := by
  rcases r with ⟨n,x,y⟩
  rcases q with ⟨m,u,v⟩
  obtain ⟨rfl,H⟩ := H
  constructor <;> rintro ⟨A,B,C⟩
  · exact ⟨A,fun W => B ((marked_prefix_iff H).mpr W),
      fun b h Z => (marked_prefix_iff H).mp (C b h Z)⟩
  exact ⟨A,fun W => B ((marked_prefix_iff H).mp W),
    fun b h Z => (marked_prefix_iff H).mpr (C b h Z)⟩

theorem least_unmarked_unique {a b : Ω} {r : RowData Ω}
    (A : LeastUnmarkedAncestor d j r a) (B : LeastUnmarkedAncestor d j r b) : a = b := by
  rcases lt_trichotomy a b with h|h|h
  · exact (A.2.1 (B.2.2 _ h A.1)).elim
  · exact h
  exact (B.2.1 (A.2.2 _ h B.1)).elim

/-- Include all least unmarked origins that can matter on a given
finite support. The enlargement adds only actual ancestors, even
when the total ancestry is unbounded or infinite. -/
theorem finite_ancestor_packet (F : Finset Ω) (d j : Ω) :
    ∃ G : Finset Ω, F ⊆ G ∧ (∀ a ∈ G, a ∈ F ∨ OriginOrSelf d j a) ∧
      ∀ n (x y : ℕ → Ω), E n x y → (∀ i ≤ n, x i ∈ F ∧ y i ∈ F) →
        ∀ a, LeastUnmarkedAncestor d j (n,x,y) a → a ∈ G := by
  classical
  obtain ⟨S,Cat⟩ := finite_prefix_catalog F
  let A : RowData Ω → Finset Ω := fun r =>
    if h : ∃ a, LeastUnmarkedAncestor d j r a then {h.choose} else ∅
  refine ⟨F ∪ S.biUnion A,Finset.subset_union_left,?_,?_⟩
  · intro z Z
    rcases Finset.mem_union.mp Z with h|h
    · exact .inl h
    obtain ⟨r,_,R⟩ := Finset.mem_biUnion.mp h
    by_cases h : ∃ a, LeastUnmarkedAncestor d j r a
    · have E : z = h.choose := by simpa only [A,dif_pos h,Finset.mem_singleton] using R
      exact .inr (E.symm ▸ h.choose_spec.1)
    simp [A,h] at R
  intro n x y e On a T
  obtain ⟨r,R,H⟩ := Cat _ _ _ e On
  have T' := (least_unmarked_prefix_iff H).mp T
  have X : ∃ a, LeastUnmarkedAncestor d j r a := ⟨a,T'⟩
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
    ⟨r,R,by simp only [A,dif_pos X,Finset.mem_singleton]; exact least_unmarked_unique T' X.choose_spec⟩)

#print axioms least_unmarked_prefix_iff
#print axioms finite_ancestor_packet
end LogicUnity.CrossRepo.DotJointPinsReachLimitAncestorCatalog
