import LogicUnity.CrossRepo.DotRecoverFullTwoType

namespace LogicUnity.CrossRepo.DotRecoverFullWindowTypes
open Function DotRecoverFullGapMove DotRecoverFullCutBoundary
variable {n m : ℕ}

/-- Coordinates in independent ordered rational windows. A tuple
is increasing within every window; coordinates in other windows
need not be compared as rationals. This is the residual structure
after earlier common support values have been fixed as anchors. -/
def Valid (w : Fin n → ℕ) (a : Fin n → ℚ) : Prop :=
  ∀ i j,i < j → w i=w j → a i < a j

def move (w : Fin n → ℕ) (f : ℕ → ℚ → ℚ) (a : Fin n → ℚ) : Fin n → ℚ :=
  fun i=>f (w i) (a i)

theorem valid_move {w : Fin n → ℕ} {f : ℕ → ℚ → ℚ} {a : Fin n → ℚ}
    (A : Valid w a) (F : ∀ j,StrictMono (f j)) : Valid w (move w f a) := by
  intro i j I E
  unfold move
  rw [←E]
  exact F _ (A i j I E)

theorem valid_tuple_at (w : Fin n → ℕ) (p : Fin n) (r : ℚ) :
    ∃ a : Fin n → ℚ,Valid w a ∧ a p=r :=
  let ⟨a,A,E⟩ := DotRecoverFullTwoType.Cross.tuple_at p r
  ⟨a,fun _ _ H _=>A H,E⟩

def anchors (w : Fin m → ℕ) (b : Fin m → ℚ) (k : ℕ) : Finset ℚ :=
  (Finset.univ.filter (fun i=>w i=k)).image b

/-- Cross-type comparison after any finite set of common anchors
has split the line into independent open intervals. -/
structure Cross (n m : ℕ) where
  wa : Fin n → ℕ
  wb : Fin m → ℕ
  p : Fin n
  q : Fin m
  rel : (Fin n → ℚ) → (Fin m → ℚ) → Prop
  left : ∀ {a a' b}, Valid wa a → Valid wa a' → Valid wb b → a p < a' p → rel a' b → rel a b
  right : ∀ {a b b'}, Valid wa a → Valid wb b → Valid wb b' → b q < b' q → rel a b → rel a b'
  equiv : ∀ {a b} (f : ℕ → ℚ → ℚ), Valid wa a → Valid wb b →
    (∀ j,StrictMono (f j)) → (rel a b ↔ rel (move wa f a) (move wb f b))

namespace Cross
variable (G : Cross n m)

def fiber (b : Fin m → ℚ) (r : ℚ) : Prop :=
  ∀ a : Fin n → ℚ,Valid G.wa a → a G.p=r → G.rel a b

theorem fiber_down {b : Fin m → ℚ} (B : Valid G.wb b) {r s : ℚ}
    (L : r≤s) (H : G.fiber b s) : G.fiber b r := by
  rcases L.eq_or_lt with rfl|L
  · exact H
  · intro a A E
    obtain ⟨a',A',E'⟩ := valid_tuple_at G.wa G.p s
    exact G.left A A' B (by rw [E,E'];exact L) (H a' A' E')

private theorem fiber_gap_forward {b : Fin m → ℚ} (B : Valid G.wb b) {r s : ℚ}
    (H : ∀ x∈anchors G.wb b (G.wa G.p),x < min s r ∨ max s r < x)
    (R : G.fiber b r) : G.fiber b s := by
  intro a A S
  obtain ⟨f,F,V,Fix⟩ := gap_move (anchors G.wb b (G.wa G.p)) s r H
  let g (k : ℕ) : ℚ → ℚ := if k=G.wa G.p then f else id
  have Gm (k : ℕ) : StrictMono (g k) := by unfold g;split <;> first | exact F | exact strictMono_id
  have E : move G.wb g b=b := by
    funext i
    unfold move g
    split
    · rename_i K
      exact Fix (b i) (Finset.mem_image.mpr ⟨i,Finset.mem_filter.mpr ⟨Finset.mem_univ _,K⟩,rfl⟩)
    · rfl
  apply (G.equiv g A B Gm).mpr
  rw [E]
  apply R (move G.wa g a) (valid_move A Gm)
  simpa only [move,g,if_pos rfl,S] using V

theorem fiber_gap {b : Fin m → ℚ} (B : Valid G.wb b) {r s : ℚ}
    (H : ∀ x∈anchors G.wb b (G.wa G.p),x < min r s ∨ max r s < x) :
    G.fiber b r ↔ G.fiber b s := by
  exact ⟨G.fiber_gap_forward B (by intro x M;rw [min_comm,max_comm];exact H x M),
    G.fiber_gap_forward B H⟩

theorem fixed_boundary {b : Fin m → ℚ} (B : Valid G.wb b)
    (Low : ∃ a,Valid G.wa a ∧ G.rel a b) (High : ∃ a,Valid G.wa a ∧ ¬G.rel a b) :
    ∃ j : Fin m,G.wb j=G.wa G.p ∧ ∀ a : Fin n → ℚ,Valid G.wa a →
      (a G.p < b j → G.rel a b) ∧ (b j < a G.p → ¬G.rel a b) := by
  obtain ⟨a,A,L⟩ := Low
  obtain ⟨a',A',R⟩ := High
  have S : ∃ r,G.fiber b r := by
    refine ⟨a G.p-1,fun x X E=>?_⟩
    exact G.left X A B (by rw [E];linarith) L
  have T : ∃ r,¬G.fiber b r := ⟨a' G.p,fun K=>R (K a' A' rfl)⟩
  obtain ⟨c,C,D,U⟩ := boundary (anchors G.wb b (G.wa G.p)) (fun _ _ L=>G.fiber_down B L)
    (fun _ _ L=>G.fiber_gap B L) S T
  obtain ⟨j,J,rfl⟩ := Finset.mem_image.mp C
  refine ⟨j,(Finset.mem_filter.mp J).2,fun x X=>⟨fun H=>D _ H x X rfl,?_⟩⟩
  intro H E
  have P : G.fiber b ((b j+x G.p)/2) := by
    intro y Y Eq
    exact G.left Y X B (by rw [Eq];linarith) E
  exact (U _ (by linarith)) P

private theorem map_eq {l r : List ℚ} {f : ℚ → ℚ}
    (H : List.Forall₂ (fun x y=>f x=y) l r) : l.map f=r := by
  induction H with
  | nil => rfl
  | cons h _ IH=>simp [h,IH]

/-- Reindex each window independently to send one valid tuple
to any other valid tuple on the same window type. -/
theorem tuple_reindex (w : Fin m → ℕ) {b b' : Fin m → ℚ} (B : Valid w b) (B' : Valid w b') :
    ∃ f : ℕ → ℚ → ℚ,(∀ k,StrictMono (f k)) ∧ (∀ k,Function.Surjective (f k)) ∧ move w f b=b' := by
  classical
  have Each (k : ℕ) : ∃ f : ℚ → ℚ,StrictMono f ∧ Function.Surjective f ∧
      ∀ i,w i=k → f (b i)=b' i := by
    let l := (List.finRange m).filter (fun i=>w i=k)
    have Ord₀ : List.Pairwise (·<·) (List.finRange m) := by
      rw [List.pairwise_iff_getElem];intro i j I J H;simpa using H
    have Ord : List.Pairwise (·<·) l := Ord₀.filter _
    have W (i : Fin l.length) : w l[i]=k := by
      have K := List.getElem_mem i.prop
      exact of_decide_eq_true (List.mem_filter.mp K).2
    have ListOrd {a : Fin m → ℚ} (A : Valid w a) : List.Pairwise (·<·) (l.map a) := by
      rw [List.pairwise_map,List.pairwise_iff_getElem]
      intro i j I J H
      exact A _ _ (List.pairwise_iff_getElem.mp Ord _ _ I J H) ((W ⟨i,I⟩).trans (W ⟨j,J⟩).symm)
    obtain ⟨g,G,S,E⟩ := finite_reindex (ListOrd B) (ListOrd B') (by simp)
    have Map := map_eq E
    refine ⟨g,G,S,fun i I=>?_⟩
    have M : i∈l := List.mem_filter.mpr ⟨by simp,by simp [I]⟩
    obtain ⟨j,J,K⟩ := List.getElem_of_mem M
    have T := congrArg (fun l : List ℚ=>l[j]?) Map
    rw [List.getElem?_eq_getElem (by simp [J]),List.getElem?_eq_getElem (by simp [J])] at T
    simp only [List.getElem_map] at T
    exact Option.some.inj (by simpa [K] using T)
  choose f F S E using Each
  exact ⟨f,F,S,funext fun i=>E (w i) i rfl⟩

theorem preimage_tuple (w : Fin n → ℕ) {a : Fin n → ℚ} (A : Valid w a)
    {f : ℕ → ℚ → ℚ} (F : ∀ k,StrictMono (f k)) (S : ∀ k,Function.Surjective (f k)) :
    ∃ x : Fin n → ℚ,Valid w x∧move w f x=a := by
  choose x E using fun i=>S (w i) (a i)
  refine ⟨x,?_,funext E⟩
  intro i j I H
  apply (F (w i)).lt_iff_lt.mp
  have R : f (w i) (x j)=a j := by rw [H];exact E j
  rw [E i,R]
  exact A i j I H

theorem boundary_uniform {b : Fin m → ℚ} (B : Valid G.wb b) {j : Fin m}
    (H : ∀ a : Fin n → ℚ,Valid G.wa a →
      (a G.p < b j → G.rel a b) ∧ (b j < a G.p → ¬G.rel a b))
    (W : G.wb j=G.wa G.p) :
    ∀ b' : Fin m → ℚ,Valid G.wb b' → ∀ a' : Fin n → ℚ,Valid G.wa a' →
      (a' G.p < b' j → G.rel a' b') ∧ (b' j < a' G.p → ¬G.rel a' b') := by
  intro b' B' a' A'
  obtain ⟨f,F,S,E⟩ := tuple_reindex G.wb B B'
  obtain ⟨a,A,T⟩ := preimage_tuple G.wa A' F S
  have Comp := G.equiv f A B F
  rw [T,E] at Comp
  have N : f (G.wa G.p) (a G.p)=a' G.p := congrFun T G.p
  have M : f (G.wb j) (b j)=b' j := congrFun E j
  rw [W] at M
  constructor
  · intro L
    apply Comp.mp
    exact (H a A).1 ((F _).lt_iff_lt.mp (by rw [N,M];exact L))
  · intro L X
    apply (H a A).2 _ (Comp.mpr X)
    exact (F _).lt_iff_lt.mp (by rw [N,M];exact L)

theorem boundary_primary {j : Fin m}
    (H : ∀ b : Fin m → ℚ,Valid G.wb b → ∀ a : Fin n → ℚ,Valid G.wa a →
      (a G.p < b j → G.rel a b) ∧ (b j < a G.p → ¬G.rel a b)) : j=G.q := by
  by_contra N
  let b (i : Fin m) : ℚ := 3*(i.val:ℚ)+(if i=j then 1 else 0)
  let b' (i : Fin m) : ℚ := 3*(i.val:ℚ)+(if i=G.q then 1 else 0)
  have B : Valid G.wb b := by
    intro i k K _
    have T : (i.val:ℚ)+1≤k.val := by exact_mod_cast Nat.succ_le_of_lt K
    unfold b;split <;> split <;> linarith
  have B' : Valid G.wb b' := by
    intro i k K _
    have T : (i.val:ℚ)+1≤k.val := by exact_mod_cast Nat.succ_le_of_lt K
    unfold b';split <;> split <;> linarith
  have L : b G.q < b' G.q := by simp [b,b',Ne.symm N]
  have R : b' j < b j := by simp [b,b',N]
  obtain ⟨a,A,E⟩ := valid_tuple_at G.wa G.p ((b j+b' j)/2)
  have Rel := (H b B a A).1 (by rw [E];linarith)
  have Not := (H b' B' a A).2 (by rw [E];linarith)
  exact Not (G.right A B B' L Rel)

/-- The anchored two-type classifier. Types with primary fields
in different windows cannot interweave except as a constant block
order; in the nonconstant case the primary windows agree, and
distinct values decide the comparison. -/
theorem two_window_trichotomy :
    (∀ a b,Valid G.wa a → Valid G.wb b → G.rel a b) ∨
    (∀ a b,Valid G.wa a → Valid G.wb b → ¬G.rel a b) ∨
    (G.wb G.q=G.wa G.p ∧ ∀ a b,Valid G.wa a → Valid G.wb b →
      (a G.p < b G.q → G.rel a b) ∧ (b G.q < a G.p → ¬G.rel a b)) := by
  classical
  let b (i : Fin m) : ℚ := i.val
  have B : Valid G.wb b := by intro i j L _;change (i.val:ℚ)<(j.val:ℚ);exact_mod_cast L
  by_cases Low : ∃ a,Valid G.wa a∧G.rel a b
  · by_cases High : ∃ a,Valid G.wa a∧¬G.rel a b
    · obtain ⟨j,J,H⟩ := fixed_boundary G B Low High
      have W := boundary_uniform G B H J
      have E := boundary_primary G W
      subst j
      exact Or.inr (Or.inr ⟨J,fun a b A B=>W b B a A⟩)
    · left
      intro a' b' A' B'
      obtain ⟨f,F,S,E⟩ := tuple_reindex G.wb B B'
      obtain ⟨a,A,T⟩ := preimage_tuple G.wa A' F S
      have Rel : G.rel a b := by by_contra N;exact High ⟨a,A,N⟩
      have H := (G.equiv f A B F).mp Rel
      simpa only [T,E] using H
  · right;left
    intro a' b' A' B' H
    obtain ⟨f,F,S,E⟩ := tuple_reindex G.wb B B'
    obtain ⟨a,A,T⟩ := preimage_tuple G.wa A' F S
    have Rel := (G.equiv f A B F).mpr (by simpa only [T,E] using H)
    exact Low ⟨a,A,Rel⟩

#print axioms fixed_boundary
#print axioms tuple_reindex
#print axioms boundary_primary
#print axioms two_window_trichotomy
end Cross
end LogicUnity.CrossRepo.DotRecoverFullWindowTypes
