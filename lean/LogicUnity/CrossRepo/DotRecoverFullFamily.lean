import LogicUnity.CrossRepo.DotRecoverFullWindowTypes
import LogicUnity.CrossRepo.DotRecoverFullBlocksGeneral
import LogicUnity.CrossRepo.DotRecoverFullPriorityLex

namespace LogicUnity.CrossRepo.DotRecoverFullFamily
open Function DotRecoverFullWindowTypes DotRecoverFullBlocksGeneral
open DotRecoverFullPriority

variable {ι : Type}

abbrev Tuple {n : ℕ} (w : Fin n→ℕ) := {a : Fin n→ℚ // Valid w a}

theorem tuple_inhabited {n : ℕ} (w : Fin n→ℕ) : Nonempty (Tuple w) :=
  ⟨⟨fun i=>i.val,by intro i j H _;change (i.val:ℚ)<(j.val:ℚ);exact_mod_cast H⟩⟩

/-- An order on a finite collection of rational support-orbit
types, with invariant sign under independent window embeddings.
The within-type priority lists are complete and contain no repeats. -/
structure Family (ι : Type) where
  n : ι→ℕ
  w : ∀ i,Fin (n i)→ℕ
  priority : ∀ i,List (Fin (n i))
  all : ∀ i j,j∈priority i
  nodup : ∀ i,(priority i).Nodup
  lt : (Σ i,Tuple (w i))→(Σ i,Tuple (w i))→Prop
  irrefl : ∀ x,¬lt x x
  trans : ∀ {x y z},lt x y→lt y z→lt x z
  total : ∀ {x y},x≠y→lt x y∨lt y x
  within : ∀ i (a b : Tuple (w i)),lt ⟨i,a⟩ ⟨i,b⟩ ↔
    lexG ((priority i).map a.val) ((priority i).map b.val)
  equiv : ∀ {i j} (a : Tuple (w i)) (b : Tuple (w j))
    (f : ℕ→ℚ→ℚ) (F : ∀ k,StrictMono (f k)),
    lt ⟨i,a⟩ ⟨j,b⟩ ↔
      lt ⟨i,⟨move (w i) f a.val,valid_move a.prop F⟩⟩
        ⟨j,⟨move (w j) f b.val,valid_move b.prop F⟩⟩

namespace Family
variable (S : Family ι)

abbrev T (i : ι) := Tuple (S.w i)

def system : System S.T where
  inhabit i := tuple_inhabited (S.w i)
  lt := S.lt
  irrefl := S.irrefl
  trans := S.trans
  total := S.total

theorem active {i : ι} {p : Fin (S.n i)} {l : List (Fin (S.n i))}
    (P : S.priority i=p::l) (a b : S.T i) (H : a.val p<b.val p) :
    S.lt ⟨i,a⟩ ⟨i,b⟩ := by
  apply (S.within i a b).mpr
  rw [P]
  exact Or.inl H

theorem singleton {i : ι} (P : S.priority i=[]) (a b : S.T i) : a=b := by
  apply Subtype.ext
  funext j
  have H := S.all i j
  rw [P] at H
  exact False.elim (List.not_mem_nil H)

theorem reverse {i j : ι} (N : i≠j) (a : S.T i) (b : S.T j)
    (H : ¬S.lt ⟨i,a⟩ ⟨j,b⟩) : S.lt ⟨j,b⟩ ⟨i,a⟩ :=
  (S.total (fun E=>N (congrArg Sigma.fst E))).resolve_left H

theorem asymm {x y : Σ i,S.T i} (H : S.lt x y) : ¬S.lt y x :=
  fun K=>S.irrefl _ (S.trans H K)

/-- Active types have cofinal points both above and below any
given primary value. -/
theorem key_onto (i : ι) (p : Fin (S.n i)) (r : ℚ) :
    ∃ a : S.T i,a.val p=r := by
  obtain ⟨a,A,E⟩:=valid_tuple_at (S.w i) p r
  exact ⟨⟨a,A⟩,E⟩

/-- Every active pair fits the exact two-window classifier. If
the type indices differ, the right-hand inequality is genuinely
the opposite comparison, not just a negative fact. -/
theorem pair {i j : ι} (N : i≠j)
    {p : Fin (S.n i)} {q : Fin (S.n j)}
    {lp : List (Fin (S.n i))} {lq : List (Fin (S.n j))}
    (P : S.priority i=p::lp) (Q : S.priority j=q::lq) :
    S.system.Before i j ∨ S.system.Before j i ∨
    (S.w i p=S.w j q ∧ ∀ a : S.T i,∀ b : S.T j,
      (a.val p<b.val q→S.lt ⟨i,a⟩ ⟨j,b⟩) ∧
      (b.val q<a.val p→S.lt ⟨j,b⟩ ⟨i,a⟩)) := by
  let G : Cross (S.n i) (S.n j) :=
    { wa := S.w i, wb := S.w j, p := p, q := q,
      rel := fun a b => ∃ (A : Valid (S.w i) a) (B : Valid (S.w j) b),
        S.lt ⟨i,⟨a,A⟩⟩ ⟨j,⟨b,B⟩⟩,
      left := by
        intro a a' b A A' B L H
        obtain ⟨_,_,K⟩:=H
        exact ⟨A,B,S.trans (S.active P ⟨a,A⟩ ⟨a',A'⟩ L) K⟩,
      right := by
        intro a b b' A B B' L H
        obtain ⟨_,_,K⟩:=H
        exact ⟨A,B',S.trans K (S.active Q ⟨b,B⟩ ⟨b',B'⟩ L)⟩,
      equiv := by
        intro a b f A B F
        constructor
        · rintro ⟨_,_,K⟩
          exact ⟨valid_move A F,valid_move B F,(S.equiv ⟨a,A⟩ ⟨b,B⟩ f F).mp K⟩
        · rintro ⟨_,_,K⟩
          exact ⟨A,B,(S.equiv ⟨a,A⟩ ⟨b,B⟩ f F).mpr K⟩ }
  rcases G.two_window_trichotomy with H|H|⟨E,H⟩
  · left
    intro a b
    obtain ⟨_,_,K⟩:=H _ _ a.prop b.prop
    exact K
  · right;left
    intro b a
    exact S.reverse N a b (fun K=>H _ _ a.prop b.prop ⟨a.prop,b.prop,K⟩)
  · right;right
    refine ⟨E.symm,fun a b=>⟨?_,?_⟩⟩
    · intro L
      obtain ⟨_,_,K⟩:=(H _ _ a.prop b.prop).1 L
      exact K
    · intro L
      exact S.reverse N _ _ (fun K=>(H _ _ a.prop b.prop).2 L ⟨a.prop,b.prop,K⟩)

theorem inter_of_primary {i j : ι} (p : Fin (S.n i)) (q : Fin (S.n j))
    (H : ∀ a : S.T i,∀ b : S.T j,
      (a.val p<b.val q→S.lt ⟨i,a⟩ ⟨j,b⟩) ∧
      (b.val q<a.val p→S.lt ⟨j,b⟩ ⟨i,a⟩)) : S.system.Inter i j := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    obtain ⟨b,E⟩:=S.key_onto j q (a.val p+1)
    exact ⟨b,S.asymm ((H a b).1 (by rw [E];linarith))⟩
  · intro b
    obtain ⟨a,E⟩:=S.key_onto i p (b.val q+1)
    exact ⟨a,S.asymm ((H a b).2 (by rw [E];linarith))⟩
  · intro a
    obtain ⟨b,E⟩:=S.key_onto j q (a.val p-1)
    exact ⟨b,S.asymm ((H a b).2 (by rw [E];linarith))⟩
  · intro b
    obtain ⟨a,E⟩:=S.key_onto i p (b.val q-1)
    exact ⟨a,S.asymm ((H a b).1 (by rw [E];linarith))⟩

/-- A singleton type cannot interweave with a different type:
moving that type through the independent window group while
fixing the singleton leaves the comparison constant. -/
theorem singleton_separate {i j : ι} (N : i≠j) (P : S.priority i=[]) :
    S.system.Before i j∨S.system.Before j i := by
  obtain ⟨a⟩:=tuple_inhabited (S.w i)
  obtain ⟨b⟩:=tuple_inhabited (S.w j)
  have Same (a' : S.T i) (b' : S.T j) :
      S.lt ⟨i,a⟩ ⟨j,b⟩ ↔ S.lt ⟨i,a'⟩ ⟨j,b'⟩ := by
    obtain ⟨f,F,_,E⟩:=Cross.tuple_reindex (S.w j) b.prop b'.prop
    have A : (⟨move (S.w i) f a.val,valid_move a.prop F⟩ : S.T i)=a' :=
      S.singleton P _ _
    have B : (⟨move (S.w j) f b.val,valid_move b.prop F⟩ : S.T j)=b' := Subtype.ext E
    simpa only [A,B] using S.equiv a b f F
  by_cases L : S.lt ⟨i,a⟩ ⟨j,b⟩
  · exact Or.inl (fun a' b'=> (Same a' b').mp L)
  · exact Or.inr (fun b' a'=> S.reverse N _ _ (fun K=>L ((Same a' b').mpr K)))

theorem classify (i j : ι) :
    S.system.Before i j∨S.system.Before j i∨S.system.Inter i j := by
  classical
  rcases eq_or_ne i j with rfl|N
  · exact Or.inr (Or.inr (S.system.inter_refl _))
  cases P : S.priority i with
  | nil =>
    rcases S.singleton_separate N P with H|H
    · exact Or.inl H
    · exact Or.inr (Or.inl H)
  | cons p l =>
    cases Q : S.priority j with
    | nil =>
      rcases S.singleton_separate N.symm Q with H|H
      · exact Or.inr (Or.inl H)
      · exact Or.inl H
    | cons q k =>
      rcases S.pair N P Q with H|H|⟨_,H⟩
      · exact Or.inl H
      · exact Or.inr (Or.inl H)
      · exact Or.inr (Or.inr (S.inter_of_primary p q H))

/-- In an interwoven block, either all types are active with
the same primary window, or the block is a singleton type. -/
theorem inter_active {i j : ι} (H : S.system.Inter i j) (N : i≠j) :
    ∃ p lp q lq,S.priority i=p::lp ∧ S.priority j=q::lq ∧
      S.w i p=S.w j q ∧ ∀ a : S.T i,∀ b : S.T j,
        (a.val p<b.val q→S.lt ⟨i,a⟩ ⟨j,b⟩) ∧
        (b.val q<a.val p→S.lt ⟨j,b⟩ ⟨i,a⟩) := by
  cases P : S.priority i with
  | nil =>
    rcases S.singleton_separate N P with K|K
    · exact (S.system.before_not_inter K H).elim
    · exact (S.system.before_not_inter K (S.system.inter_symm H)).elim
  | cons p lp =>
    cases Q : S.priority j with
    | nil =>
      rcases S.singleton_separate N.symm Q with K|K
      · exact (S.system.before_not_inter K (S.system.inter_symm H)).elim
      · exact (S.system.before_not_inter K H).elim
    | cons q lq =>
      rcases S.pair N P Q with K|K|⟨E,K⟩
      · exact (S.system.before_not_inter K H).elim
      · exact (S.system.before_not_inter K (S.system.inter_symm H)).elim
      · exact ⟨p,lp,q,lq,rfl,rfl,E,K⟩

#print axioms pair
#print axioms singleton_separate
#print axioms classify
#print axioms inter_active
end Family
end LogicUnity.CrossRepo.DotRecoverFullFamily
