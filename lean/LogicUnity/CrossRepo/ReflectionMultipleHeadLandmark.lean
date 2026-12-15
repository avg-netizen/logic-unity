import LogicUnity.CrossRepo.ReflectionCountableNativeMotion

/-! The first two-head roof is an elementary landmark, so the
critical head of the first nonterminal row is strictly later. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.MultipleHeadLandmark

open Ordinal Order FirstOrder FirstOrder.Language DiagramLanguage ReflectionPinnedType
open WaveBoundary CountableNativeCuts
abbrev O := Ordinal.{0}

def multipleRoof : Unary :=
  (BoundedFormula.rel (Symbol.row 3 2) ![.var (.inr 1),.var (.inr 2),.var (.inr 0)] ⊓
      BoundedFormula.rel (Symbol.row 3 2) ![.var (.inr 3),.var (.inr 4),.var (.inr 0)] ⊓
      BoundedFormula.rel Symbol.lt ![.var (.inr 1),.var (.inr 3)] :
        language.BoundedFormula Empty 5).ex.ex.ex.ex

def earlier (p : Unary) : Unary :=
  ((BoundedFormula.rel Symbol.lt ![.var (.inr 1),.var (.inr 0)]) ⊓ p.liftAt 1 0).ex

def firstMultiple : Unary := multipleRoof ⊓ (earlier multipleRoof).not

theorem earlier_realize {X : Type*} [LT X] (R : List X → ℕ → Prop) (p : Unary) (x : X) :
    letI := structureOf R
    Holds (earlier p) Empty.elim x ↔ ∃ y, y<x ∧ Holds p Empty.elim y := by
  letI := structureOf R
  unfold earlier Holds
  rw [BoundedFormula.realize_ex]
  apply exists_congr
  intro y
  rw [BoundedFormula.realize_inf,BoundedFormula.realize_liftAt_one (by decide : 0≤1)]
  rfl

theorem multiple_realize {c : O} {high : Bool} (z : Point c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high)) multipleRoof Empty.elim z ↔
      ∃ a x b y : Point c, (view Fact c high [a,x,z] 2 ∧ view Fact c high [b,y,z] 2) ∧ a<b := by
  letI := structureOf (view Fact c high)
  unfold multipleRoof Holds
  simp only [BoundedFormula.realize_ex,BoundedFormula.realize_inf]
  constructor
  · rintro ⟨a,x,b,y,p⟩; exact ⟨a,x,b,y,p⟩
  · rintro ⟨a,x,b,y,p⟩; exact ⟨a,x,b,y,p⟩

private theorem visible {c a x z : O} {high : Bool} (zc : z<c) (f : Fact [a,x,z] 2) :
    ∃ (A X : Point c), A.val=a ∧ X.val=x ∧
      view Fact c high [A,X,⟨z,zc.le⟩] 2 := by
  have inc := (fact_shape f).1.1
  have az := (List.pairwise_cons.mp inc).1 z (by simp)
  have xz := (List.pairwise_cons.mp inc.of_cons).1 z (by simp)
  refine ⟨⟨a,(az.trans zc).le⟩,⟨x,(xz.trans zc).le⟩,rfl,rfl,f,Or.inl ?_⟩
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl
  exacts [az.trans zc,xz.trans zc,zc]

theorem multiple_view {c : O} (high : Bool) (z : Point c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high)) multipleRoof Empty.elim z ↔
      z.val<c ∧ MultipleHeads z.val := by
  rw [multiple_realize]
  constructor
  · rintro ⟨a,x,b,y,⟨p,q⟩,ab⟩
    have zc : z.val<c := by rcases p.2 with h|h; exact h _ (by simp); omega
    exact ⟨zc,a.val,x.val,b.val,y.val,ne_of_lt (show a.val<b.val from ab),p.1,q.1⟩
  · rintro ⟨zc,a,x,b,y,ab,p,q⟩
    obtain ⟨A,X,eqA,eqX,P⟩ := visible (high:=high) zc p
    obtain ⟨B,Y,eqB,eqY,Q⟩ := visible (high:=high) zc q
    rcases lt_or_gt_of_ne ab with lo|hi
    · exact ⟨A,X,B,Y,⟨P,Q⟩,show A.val<B.val from eqA.trans_lt (lo.trans_eq eqB.symm)⟩
    · exact ⟨B,Y,A,X,⟨Q,P⟩,show B.val<A.val from eqB.trans_lt (hi.trans_eq eqA.symm)⟩

theorem first_view {c γ : O} {high : Bool} (gc : γ<c) (yes : MultipleHeads γ)
    (no : ∀ z<γ, ¬MultipleHeads z) (x : Point c) :
    @Holds language Empty (Point c) (structureOf (view Fact c high)) firstMultiple Empty.elim x ↔
      x.val=γ := by
  letI := structureOf (view Fact c high)
  unfold firstMultiple Holds
  rw [BoundedFormula.realize_inf,BoundedFormula.realize_not]
  change (Holds multipleRoof Empty.elim x ∧ ¬ Holds (earlier multipleRoof) Empty.elim x) ↔ _
  rw [earlier_realize (view Fact c high),multiple_view]
  constructor
  · rintro ⟨⟨xc,p⟩,h⟩
    rcases lt_trichotomy x.val γ with lt|eq|gt
    · exact (no _ lt p).elim
    · exact eq
    · exact (h ⟨⟨γ,gc.le⟩,gt,(multiple_view high _).mpr ⟨gc,yes⟩⟩).elim
  · intro eq
    refine ⟨⟨eq.trans_lt gc,eq.symm ▸ yes⟩,?_⟩
    rintro ⟨y,yx,p⟩
    exact no y.val ((show y.val<x.val from yx).trans_eq eq) ((multiple_view high y).mp p).2

theorem sentence_view {c : O} (high : Bool) :
    @Sentence.Realize language (Point c) (structureOf (view Fact c high)) (multipleRoof.ex) ↔
      ∃ z<c, MultipleHeads z := by
  letI : language.Structure (Point c) := structureOf (view Fact c high)
  unfold Sentence.Realize Formula.Realize
  rw [BoundedFormula.realize_ex]
  have h (z : Point c) : multipleRoof.Realize default (Fin.snoc default z) ↔
      z.val<c ∧ MultipleHeads z.val := by
    have eq : Fin.snoc (default : Fin 0 → Point c) z=fun _ => z := by
      funext i
      exact Fin.lastCases (Fin.snoc_last _ _) (fun k => Fin.elim0 k) i
    rw [eq]
    exact multiple_view high z
  constructor
  · rintro ⟨z,p⟩; exact ⟨z.val,(h z).mp p⟩
  · rintro ⟨z,zc,p⟩; exact ⟨⟨z,zc.le⟩,(h ⟨z,zc.le⟩).mpr ⟨zc,p⟩⟩

theorem source_after_first {e c γ : O} {high : Bool} (gc : γ<c) (yes : MultipleHeads γ)
    (no : ∀ z<γ, ¬MultipleHeads z) (g : Map Fact e c high) : γ<e := by
  by_contra! le
  have transfer := @ElementaryEmbedding.map_sentence language (Point e) (Point c)
    (structureOf (view Fact e high)) (structureOf (view Fact c high)) g multipleRoof.ex
  obtain ⟨z,ze,mz⟩ := (sentence_view high).mp
    (transfer.mpr ((sentence_view high).mpr ⟨γ,gc,yes⟩))
  exact no z (ze.trans_le le) mz

theorem fixes_first {e c γ : O} {high : Bool} (gc : γ<c) (yes : MultipleHeads γ)
    (no : ∀ z<γ, ¬MultipleHeads z) (g : Map Fact e c high) :
    (g.fn ⟨γ,(source_after_first gc yes no g).le⟩).val=γ := by
  have ge := source_after_first gc yes no g
  exact fixed_of_unique_test g ge.le firstMultiple ((first_view ge yes no _).mpr rfl)
    (fun x p => (first_view gc yes no x).mp p)

/-- No nonterminal native row starts as early as the first roof
with two heads. It cannot start earlier by the earlier-head lemma,
nor there because that landmark is fixed. -/
theorem first_move_strictly_after_conflict {a c γ : O} {xs : List O} {l : ℕ}
    (yes : MultipleHeads γ) (no : ∀ z<γ, ¬MultipleHeads z)
    (fact : Fact xs l) (head : xs.head?=some a) (last : xs.getLast?=some c)
    (wide : l+1<xs.length) : γ<a := by
  obtain ⟨ap,ac,co⟩ := nonterminal_head_cofinal fact head last wide
  obtain ⟨u,x,_,ux,xa,f⟩ := co 0 ap
  obtain ⟨v,y,uv,_,_,g⟩ := co u (ux.trans xa)
  have not_lt : ¬ a<γ := fun ag => no a ag ⟨u,x,v,y,ne_of_lt uv,f,g⟩
  rcases lt_or_eq_of_le (le_of_not_gt not_lt) with lt|eq
  · exact lt
  · subst γ
    obtain ⟨b,bl,_,ab,bc,_,_⟩ := nonterminal_first_slots fact head last wide
    obtain ⟨_,_,a',e,ha,hs,ec,j,pins⟩ := (fact_iff_candidate last).mp fact
    have ea : a'=a := Option.some.inj (ha.symm.trans head)
    subst a'
    have fixed := fixes_first ac yes no j
    have ze : xs[0]?=some a := by rwa [←List.head?_eq_getElem?]
    have hit := pins.row 0 ⟨a,(source_after_first ac yes no j).le⟩ b ze
      (by simpa only [Nat.zero_add] using bl)
    exact ((ne_of_lt ab) (fixed.symm.trans hit)).elim

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.MultipleHeadLandmark

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.MultipleHeadLandmark.fixes_first

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.MultipleHeadLandmark.first_move_strictly_after_conflict
