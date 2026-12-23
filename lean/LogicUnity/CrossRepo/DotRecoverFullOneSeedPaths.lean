import LogicUnity.CrossRepo.DotRecoverFullLargeSeed
import LogicUnity.CrossRepo.DotRecoverFullBoundedPaths
namespace LogicUnity.CrossRepo.DotRecoverFullOneSeedPaths
open Function DotRecoverFullOreAge DotRecoverFullThresholdMonoid DotRecoverFullGapQuotient
open DotRecoverFullLowerAction DotRecoverFullLimitSeed DotRecoverFullLargeSeed DotRecoverFullBoundedPaths
variable {K I : Type} {α β : Type*} [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
variable (S : ClosedAction K α) (T : ClosedAction K β)

/-- Each edge i→j requires b(x_i)≤a(x_j), where a and b
are compiler-code terms of the lower action. Parallel edges
represent simultaneous weak constraints. -/
structure Spec (K I : Type) where
  Edge : I→I→Type
  a : ∀ {i j},Edge i j→K
  b : ∀ {i j},Edge i j→K

variable (G : Spec K I)

/-- A forward lower action and its weak inverse both have
right adjoints, so their composite pull has a right adjoint
without any continuity hypothesis on the original action. -/
noncomputable def graph (S : ClosedAction K α) : Graph I (α:=α) where
  Edge := G.Edge
  map e := pull S.lower.act (G.a e) (G.b e)
  right e y := pre S.act (G.b e) (S.lower.act.act (G.a e) y)
  adjoint e x y := by
    rw [pull_iff]
    exact (lower_iff S.act (G.b e) x (S.lower.act.act (G.a e) y))

variable (one : K)
variable (IdS : S.act.act one=id) (IdT : T.act.act one=id)

/-- Lower image of an identity action is the identity. -/
theorem lower_id {S : ClosedAction K α} {one : K} (H : S.act.act one=id) (x : α) :
    lowerImage S.act one x=x := by
  apply le_antisymm
  · apply (lower_spec _ _ _ _).mpr
    intro y Y
    rw [H];exact Y
  · by_contra! N
    have E := (lower_spec S.act one x _).mp le_rfl _ N
    rw [H] at E
    exact lt_irrefl _ E

theorem pull_id {S : ClosedAction K α} {one : K} (H : S.act.act one=id) (x : α) :
    pull S.lower.act one one x=x := by
  apply le_antisymm
  · exact (pull_iff _ _ _ _ _).mpr le_rfl
  · have E := (pull_iff S.lower.act one one x _).mp le_rfl
    change lowerImage S.act one x≤lowerImage S.act one (pull S.lower.act one one x) at E
    rwa [lower_id H,lower_id H] at E

/-- Every finite path normalizes to one weak threshold pair,
with no dependence on which actual rank realizes the compiler
operations. -/
def normal {p j : I} : (graph G S).Path p j→K×K
  | .nil => (one,one)
  | .snoc l e =>
    let q := normal l
    (S.comp (S.act.app (G.b e) q.1) (G.a e),S.comp (G.b e) q.2)

include IdS in
theorem walk_normal {p j : I} (x : α) (l : (graph G S).Path p j) :
    (graph G S).walk x l=pull S.lower.act (normal S G one l).1 (normal S G one l).2 x := by
  induction l with
  | nil => exact (pull_id IdS _).symm
  | snoc l e IH =>
    change pull S.lower.act (G.a e) (G.b e) ((graph G S).walk x l)=_
    rw [IH]
    have E := congrFun (pull_comp S.lower.act S.lower.comp S.lower.composition S.lower.transports
      (G.a e) (G.b e) (normal S G one l).1 (normal S G one l).2) x
    exact E

def pathTo {p j : I} : (graph G S).Path p j→(graph G T).Path p j
  | .nil => .nil
  | .snoc l e => .snoc (pathTo l) e

theorem path_roundtrip {p j : I} (l : (graph G S).Path p j) :
    pathTo T S G (pathTo S T G l)=l := by
  induction l with
  | nil => rfl
  | snoc l e IH => simp [pathTo,IH]

variable (Comp : S.comp=T.comp) (App : S.act.app=T.act.app)

include Comp App in
theorem normal_pathTo {p j : I} (l : (graph G S).Path p j) :
    normal T G one (pathTo S T G l)=normal S G one l := by
  induction l with
  | nil => rfl
  | snoc l e IH => simp only [pathTo,normal,IH,←Comp,←App]

/-- The pointwise information needed of a single pair of seeds.
The anchored comparison is only against ordinary named critical
cuts, not against any uncomputed simple ordinal. -/
structure SeedProfile (x : α) (y : β) (N : ℕ→α) (M : ℕ→β)
    (index : K→ℕ→ℕ) : Prop where
  large_y : LargeCut y
  pull_order : ∀ a b c d,pull S.lower.act a b x<pull S.lower.act c d x↔
    pull T.lower.act a b y<pull T.lower.act c d y
  anchored : ∀ a n,S.lower.act.act a x≤N n→T.lower.act.act a y≤M n
  source_names : ∀ a n,S.act.act a (N n)=N (index a n)
  target_names : ∀ a n,T.act.act a (M n)=M (index a n)
  target_strict : StrictMono M

variable {x : α} {y : β} {N : ℕ→α} {M : ℕ→β} {index : K→ℕ→ℕ}
variable (H : SeedProfile S T x y N M index)

include H in
theorem pull_compare (a b c d : K) :
    pull S.lower.act a b x<pull S.lower.act c d x↔
      pull T.lower.act a b y<pull T.lower.act c d y := by
  exact H.pull_order _ _ _ _

include H in
/-- A bound by named cut n in the source transfers to the NEXT
named cut in the target. The one-gap enlargement avoids any
hypothesis about equality of simple ordinal endpoints. -/
theorem pull_bound (a b : K) (n : ℕ)
    (L : pull S.lower.act a b x≤N n) :
    pull T.lower.act a b y≤M (n+1) := by
  have E := (pull_iff S.lower.act a b x (N n)).mp L
  have E' : S.lower.act.act b x≤N (index a n) :=
    E.trans ((lower_bound S.act a _).trans_eq (H.source_names a n))
  have F := H.anchored b (index a n) E'
  have G : T.act.act a (M n)<lowerImage T.act a (M (n+1)) :=
    (lower_spec T.act a _ _).mp le_rfl _ (H.target_strict (Nat.lt_succ_self n))
  exact (pull_iff T.lower.act a b y _).mpr (F.trans_lt (by rwa [H.target_names] at G)).le

include IdS IdT Comp App H in
theorem walk_bound {p j : I} (l : (graph G T).Path p j) (n : ℕ)
    (L : (graph G S).walk x (pathTo T S G l)≤N n) :
    (graph G T).walk y l≤M (n+1) := by
  rw [walk_normal S G one IdS,normal_pathTo T S G one Comp.symm App.symm] at L
  rw [walk_normal T G one IdT]
  exact pull_bound S T H _ _ n L

include one IdS IdT Comp App H in
theorem graph_bounded_from_names [Countable K]
    (p : I) (n : ℕ) (B : ∀ j (l : (graph G S).Path p j),(graph G S).walk x l≤N n) :
    (graph G T).Bounded p y := by
  intro j
  refine ⟨M (n+1),?_⟩
  rintro _ ⟨l,rfl⟩
  exact walk_bound S T G one IdS IdT Comp App H l n (B j (pathTo T S G l))

/-- A code applied after a normalized path is again a weak
threshold. This allows comparison of entire weak columns by
checking ordinary code comparisons at the one seed. -/
theorem act_pull (a b c : K) (x : α) :
    S.lower.act.act a (pull S.lower.act b c x)=
      pull S.lower.act (S.act.app a b) (S.comp a c) x := by
  unfold pull
  rw [S.lower.transports]
  change ceiling (S.lower.act.act (S.lower.act.app a b)) _ (S.lower.act.act a (S.lower.act.act c x))=
    ceiling (S.lower.act.act (S.lower.act.app a b)) _ (S.lower.act.act (S.lower.comp a c) x)
  rw [S.lower.composition]

include IdS IdT Comp App H in
theorem path_image_compare {p i j : I} (l : (graph G S).Path p i) (r : (graph G S).Path p j)
    (a b : K) :
    S.lower.act.act a ((graph G S).walk x l)<S.lower.act.act b ((graph G S).walk x r) ↔
      T.lower.act.act a ((graph G T).walk y (pathTo S T G l))<
      T.lower.act.act b ((graph G T).walk y (pathTo S T G r)) := by
  rw [walk_normal S G one IdS,walk_normal S G one IdS,walk_normal T G one IdT,walk_normal T G one IdT,
    normal_pathTo S T G one Comp App,normal_pathTo S T G one Comp App,
    act_pull S,act_pull S,act_pull T,act_pull T,←Comp,←App]
  exact pull_compare S T H _ _ _ _

include one IdT in
theorem path_value_countable [Countable K] {p j : I} :
    ((graph G T).values p y j).Countable := by
  apply (Set.countable_range (fun q : K×K=>pull T.lower.act q.1 q.2 y)).mono
  rintro _ ⟨l,rfl⟩
  exact ⟨normal T G one l,(walk_normal T G one IdT y l).symm⟩

include one IdS IdT Comp App H in
/-- A single seed with the anchored order profile transfers an
entire bounded weak column and one strict comparison on it.
No simultaneous tuple profile and no multivariable fixed-point
oracle is used. The large seed condition prevents a countable
strictly-below path family from becoming cofinal at the target
comparison point. -/
theorem single_column_transfer [Countable K] (p : I) (n : ℕ)
    (B : ∀ j (l : (graph G S).Path p j),(graph G S).walk x l≤N n)
    (i j : I) (a b : K)
    (E : S.lower.act.act a ((graph G S).column p x (fun j=>⟨N n,by rintro _ ⟨l,rfl⟩;exact B j l⟩) i) <
      S.lower.act.act b ((graph G S).column p x (fun j=>⟨N n,by rintro _ ⟨l,rfl⟩;exact B j l⟩) j)) :
    ∃ v : I→β,(graph G T).Solves v ∧ T.lower.act.act a (v i)<T.lower.act.act b (v j) := by
  let BS : (graph G S).Bounded p x := fun j=>⟨N n,by rintro _ ⟨l,rfl⟩;exact B j l⟩
  let BT : (graph G T).Bounded p y := graph_bounded_from_names S T G one IdS IdT Comp App H p n B
  have F : ∀ v u,S.lower.act.act a v≤u↔v≤pre S.act a u := (lower_iff S.act a)
  have L : ∀ v u,S.lower.act.act b v≤u↔v≤pre S.act b u := (lower_iff S.act b)
  obtain ⟨q,Q⟩:= (graph G S).strict_path_forward BS F L E
  let q' := pathTo S T G q
  let u := T.lower.act.act b ((graph G T).walk y q')
  have Large : LargeCut u := by
    unfold u
    apply lower_large T b
    rw [walk_normal T G one IdT]
    exact lower_pull_large T _ _ H.large_y
  have P (r : (graph G T).Path p i) :
      T.lower.act.act a ((graph G T).walk y r)<u := by
    have K := (path_image_compare S T G one IdS IdT Comp App H (pathTo T S G r) q a b).mp
      (Q (pathTo T S G r))
    rwa [path_roundtrip T S G] at K
  let v := (graph G T).column p y BT
  have FT : ∀ v u,T.lower.act.act a v≤u↔v≤pre T.act a u := lower_iff T.act a
  have HT : ∀ v u,T.lower.act.act b v≤u↔v≤pre T.act b u := lower_iff T.act b
  have Count : (T.lower.act.act a '' (graph G T).values p y i).Countable :=
    (path_value_countable T G one IdT (y:=y) (p:=p) (j:=i)).image _
  obtain ⟨c,C,D⟩:=Large _ Count (by rintro _ ⟨_,⟨r,rfl⟩,rfl⟩;exact P r)
  have LB := (adjoint_lub FT ((graph G T).column_lub p y BT i)).2 D
  have UB := (adjoint_lub HT ((graph G T).column_lub p y BT j)).1 ⟨_,⟨q',rfl⟩,rfl⟩
  exact ⟨v,(graph G T).column_solves p y BT,(LB.trans_lt C).trans_le UB⟩

#print axioms walk_normal
#print axioms pull_bound
#print axioms path_image_compare
#print axioms single_column_transfer
end LogicUnity.CrossRepo.DotRecoverFullOneSeedPaths
