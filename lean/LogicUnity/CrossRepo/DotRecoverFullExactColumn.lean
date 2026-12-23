import LogicUnity.CrossRepo.DotRecoverFullProfileCriterion
namespace LogicUnity.CrossRepo.DotRecoverFullExactColumn
open Function DotRecoverFullOreAge DotRecoverFullGapQuotient DotRecoverFullLowerAction
open DotRecoverFullThresholdMonoid DotRecoverFullBoundedPaths DotRecoverFullOneSeedPaths
open DotRecoverFullOnePointReduction DotRecoverFullLargeSeed DotRecoverFullStrictSuperposition
open DotRecoverFullWeakComparisonTransfer
variable {K I : Type} {α : Type*} [LinearOrder α] [WellFoundedLT α]
variable (S : ClosedAction K α) (one : K) (Id : S.act.act one=id)
variable (N : ℕ→α) (index : K→ℕ→ℕ) (E : SeedEncoding S N)
variable (G : Spec K I)

/-- Pure compiler syntax of a weak path, independent of any
ordinal interpretation. -/
inductive CodePath (G : Spec K I) (p : I) : I→Type
  | nil : CodePath G p p
  | snoc {i j : I} : CodePath G p i→G.Edge i j→CodePath G p j

def normalize {p j : I} : CodePath G p j→K×K
  | .nil => (one,one)
  | .snoc r e =>
    let q := normalize r
    (S.comp (S.act.app (G.b e) q.1) (G.a e),S.comp (G.b e) q.2)

-- This syntax only reads the two compiler operations.
def toPath {p j : I} : CodePath G p j→(graph G S).Path p j
  | .nil => .nil
  | .snoc r e => .snoc (toPath r) e
def fromPath {p j : I} : (graph G S).Path p j→CodePath G p j
  | .nil => .nil
  | .snoc r e => .snoc (fromPath r) e

theorem roundtrip {p j : I} (r : (graph G S).Path p j) : toPath S G (fromPath S G r)=r := by
  induction r <;> simp [toPath,fromPath, *]

theorem normalize_eq {p j : I} (r : CodePath G p j) :
    normalize S one G r=normal S G one (toPath S G r) := by
  induction r <;> simp [normalize,toPath,normal, *]

include Id E in
theorem walk_eq {p j : I} (x : α) (r : CodePath G p j) :
    (graph G S).walk (E.seed x) (toPath S G r)=pull S.lower.act
      (normalize S one G r).1 (normalize S one G r).2 (E.seed x) := by
  rw [normalize_eq,walk_normal S G one Id]

/-- A forward-only comparison of two threshold pairs at a
single unencoded point. -/
def less (x : α) (p q : K×K) : Prop :=
  S.act.act (S.comp q.1 p.2) x<S.act.act (S.comp (S.act.app q.1 p.1) q.2) x
def post (a : K) (p : K×K) : K×K := (S.act.app a p.1,S.comp a p.2)

/-- A countable syntactic test on one point. Bounds are named
cuts; the strict comparison is one target path beating EVERY
source path, after normalizing both into forward code terms.
No tuple of points, closure ordinal or graph solver occurs in
this test. -/
def Test (i j : I) (a b : K) : Prop :=
  ∃ (x : α) (p : I) (n : ℕ),
    (∀ (v : I) (r : CodePath G p v),
      S.act.act (normalize S one G r).2 x<N (index (normalize S one G r).1 n)) ∧
    ∃ q : CodePath G p j,∀ r : CodePath G p i,
      less S x (post S a (normalize S one G r)) (post S b (normalize S one G q))

include Id E in
theorem post_compare {p i j : I} (x : α) (r : CodePath G p i) (q : CodePath G p j) (a b : K) :
    S.lower.act.act a ((graph G S).walk (E.seed x) (toPath S G r))<
      S.lower.act.act b ((graph G S).walk (E.seed x) (toPath S G q)) ↔
    less S x (post S a (normalize S one G r)) (post S b (normalize S one G q)) := by
  rw [walk_eq S one Id N E G,walk_eq S one Id N E G,act_pull S,act_pull S]
  exact E.seed_pull_order _ _ _ _ _

include Id E in
theorem bound_forward (Names : ∀ a n,S.act.act a (N n)=N (index a n))
    {p j : I} (x : α) (r : CodePath G p j) (n : ℕ)
    (B : (graph G S).walk (E.seed x) (toPath S G r)≤N n) :
    S.act.act (normalize S one G r).2 x<N (index (normalize S one G r).1 n) := by
  rw [walk_eq S one Id N E G] at B
  have H := (pull_iff S.lower.act _ _ _ _).mp B
  have L := H.trans ((lower_bound S.act _ _).trans_eq (Names _ _))
  rw [E.seed_image] at L
  exact E.reflects_below _ _ L

include Id E in
theorem bound_backward (Names : ∀ a n,S.act.act a (N n)=N (index a n)) (NM : StrictMono N)
    {p j : I} (x : α) (r : CodePath G p j) (n : ℕ)
    (B : S.act.act (normalize S one G r).2 x<N (index (normalize S one G r).1 n)) :
    (graph G S).walk (E.seed x) (toPath S G r)≤N (n+1) := by
  rw [walk_eq S one Id N E G]
  apply (pull_iff _ _ _ _ _).mpr
  rw [E.seed_image]
  have L := E.below _ _ B
  rw [←Names] at L
  exact L.trans ((lower_spec S.act _ _ _).mp le_rfl _ (NM (Nat.lt_succ_self n))).le

include Id E in
/-- Necessity of the forward-only test: extract one seed and
one path from an encoded weak solution. -/
theorem test_of_original (Names : ∀ a n,S.act.act a (N n)=N (index a n))
    (W : List (Comparison K I)) (e : Comparison K I)
    (x : I→α) (X : ∀ w∈W,Weak S.act.act x w) (L : Strict S.act.act x e)
    (B : ∃ n,∀ i,x i<N n) :
    Test S one N index (spec one W) e.i e.j (toCode one e.left) (toCode one e.right) := by
  let G := spec one W
  let y := E.seed∘x
  have Y : (graph G S).Solves y := (graph_weak one S Id W y).mpr (fun w H=>(E.weak_seed x w).mpr (X w H))
  let a := toCode one e.left
  let b := toCode one e.right
  have T : S.lower.act.act a (y e.i)<S.lower.act.act b (y e.j) := by
    have R := (E.strict_seed x e).mpr L
    unfold Strict at R
    rwa [run_code one S Id,run_code one S Id] at R
  obtain ⟨p,P⟩:=(graph G S).strict_own Y (lower_iff S.act a) (lower_iff S.act b) T
  obtain ⟨n,B⟩:=B
  let Bound := (graph G S).bounded_of_solution Y p (t:=y p) le_rfl
  obtain ⟨q,Q⟩:=(graph G S).strict_path_forward Bound (lower_iff S.act a) (lower_iff S.act b) P
  refine ⟨x p,p,n,?_ ,fromPath S G q,?_⟩
  · intro j r
    apply bound_forward S one Id N index E G Names
    exact ((graph G S).walk_le Y le_rfl (toPath S G r)).trans (E.below _ _ (B j))
  · intro r
    apply (post_compare S one Id N E G (x p) r (fromPath S G q) a b).mp
    rw [roundtrip S G]
    exact Q (toPath S G r)

include Id E in
/-- Sufficiency of the forward-only test for an actual lower
weak solution: bounded path suprema exist, and the larger
successor-image path cannot be the limit of the countable
strictly lower image family. -/
theorem lower_of_test [Countable K] (Names : ∀ a n,S.act.act a (N n)=N (index a n))
    (NM : StrictMono N) {i j : I} {a b : K} (H : Test S one N index G i j a b) :
    ∃ y : I→α,(graph G S).Solves y ∧ S.lower.act.act a (y i)<S.lower.act.act b (y j) := by
  obtain ⟨x,p,n,B,q,Q⟩:=H
  let t := E.seed x
  let Bound : (graph G S).Bounded p t := fun v=>⟨N (n+1),by
    rintro _ ⟨r,rfl⟩
    have F := bound_backward S one Id N index E G Names NM x (fromPath S G r) n (B v _)
    rwa [roundtrip S G] at F⟩
  let u := S.lower.act.act b ((graph G S).walk t (toPath S G q))
  have Large : LargeCut u := by
    unfold u
    apply lower_large S b
    rw [show t=E.seed x from rfl,walk_eq S one Id N E G]
    exact lower_pull_large S _ _ (E.seed_large x)
  have P (r : (graph G S).Path p i) : S.lower.act.act a ((graph G S).walk t r)<u := by
    have H := (post_compare S one Id N E G x (fromPath S G r) q a b).mpr (Q _)
    rwa [roundtrip S G] at H
  have Count : (S.lower.act.act a '' (graph G S).values p t i).Countable :=
    (path_value_countable S G one Id (y:=t) (p:=p) (j:=i)).image _
  obtain ⟨c,C,D⟩:=Large _ Count (by rintro _ ⟨_,⟨r,rfl⟩,rfl⟩;exact P r)
  let v := (graph G S).column p t Bound
  have LB := (adjoint_lub (lower_iff S.act a) ((graph G S).column_lub p t Bound i)).2 D
  have UB := (adjoint_lub (lower_iff S.act b) ((graph G S).column_lub p t Bound j)).1 ⟨_,⟨toPath S G q,rfl⟩,rfl⟩
  exact ⟨v,(graph G S).column_solves p t Bound,(LB.trans_lt C).trans_le UB⟩

#print axioms test_of_original
#print axioms lower_of_test
end LogicUnity.CrossRepo.DotRecoverFullExactColumn
