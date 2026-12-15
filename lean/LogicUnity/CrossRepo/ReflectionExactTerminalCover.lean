import LogicUnity.CrossRepo.ReflectionTwoScaleCoverings
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.Sort

/-! Exact covers of the finite terminal-row language. The decision
procedure guesses endpoint assignments and blocking conditions, then
fills the remaining ordered points by a greedy scan. The theorem
concerns the finite language, not the paper identification with the
full canonical diagram. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ExactTerminalCover

abbrev Pair (n : ℕ) := Fin n × Fin n

structure Layout (n : ℕ) where
  pairs : List (Pair n)
  inside : ∀ p ∈ pairs, ∃ i, p.1 < i ∧ i < p.2

def Exact {n m : ℕ} (A : Layout n) (B : Layout m) (f : Fin n → Fin m) : Prop :=
  StrictMono f ∧ ∀ a i c : Fin n, a < i → i < c →
    ((a,c) ∈ A.pairs ↔ (f a,f c) ∈ B.pairs)

def Covered {n m : ℕ} (A : Layout n) (B : Layout m) : Prop :=
  ∃ f : Fin n → Fin m, Exact A B f

inductive Block where
  | head | roof | middle
  deriving DecidableEq, Repr, Fintype

def Forbidden {m : ℕ} (p : Pair m) (b : Block) (i : Fin m) : Prop :=
  match b with
  | .head => i=p.1
  | .roof => i=p.2
  | .middle => p.1 < i ∧ i < p.2

instance {m : ℕ} (p : Pair m) (b : Block) (i : Fin m) : Decidable (Forbidden p b i) := by
  cases b <;> unfold Forbidden <;> infer_instance

abbrev Assign (n m : ℕ) := List (Pair n × Pair m)
abbrev Blocks (m : ℕ) := List (Pair m × Block)

def selected {n m : ℕ} (d : Assign n m) : List (Pair m) := d.map Prod.snd

def Allowed {n m : ℕ} (d : Assign n m) (bs : Blocks m) (i : Fin n) (j : Fin m) : Prop :=
  (∀ p ∈ d, (i=p.1.1 → j=p.2.1) ∧ (i=p.1.2 → j=p.2.2)) ∧
  ∀ b ∈ bs, ¬ Forbidden b.1 b.2 j

instance {n m : ℕ} (d : Assign n m) (bs : Blocks m) (i : Fin n) (j : Fin m) :
    Decidable (Allowed d bs i j) := by
  unfold Allowed
  letI : Decidable (∀ p ∈ d, (i=p.1.1 → j=p.2.1) ∧ (i=p.1.2 → j=p.2.2)) :=
    List.decidableBAll _ d
  letI : Decidable (∀ b ∈ bs, ¬ Forbidden b.1 b.2 j) :=
    List.decidableBAll _ bs
  infer_instance

def GoodAssign {n m : ℕ} (A : Layout n) (B : Layout m) (d : Assign n m) : Prop :=
  (∀ p ∈ d, p.1 ∈ A.pairs ∧ p.2 ∈ B.pairs) ∧
  ∀ p ∈ A.pairs, ∃ q ∈ B.pairs, (p,q) ∈ d

def GoodBlocks {n m : ℕ} (B : Layout m) (d : Assign n m) (bs : Blocks m) : Prop :=
  ∀ p ∈ B.pairs, p ∉ selected d → ∃ b, (p,b) ∈ bs

/-- Selected endpoints and one middle point already refute every
possible way of blocking this active pair. -/
theorem block_sound {n m : ℕ} {d : Assign n m} {bs : Blocks m} {f : Fin n → Fin m}
    (ok : ∀ i, Allowed d bs i (f i)) {a i c : Fin n} {b : Block}
    (ac : ((f a,f c),b) ∈ bs) (lo : f a < f i) (hi : f i < f c) : False := by
  cases b with
  | head => exact (ok a).2 _ ac rfl
  | roof => exact (ok c).2 _ ac rfl
  | middle => exact (ok i).2 _ ac ⟨lo,hi⟩

/-- Soundness at the level of actual triples, with no laminarity
assumption and no requirement that all target pairs be used. -/
theorem exact_of_choices {n m : ℕ} {A : Layout n} {B : Layout m}
    {d : Assign n m} {bs : Blocks m} {f : Fin n → Fin m}
    (assign : GoodAssign A B d) (blocks : GoodBlocks B d bs)
    (mono : StrictMono f) (ok : ∀ i, Allowed d bs i (f i)) : Exact A B f := by
  refine ⟨mono,?_⟩
  intro a i c ai ic
  constructor
  · intro h
    obtain ⟨q,qB,hq⟩ := assign.2 _ h
    have a' : f a=q.1 := (ok a).1 _ hq |>.1 rfl
    have c' : f c=q.2 := (ok c).1 _ hq |>.2 rfl
    rw [a',c']
    exact qB
  · intro h
    by_cases used : (f a,f c) ∈ selected d
    · obtain ⟨⟨p,q⟩,hp,hq⟩ := List.mem_map.mp used
      change q = (f a,f c) at hq
      subst q
      have pa : f p.1 = f a := (ok p.1).1 _ hp |>.1 rfl
      have pc : f p.2 = f c := (ok p.2).1 _ hp |>.2 rfl
      have pe : p = (a,c) := Prod.ext (mono.injective pa) (mono.injective pc)
      rw [← pe]
      exact (assign.1 _ hp).1
    · obtain ⟨b,hb⟩ := blocks _ h used
      exact (block_sound ok hb (mono ai) (mono ic)).elim

private def imageAssignment {n m : ℕ} (A : Layout n) (f : Fin n → Fin m) : Assign n m :=
  A.pairs.map (fun p => (p,(f p.1,f p.2)))

private theorem imageAssignment_good {n m : ℕ} {A : Layout n} {B : Layout m}
    {f : Fin n → Fin m} (ex : Exact A B f) : GoodAssign A B (imageAssignment A f) := by
  have go : ∀ p ∈ A.pairs, (f p.1,f p.2) ∈ B.pairs := by
    intro p hp
    obtain ⟨i,lo,hi⟩ := A.inside p hp
    exact (ex.2 p.1 i p.2 lo hi).mp hp
  constructor
  · intro t ht
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ht
    exact ⟨hp,go p hp⟩
  · intro p hp
    exact ⟨_,go p hp,List.mem_map.mpr ⟨p,hp,rfl⟩⟩

/-- The completeness side of the blocker criterion: if an active
target pair is not matched, an actual exact cover omits at least
one endpoint, or every point strictly between them. -/
theorem block_exists {n m : ℕ} {A : Layout n} {B : Layout m} {f : Fin n → Fin m}
    (ex : Exact A B f) (p : Pair m) (hp : p ∈ B.pairs)
    (unmatched : p ∉ selected (imageAssignment A f)) :
    ∃ b, ∀ i, ¬ Forbidden p b (f i) := by
  by_cases ha : ∃ a, f a=p.1
  · obtain ⟨a,ha⟩ := ha
    by_cases hc : ∃ c, f c=p.2
    · obtain ⟨c,hc⟩ := hc
      refine ⟨.middle,?_⟩
      intro i h
      have lo : f a < f i := ha.symm ▸ h.1
      have hi : f i < f c := hc.symm ▸ h.2
      have ac := (ex.2 a i c (ex.1.lt_iff_lt.mp lo) (ex.1.lt_iff_lt.mp hi)).mpr
        (by simpa only [ha,hc] using hp)
      apply unmatched
      unfold selected imageAssignment
      rw [List.map_map]
      exact List.mem_map.mpr ⟨(a,c),ac,Prod.ext ha hc⟩
    · exact ⟨.roof,fun i e => hc ⟨i,e⟩⟩
  · exact ⟨.head,fun i e => ha ⟨i,e⟩⟩


section Scan

variable {α β : Type*} (R : α → β → Prop) [∀ a b, Decidable (R a b)]

/-- Greedy earliest matching is complete for arbitrary pointwise
constraints, not just for transitive same-sort block relations. -/
def scan : List β → List α → Bool
  | _,[] => true
  | [],_::_ => false
  | b::bs,a::as => if R a b then scan bs as else scan bs (a::as)

omit [∀ a b, Decidable (R a b)] in
private theorem tail_match {a : α} {as : List α} {bs : List β}
    (h : List.SublistForall₂ R (a::as) bs) : List.SublistForall₂ R as bs := by
  obtain ⟨cs,hs,sub⟩ := List.sublistForall₂_iff.mp h
  cases hs with
  | cons _ tail =>
    exact List.sublistForall₂_iff.mpr ⟨_,tail,(List.tail_sublist _).trans sub⟩

theorem scan_iff (as : List α) (bs : List β) :
    scan R bs as=true ↔ List.SublistForall₂ R as bs := by
  induction bs generalizing as with
  | nil =>
    cases as with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons a as =>
      exact ⟨fun h => by rw [scan] at h; contradiction,fun h => by cases h⟩
  | cons b bs ih =>
    cases as with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons a as =>
      rw [scan]
      by_cases h : R a b
      · rw [if_pos h,ih]
        constructor
        · exact List.SublistForall₂.cons h
        · intro m
          cases m with
          | cons _ tail => exact tail
          | cons_right tail => exact tail_match R tail
      · rw [if_neg h,ih]
        constructor
        · exact List.SublistForall₂.cons_right
        · intro m
          cases m with
          | cons h' _ => exact (h h').elim
          | cons_right tail => exact tail

end Scan

theorem scan_fin_iff {n m : ℕ} (R : Fin n → Fin m → Prop)
    [∀ a b, Decidable (R a b)] :
    scan R (List.finRange m) (List.finRange n)=true ↔
      ∃ f : Fin n → Fin m, StrictMono f ∧ ∀ i, R i (f i) := by
  rw [scan_iff,List.sublistForall₂_iff]
  constructor
  · rintro ⟨l,pairup,sub⟩
    have len : l.length=n := by simpa using pairup.length_eq.symm
    let f (i : Fin n) := l[i.val]'(len.symm ▸ i.prop)
    have sorted : l.Pairwise (· < ·) := by
      have t : (List.finRange m).Pairwise (· < ·) := by
        rw [List.finRange,List.pairwise_ofFn]
        exact fun {_ _} h => h
      exact t.sublist sub
    have mono : StrictMono f := fun i j ij =>
      List.pairwise_iff_getElem.mp sorted i.val j.val (by simp [len])
        (by simp [len]) ij
    refine ⟨f,mono,?_⟩
    intro i
    have elem := pairup.get (i:=i.val) (by simp) (by simp [len])
    simpa [List.get_eq_getElem,f] using elem
  · rintro ⟨f,mono,ok⟩
    have sorted : (List.ofFn f).Pairwise (· < ·) := List.pairwise_ofFn.mpr mono
    have subp : (List.ofFn f).Subperm (List.finRange m) :=
      List.subperm_of_subset sorted.nodup (fun z _ => List.mem_finRange z)
    have sorted' : (List.finRange m).Pairwise (· ≤ ·) := by
      rw [List.finRange,List.pairwise_ofFn]
      exact fun {_ _} h => h.le
    refine ⟨List.ofFn f,?_,List.sublist_of_subperm_of_pairwise subp
      (sorted.imp (fun h => h.le)) sorted'⟩
    apply List.forall₂_of_length_eq_of_get
    · simp
    intro i h₁ h₂
    simpa [List.get_eq_getElem] using ok ⟨i,by simpa using h₁⟩


def assignments {n m : ℕ} (target : List (Pair m)) : List (Pair n) → List (Assign n m)
  | [] => [[]]
  | a::as => target.flatMap (fun b => (assignments target as).map (List.cons (a,b)))

private theorem assignments_good {n m : ℕ} (A : Layout n) (B : Layout m)
    {d : Assign n m} (hd : d ∈ assignments B.pairs A.pairs) : GoodAssign A B d := by
  suffices aux : ∀ (src : List (Pair n)) (d : Assign n m), d ∈ assignments B.pairs src →
      (∀ p ∈ d, p.1 ∈ src ∧ p.2 ∈ B.pairs) ∧
      ∀ p ∈ src, ∃ q ∈ B.pairs, (p,q) ∈ d by
    exact aux A.pairs d hd
  intro src
  induction src with
  | nil =>
    intro d h
    have e : d=[] := by simpa [assignments] using h
    subst d
    simp
  | cons a as ih =>
    intro d h
    obtain ⟨b,bB,e,he,rfl⟩ := by
      simpa only [assignments,List.mem_flatMap,List.mem_map] using h
    obtain ⟨good,all⟩ := ih e he
    constructor
    · intro t ht
      rcases List.mem_cons.mp ht with eq|rest
      · subst t
        exact ⟨by simp,bB⟩
      · exact ⟨List.mem_cons_of_mem _ (good t rest).1,(good t rest).2⟩
    · intro p hp
      rcases List.mem_cons.mp hp with ep|old
      · subst p; exact ⟨b,bB,by simp⟩
      · obtain ⟨q,hq,h⟩ := all p old
        exact ⟨q,hq,List.mem_cons_of_mem _ h⟩

private theorem assignments_of_map {n m : ℕ} (src : List (Pair n)) (dst : List (Pair m))
    (f : Pair n → Pair m) (h : ∀ p ∈ src, f p ∈ dst) :
    src.map (fun p => (p,f p)) ∈ assignments dst src := by
  induction src with
  | nil => simp [assignments]
  | cons p ps ih =>
    apply List.mem_flatMap.mpr
    refine ⟨f p,h p (by simp),?_⟩
    exact List.mem_map.mpr ⟨_,ih (fun p hp => h p (List.mem_cons_of_mem _ hp)),rfl⟩

def blockOptions : List Block := [.head,.roof,.middle]

theorem mem_blockOptions (b : Block) : b ∈ blockOptions := by cases b <;> simp [blockOptions]

def blockChoices {m : ℕ} : List (Pair m) → List (Blocks m)
  | [] => [[]]
  | p::ps => blockOptions.flatMap (fun b => (blockChoices ps).map (List.cons (p,b)))

def unmatched {n m : ℕ} (B : Layout m) (d : Assign n m) : List (Pair m) :=
  B.pairs.filter (fun p => decide (p ∉ selected d))

private theorem blockChoices_good {m : ℕ} {ps : List (Pair m)} {bs : Blocks m}
    (h : bs ∈ blockChoices ps) : ∀ p ∈ ps, ∃ b, (p,b) ∈ bs := by
  induction ps generalizing bs with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨b,_,t,ht,rfl⟩ := by
      simpa only [blockChoices,List.mem_flatMap,List.mem_map] using h
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact ⟨b,by simp⟩
    · obtain ⟨a,ha⟩ := ih ht q hq
      exact ⟨a,List.mem_cons_of_mem _ ha⟩

private theorem goodBlocks_of_choices {n m : ℕ} {B : Layout m} {d : Assign n m} {bs : Blocks m}
    (h : bs ∈ blockChoices (unmatched B d)) : GoodBlocks B d bs := by
  intro p hp hq
  apply blockChoices_good h
  exact List.mem_filter.mpr ⟨hp,decide_eq_true hq⟩

private theorem choose_blocks {m : ℕ} (ps : List (Pair m)) (r : Pair m → Block → Prop)
    (h : ∀ p ∈ ps, ∃ b, r p b) :
    ∃ bs ∈ blockChoices ps, ∀ q ∈ bs, r q.1 q.2 := by
  induction ps with
  | nil => exact ⟨[],by simp [blockChoices],by simp⟩
  | cons p ps ih =>
    obtain ⟨b,hb⟩ := h p (by simp)
    obtain ⟨bs,hbs,ok⟩ := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    refine ⟨(p,b)::bs,List.mem_flatMap.mpr ⟨b,mem_blockOptions _,List.mem_map.mpr ⟨_,hbs,rfl⟩⟩,?_⟩
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hb
    · exact ok q hq

/-- Search only over active endpoint assignments and one blocker
per unmatched target pair, then use one greedy pass over the
points. This search is exact, unlike same-sort block covering. -/
def coverExact {n m : ℕ} (A : Layout n) (B : Layout m) : Bool :=
  (assignments B.pairs A.pairs).any fun d =>
    (blockChoices (unmatched B d)).any fun bs =>
      scan (Allowed d bs) (List.finRange m) (List.finRange n)

theorem coverExact_iff {n m : ℕ} (A : Layout n) (B : Layout m) :
    coverExact A B=true ↔ Covered A B := by
  simp only [coverExact,List.any_eq_true]
  constructor
  · rintro ⟨d,ad,bs,ab,go⟩
    obtain ⟨f,mono,ok⟩ := (scan_fin_iff _).mp go
    exact ⟨f,exact_of_choices (assignments_good A B ad) (goodBlocks_of_choices ab) mono ok⟩
  · rintro ⟨f,ex⟩
    let d := imageAssignment A f
    have good := imageAssignment_good ex
    refine ⟨d,assignments_of_map A.pairs B.pairs _ ?_,?_⟩
    · intro p hp
      obtain ⟨i,h₁,h₂⟩ := A.inside p hp
      exact (ex.2 _ _ _ h₁ h₂).mp hp
    · obtain ⟨bs,ab,ok⟩ := choose_blocks (unmatched B d)
        (fun p b => ∀ i, ¬ Forbidden p b (f i)) (by
          intro p hp
          obtain ⟨member,notSel⟩ := List.mem_filter.mp hp
          exact block_exists ex p member (of_decide_eq_true notSel))
      refine ⟨bs,ab,(scan_fin_iff _).mpr ⟨f,ex.1,?_⟩⟩
      intro i
      refine ⟨?_,fun b hb => ok b hb i⟩
      intro p hp
      obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
      exact ⟨fun h => congrArg f h,fun h => congrArg f h⟩


/-- Full terminal relation: endpoints, increasing order and the
exact arity/step equation. -/
def RowFact {n : ℕ} (A : Layout n) (xs : List (Fin n)) (l : ℕ) : Prop :=
  xs.Pairwise (· < ·) ∧ xs.length=l+1 ∧ 2≤l ∧
    ∃ a c, xs.head?=some a ∧ xs.getLast?=some c ∧ (a,c) ∈ A.pairs

private theorem middle_of_row {n : ℕ} {xs : List (Fin n)} {a c : Fin n}
    (inc : xs.Pairwise (· < ·)) (sz : 3≤xs.length)
    (hd : xs.head?=some a) (last : xs.getLast?=some c) :
    ∃ i, a < i ∧ i < c := by
  have hh : xs[0]?=some a := by rwa [←List.head?_eq_getElem?]
  have hl : xs[xs.length-1]?=some c := by simpa only [←List.getLast?_eq_getElem?] using last
  have hx : xs[0]'(by omega)=a := (List.getElem?_eq_some_iff.mp hh).2
  have hy : xs[xs.length-1]'(by omega)=c := (List.getElem?_eq_some_iff.mp hl).2
  refine ⟨xs[1]'(by omega),?_,?_⟩
  · rw [←hx]
    exact List.pairwise_iff_getElem.mp inc 0 1 (by omega) (by omega) (by omega)
  · rw [←hy]
    exact List.pairwise_iff_getElem.mp inc 1 (xs.length-1) (by omega) (by omega) (by omega)

/-- The ternary comparator transports the whole signed row language,
not just the positive declarations used to choose pair matches. -/
theorem row_iff_of_exact {n m : ℕ} {A : Layout n} {B : Layout m}
    {f : Fin n → Fin m} (ex : Exact A B f) (xs : List (Fin n)) (l : ℕ) :
    RowFact A xs l ↔ RowFact B (xs.map f) l := by
  have sorted : (xs.map f).Pairwise (· < ·) ↔ xs.Pairwise (· < ·) :=
    List.pairwise_map.trans ⟨fun h => h.imp ex.1.lt_iff_lt.mp,fun h => h.imp (fun ht => ex.1 ht)⟩
  simp only [RowFact,List.length_map,sorted,List.head?_map,List.getLast?_map]
  apply and_congr_right
  intro inc
  apply and_congr_right
  intro len
  apply and_congr_right
  intro l2
  constructor
  · rintro ⟨a,c,ha,hc,hp⟩
    obtain ⟨i,ai,ic⟩ := middle_of_row inc (by omega) ha hc
    exact ⟨f a,f c,by simp [ha],by simp [hc],(ex.2 a i c ai ic).mp hp⟩
  · rintro ⟨a,c,ha,hc,hp⟩
    obtain ⟨a',ea,rfl⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨c',ec,rfl⟩ := Option.map_eq_some_iff.mp hc
    obtain ⟨i,ai,ic⟩ := middle_of_row inc (by omega) ea ec
    exact ⟨a',c',ea,ec,(ex.2 a' i c' ai ic).mpr hp⟩

theorem exact_of_all_rows {n m : ℕ} {A : Layout n} {B : Layout m}
    {f : Fin n → Fin m} (mono : StrictMono f)
    (all : ∀ xs l, RowFact A xs l ↔ RowFact B (xs.map f) l) : Exact A B f := by
  refine ⟨mono,?_⟩
  intro a i c ai ic
  simpa [RowFact,ai,ic,ai.trans ic,mono ai,mono ic,mono (ai.trans ic)] using all [a,i,c] 2

theorem coverExact_all_rows {n m : ℕ} (A : Layout n) (B : Layout m) :
    coverExact A B=true ↔ ∃ f : Fin n → Fin m, StrictMono f ∧
      ∀ xs l, RowFact A xs l ↔ RowFact B (xs.map f) l := by
  rw [coverExact_iff]
  exact ⟨fun ⟨f,ex⟩ => ⟨f,ex.1,row_iff_of_exact ex⟩,
    fun ⟨f,mono,all⟩ => ⟨f,exact_of_all_rows mono all⟩⟩


def emptyLayout (n : ℕ) : Layout n := ⟨[],by simp⟩

def triple : Layout 3 where
  pairs := [(0,2)]
  inside := by
    intro p hp
    have e : p=(0,2) := by simpa using hp
    subst p
    exact ⟨1,by decide,by decide⟩

def nested : Layout 5 where
  pairs := [(0,4),(1,3)]
  inside := by
    intro p hp
    have e : p=(0,4) ∨ p=(1,3) := by simpa using hp
    rcases e with rfl|rfl
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨2,by decide,by decide⟩

def crossed : Layout 5 where
  pairs := [(0,3),(1,4)]
  inside := by
    intro p hp
    have e : p=(0,3) ∨ p=(1,4) := by simpa using hp
    rcases e with rfl|rfl
    · exact ⟨1,by decide,by decide⟩
    · exact ⟨2,by decide,by decide⟩

-- Unlike the sufficient block matcher, the exact test may use
-- points of an unselected active block without creating a row.
example : coverExact (emptyLayout 2) triple = true := by decide
example : coverExact (emptyLayout 3) triple = false := by decide
example : coverExact triple nested = true := by decide
example : coverExact nested crossed = false := by decide

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ExactTerminalCover

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ExactTerminalCover.exact_of_choices
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ExactTerminalCover.block_exists

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ExactTerminalCover.scan_fin_iff


#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ExactTerminalCover.coverExact_iff


#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ExactTerminalCover.coverExact_all_rows
