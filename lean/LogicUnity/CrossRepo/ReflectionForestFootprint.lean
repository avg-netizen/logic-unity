import LogicUnity.CrossRepo.ReflectionTwoScaleInitial

/-! Index footprint of a forest, independent of the coordinates
chosen by the allocator. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ForestFootprint
open LeastFiniteCoords TwoScaleAllocator TwoScaleInitial
abbrev Edge := ℕ × ℕ

structure Shape where
  size : ℕ
  links : List Edge
  deriving Repr, DecidableEq

def shift (n : ℕ) (p : Edge) : Edge := (n+p.1,n+p.2)

def emptyShape : Shape := ⟨0,[]⟩

def append (a b : Shape) : Shape :=
  ⟨a.size+b.size,a.links++b.links.map (shift a.size)⟩

def bracket (a : Shape) : Shape :=
  ⟨a.size+2,(0,a.size+1)::a.links.map (shift 1)⟩

def flatToken : Flat → Shape
  | .free => ⟨1,[]⟩
  | .pair n => bracket ⟨n+1,[]⟩

def flatShape : List Flat → Shape
  | [] => emptyShape
  | a::as => append (flatToken a) (flatShape as)

def blockShape : Block → Shape
  | .flat a => flatToken a
  | .long body => bracket (flatShape body)

def shape : List Block → Shape
  | [] => emptyShape
  | a::as => append (blockShape a) (shape as)

def lookup (xs : List Coord) (e : Edge) : Option (Coord × Coord) := do
  let a ← xs[e.1]?
  let c ← xs[e.2]?
  pure (a,c)

def Bounded (S : Shape) : Prop := ∀ e∈S.links, e.1 < e.2 ∧ e.2 < S.size

structure Matches (B : Pack) (S : Shape) : Prop where
  length : B.pts.length=S.size
  marked : B.pairs=S.links.filterMap (lookup B.pts)
  bounds : Bounded S

theorem shift_lookup_left {xs ys : List Coord} {e : Edge}
    (h : e.1 < xs.length ∧ e.2 < xs.length) :
    lookup (xs++ys) e=lookup xs e := by
  simp only [lookup,List.getElem?_append_left h.1,List.getElem?_append_left h.2]

theorem shift_lookup_right (xs ys : List Coord) (e : Edge) :
    lookup (xs++ys) (shift xs.length e)=lookup ys e := by
  simp only [lookup,shift,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]

theorem append_matches {A B : Pack} {S T : Shape} (left : Matches A S) (right : Matches B T) :
    Matches (concat A B) (append S T) := by
  refine ⟨by simp [concat,append,left.length,right.length],?_,?_⟩
  · change A.pairs++B.pairs=(S.links++T.links.map (shift S.size)).filterMap (lookup (A.pts++B.pts))
    rw [List.filterMap_append,List.filterMap_map,left.marked,right.marked]
    congr 1
    · apply List.filterMap_congr
      intro e em
      obtain ⟨h,k⟩ := left.bounds e em
      have lt : e.2 < A.pts.length := left.length.symm ▸ k
      exact (shift_lookup_left ⟨h.trans lt,lt⟩).symm
    · apply List.filterMap_congr
      intro e _
      rw [←left.length]
      exact (shift_lookup_right A.pts B.pts e).symm
  · intro e em
    rcases List.mem_append.mp em with l|r
    · obtain ⟨a,c⟩ := left.bounds e l
      exact ⟨a,c.trans_le (Nat.le_add_right _ _)⟩
    · obtain ⟨q,qm,rfl⟩ := List.mem_map.mp r
      obtain ⟨a,c⟩ := right.bounds q qm
      exact ⟨Nat.add_lt_add_left a _,Nat.add_lt_add_left c _⟩

def wrap (a z : Coord) (B : Pack) : Pack :=
  ⟨(a::B.pts)++[z],(a,z)::B.pairs,z⟩

theorem wrap_matches (a z : Coord) {B : Pack} {S : Shape} (inner : Matches B S) :
    Matches (wrap a z B) (bracket S) := by
  refine ⟨by simp [wrap,bracket,inner.length,Nat.add_comm,Nat.add_left_comm],?_,?_⟩
  · change (a,z)::B.pairs=((0,S.size+1)::S.links.map (shift 1)).filterMap (lookup ((a::B.pts)++[z]))
    have lookupOuter : lookup ((a::B.pts)++[z]) (0,S.size+1)=some (a,z) := by
      rw [←inner.length]
      simp [lookup,Nat.add_comm]
    rw [List.filterMap_cons,lookupOuter,inner.marked,List.filterMap_map]
    congr 1
    apply List.filterMap_congr
    intro p pm
    obtain ⟨hl,hr⟩ := inner.bounds p pm
    have lt : p.2 < B.pts.length := inner.length.symm ▸ hr
    have l1 : 1+p.1 < (a::B.pts).length := by simp only [List.length_cons]; omega
    have l2 : 1+p.2 < (a::B.pts).length := by simp only [List.length_cons]; omega
    have c : lookup ((a::B.pts)++[z]) (shift 1 p)=lookup (a::B.pts) (shift 1 p) :=
      shift_lookup_left ⟨l1,l2⟩
    change lookup B.pts p=lookup ((a::B.pts)++[z]) (shift 1 p)
    rw [c]
    simp only [lookup,shift,Nat.add_comm 1,List.getElem?_cons_succ,Option.bind_eq_bind]
  · intro e em
    rcases List.mem_cons.mp em with rfl|m
    · simp [bracket]
    · obtain ⟨p,pm,rfl⟩ := List.mem_map.mp m
      obtain ⟨l,r⟩ := inner.bounds p pm
      simp only [shift,bracket]
      exact ⟨by omega,by omega⟩

theorem flat_token_matches (t : Coord) (a : Flat) : Matches (flatAtom t a) (flatToken a) := by
  cases a with
  | free => exact ⟨rfl,rfl,by intro e em; cases em⟩
  | pair n =>
    let a := nextSmall t
    let mid := (List.range (n+1)).map (fun i => {a with offset:=i+1})
    let B : Pack := ⟨mid,[],a⟩
    have inner : Matches B ⟨n+1,[]⟩ :=
      ⟨by simp [B,mid],rfl,by intro e em; cases em⟩
    exact wrap_matches a (endSmall t) inner

theorem flat_matches (t : Coord) (plan : List Flat) : Matches (flatPack t plan) (flatShape plan) := by
  induction plan generalizing t with
  | nil => exact ⟨rfl,rfl,by intro e em; cases em⟩
  | cons a as ih => exact append_matches (flat_token_matches t a) (ih (flatAtom t a).last)

theorem block_matches (t : Coord) (a : Block) : Matches (atom t a) (blockShape a) := by
  cases a with
  | flat a => exact flat_token_matches t a
  | long body => exact wrap_matches (nextLarge t) (endLarge t) (flat_matches (nextLarge t) body)

theorem pack_matches (t : Coord) (plan : List Block) : Matches (pack t plan) (shape plan) := by
  induction plan generalizing t with
  | nil => exact ⟨rfl,rfl,by intro e em; cases em⟩
  | cons a as ih => exact append_matches (block_matches t a) (ih (atom t a).last)

theorem start_matches (plan : List Block) : Matches (start plan) (shape plan) := by
  cases plan with
  | nil => exact pack_matches zeroCoord []
  | cons a as =>
    cases a with
    | long a => exact pack_matches zeroCoord (.long a::as)
    | flat a =>
      cases a with
      | pair n => exact pack_matches zeroCoord (.flat (.pair n)::as)
      | free =>
        exact append_matches (A := ⟨[zeroCoord],[],zeroCoord⟩)
          (S := ⟨1,[]⟩) ⟨rfl,rfl,by intro e em; cases em⟩
          (pack_matches zeroCoord as)

theorem lookup_eq {xs : List Coord} {p : Edge} {a c : Coord} :
    lookup xs p=some (a,c) ↔ xs[p.1]?=some a ∧ xs[p.2]?=some c := by
  unfold lookup
  cases xs[p.1]? <;> cases xs[p.2]? <;> simp

theorem matches_indices {B : Pack} {S : Shape} (m : Matches B S)
    (inj : Function.Injective B.pts.get) (a c : Fin B.pts.length) :
    (B.pts.get a,B.pts.get c)∈B.pairs ↔ (a.val,c.val)∈S.links := by
  rw [m.marked]
  constructor
  · intro h
    obtain ⟨p,pm,link⟩ := List.mem_filterMap.mp h
    obtain ⟨aa,cc⟩ := lookup_eq.mp link
    obtain ⟨ha,ea⟩ := List.getElem?_eq_some_iff.mp aa
    obtain ⟨hc,ec⟩ := List.getElem?_eq_some_iff.mp cc
    have av : p.1=a.val := congrArg Fin.val (inj (show B.pts.get ⟨p.1,ha⟩=B.pts.get a from ea))
    have cv : p.2=c.val := congrArg Fin.val (inj (show B.pts.get ⟨p.2,hc⟩=B.pts.get c from ec))
    have eq : p=(a.val,c.val) := Prod.ext av cv
    rwa [←eq]
  · intro h
    exact List.mem_filterMap.mpr ⟨(a.val,c.val),h,lookup_eq.mpr
      ⟨List.getElem?_eq_getElem a.prop,List.getElem?_eq_getElem c.prop⟩⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ForestFootprint

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ForestFootprint.start_matches
