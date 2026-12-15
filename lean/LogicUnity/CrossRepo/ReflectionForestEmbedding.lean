import LogicUnity.CrossRepo.ReflectionForestFootprint

/-! Exact induced embeddings of finite pair footprints, including
the prohibition on accidental new endpoint pairs. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ForestEmbedding
open ForestFootprint

structure Embed (A B : Shape) where
  fn : ℕ → ℕ
  bound : ∀ i < A.size, fn i < B.size
  mono : ∀ i j, i < j → j < A.size → fn i < fn j
  edge : ∀ i < A.size, ∀ j < A.size, (i,j)∈A.links ↔ (fn i,fn j)∈B.links

def refl (A : Shape) : Embed A A :=
  ⟨id,fun _ h => h,fun _ _ h _ => h,fun _ _ _ _ => Iff.rfl⟩

def trans {A B C : Shape} (f : Embed A B) (g : Embed B C) : Embed A C :=
  ⟨g.fn ∘ f.fn,fun i hi => g.bound _ (f.bound i hi),
    fun i j ij hj => g.mono _ _ (f.mono i j ij hj) (f.bound j hj),
    fun i hi j hj => (f.edge i hi j hj).trans (g.edge _ (f.bound i hi) _ (f.bound j hj))⟩

def empty (A : Shape) : Embed emptyShape A :=
  ⟨fun _ => 0,fun _ h => (Nat.not_lt_zero _ h).elim,
    fun _ _ _ h => (Nat.not_lt_zero _ h).elim,
    fun _ h _ _ => (Nat.not_lt_zero _ h).elim⟩

theorem append_left {A B : Shape} {i j : ℕ} (hi : i < A.size) (_hj : j < A.size) :
    (i,j)∈(append A B).links ↔ (i,j)∈A.links := by
  constructor
  · intro m
    rcases List.mem_append.mp m with l|r
    · exact l
    · obtain ⟨⟨a,b⟩,_,eq⟩ := List.mem_map.mp r
      have e : A.size+a=i := congrArg Prod.fst eq
      omega
  · exact List.mem_append_left _

theorem append_right {A B : Shape} (ab : Bounded A) {i j : ℕ} :
    (A.size+i,A.size+j)∈(append A B).links ↔ (i,j)∈B.links := by
  constructor
  · intro m
    rcases List.mem_append.mp m with l|r
    · have h := (ab _ l).2
      omega
    · obtain ⟨⟨a,b⟩,hm,eq⟩ := List.mem_map.mp r
      have e : A.size+a=A.size+i := congrArg Prod.fst eq
      have f : A.size+b=A.size+j := congrArg Prod.snd eq
      have x : a=i := by omega
      have y : b=j := by omega
      rwa [←x,←y]
  · intro h
    exact List.mem_append_right _ (List.mem_map.mpr ⟨(i,j),h,rfl⟩)

theorem append_no_cross {A B : Shape} (ab : Bounded A) {i j : ℕ}
    (h : (i < A.size ∧ A.size ≤ j) ∨ (j < A.size ∧ A.size ≤ i)) :
    (i,j)∉(append A B).links := by
  intro mem
  rcases List.mem_append.mp mem with l|r
  · have b := ab _ l
    omega
  · obtain ⟨⟨a,b⟩,_,eq⟩ := List.mem_map.mp r
    have e : A.size+a=i := congrArg Prod.fst eq
    have f : A.size+b=j := congrArg Prod.snd eq
    omega

def skipLeft {A B : Shape} (ab : Bounded A) : Embed B (append A B) where
  fn i := A.size+i
  bound _ h := Nat.add_lt_add_left h _
  mono _ _ h _ := Nat.add_lt_add_left h _
  edge _ _ _ _ := (append_right ab).symm

def joinFn {A B C D : Shape} (f : Embed A C) (g : Embed B D) (i : ℕ) : ℕ :=
  if i < A.size then f.fn i else C.size+g.fn (i-A.size)

def join {A B C D : Shape} (a : Bounded A) (c : Bounded C) (f : Embed A C) (g : Embed B D) :
    Embed (append A B) (append C D) where
  fn := joinFn f g
  bound i hi := by
    change i < A.size+B.size at hi
    change joinFn f g i < C.size+D.size
    by_cases il : i < A.size
    · rw [joinFn,if_pos il]
      exact (f.bound _ il).trans_le (Nat.le_add_right _ _)
    · rw [joinFn,if_neg il]
      exact Nat.add_lt_add_left (g.bound _ (by omega)) _
  mono i j ij hj := by
    change j < A.size+B.size at hj
    by_cases jl : j < A.size
    · have il := ij.trans jl
      rw [joinFn,joinFn,if_pos il,if_pos jl]
      exact f.mono i j ij jl
    · rw [joinFn,joinFn,if_neg jl]
      by_cases il : i < A.size
      · rw [if_pos il]
        exact (f.bound _ il).trans_le (Nat.le_add_right _ _)
      · rw [if_neg il]
        exact Nat.add_lt_add_left (g.mono _ _ (by omega) (by omega)) _
  edge i hi j hj := by
    change i < A.size+B.size at hi
    change j < A.size+B.size at hj
    by_cases il : i < A.size <;> by_cases jl : j < A.size
    · rw [joinFn,joinFn,if_pos il,if_pos jl,append_left il jl,
        append_left (f.bound _ il) (f.bound _ jl)]
      exact f.edge _ il _ jl
    · rw [joinFn,joinFn,if_pos il,if_neg jl]
      exact iff_of_false (append_no_cross a (Or.inl ⟨il,Nat.le_of_not_gt jl⟩))
        (append_no_cross c (Or.inl ⟨f.bound _ il,Nat.le_add_right _ _⟩))
    · rw [joinFn,joinFn,if_neg il,if_pos jl]
      exact iff_of_false (append_no_cross a (Or.inr ⟨jl,Nat.le_of_not_gt il⟩))
        (append_no_cross c (Or.inr ⟨f.bound _ jl,Nat.le_add_right _ _⟩))
    · rw [joinFn,joinFn,if_neg il,if_neg jl,append_right c]
      have ie : A.size+(i-A.size)=i := by omega
      have je : A.size+(j-A.size)=j := by omega
      exact (show (i,j)∈(append A B).links ↔ (i-A.size,j-A.size)∈B.links by
        simpa only [ie,je] using (append_right (A:=A) (B:=B) a (i:=i-A.size) (j:=j-A.size))).trans
        (g.edge _ (by omega) _ (by omega))

theorem bracket_mem {A : Shape} {i j : ℕ} :
    (i,j)∈(bracket A).links ↔ (i=0 ∧ j=A.size+1) ∨
      ∃ a c, (a,c)∈A.links ∧ i=1+a ∧ j=1+c := by
  constructor
  · intro m
    rcases List.mem_cons.mp m with eq|h
    · exact Or.inl ⟨congrArg Prod.fst eq,congrArg Prod.snd eq⟩
    · obtain ⟨⟨a,c⟩,pm,e⟩ := List.mem_map.mp h
      exact Or.inr ⟨a,c,pm,(congrArg Prod.fst e).symm,(congrArg Prod.snd e).symm⟩
  · rintro (⟨rfl,rfl⟩|⟨a,c,p,rfl,rfl⟩)
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(a,c),p,rfl⟩)

def bracketFn {A B : Shape} (f : Embed A B) (i : ℕ) : ℕ :=
  if i=0 then 0 else if i=A.size+1 then B.size+1 else 1+f.fn (i-1)

theorem bracket_fn_inside {A B : Shape} (f : Embed A B) {i : ℕ} (lo : 0 < i) (hi : i < A.size+1) :
    bracketFn f i=1+f.fn (i-1) := by
  rw [bracketFn,if_neg (Nat.ne_of_gt lo),if_neg (Nat.ne_of_lt hi)]

theorem bracket_fn_mid {A B : Shape} (f : Embed A B) {i : ℕ} (lo : 0 < i) (hi : i < A.size+1) :
    0 < bracketFn f i ∧ bracketFn f i < B.size+1 := by
  rw [bracket_fn_inside f lo hi]
  have hb := f.bound (i-1) (by omega)
  omega

theorem bracket_fn_zero {A B : Shape} (f : Embed A B) {i : ℕ} (hi : i < A.size+2) :
    bracketFn f i=0 ↔ i=0 := by
  by_cases z : i=0
  · simp [z,bracketFn]
  · by_cases top : i=A.size+1
    · simp [top,bracketFn]
    · have p := bracket_fn_mid f (show 0 < i by omega) (show i < A.size+1 by omega)
      exact iff_of_false (Nat.ne_of_gt p.1) z

theorem bracket_fn_top {A B : Shape} (f : Embed A B) {i : ℕ} (hi : i < A.size+2) :
    bracketFn f i=B.size+1 ↔ i=A.size+1 := by
  by_cases z : i=0
  · simp [z,bracketFn]
  · by_cases top : i=A.size+1
    · simp [top,bracketFn]
    · have p := bracket_fn_mid f (show 0 < i by omega) (show i < A.size+1 by omega)
      exact iff_of_false (Nat.ne_of_lt p.2) top

def wrap {A B : Shape} (ab : Bounded A) (bb : Bounded B) (f : Embed A B) :
    Embed (bracket A) (bracket B) where
  fn := bracketFn f
  bound i hi := by
    change i < A.size+2 at hi
    change bracketFn f i < B.size+2
    by_cases z : i=0
    · simp [bracketFn,z]
    · by_cases top : i=A.size+1
      · simp [bracketFn,top]
      · have h := bracket_fn_mid f (show 0 < i by omega) (show i < A.size+1 by omega)
        omega
  mono i j ij hj := by
    change j < A.size+2 at hj
    by_cases z : i=0
    · rw [show bracketFn f i=0 from (bracket_fn_zero f (ij.trans hj)).mpr z]
      exact Nat.pos_of_ne_zero (fun h => (Nat.ne_of_gt (z ▸ ij)) ((bracket_fn_zero f hj).mp h))
    · by_cases top : j=A.size+1
      · rw [(bracket_fn_top f hj).mpr top]
        exact (bracket_fn_mid f (show 0 < i by omega) (top ▸ ij)).2
      · have ji : j < A.size+1 := by omega
        rw [bracket_fn_inside f (show 0 < i by omega) (ij.trans ji),
          bracket_fn_inside f (show 0 < j by omega) ji]
        exact Nat.add_lt_add_left (f.mono _ _ (by omega) (by omega)) _
  edge i hi j hj := by
    change i < A.size+2 at hi
    change j < A.size+2 at hj
    rw [bracket_mem,bracket_mem,bracket_fn_zero f hi,bracket_fn_top f hj]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨a,c,e,ie,je⟩
      have cb := (ab _ e).2
      have aA : a < A.size := (ab _ e).1.trans cb
      refine ⟨f.fn a,f.fn c,(f.edge _ aA _ cb).mp e,?_ ,?_⟩
      · rw [bracket_fn_inside f (show 0 < i by omega) (show i < A.size+1 by omega),
          show i-1=a by omega]
      · rw [bracket_fn_inside f (show 0 < j by omega) (show j < A.size+1 by omega),
          show j-1=c by omega]
    · rintro ⟨a,c,e,ie,je⟩
      obtain ⟨lt,cb⟩ := bb _ e
      have h1 : i≠0 := by intro h; rw [(bracket_fn_zero f hi).mpr h] at ie; omega
      have h2 : j≠0 := by intro h; rw [(bracket_fn_zero f hj).mpr h] at je; omega
      have h3 : i≠A.size+1 := by intro h; rw [(bracket_fn_top f hi).mpr h] at ie; omega
      have h4 : j≠A.size+1 := by intro h; rw [(bracket_fn_top f hj).mpr h] at je; omega
      rw [bracket_fn_inside f (show 0 < i by omega) (show i < A.size+1 by omega)] at ie
      rw [bracket_fn_inside f (show 0 < j by omega) (show j < A.size+1 by omega)] at je
      refine ⟨i-1,j-1,(f.edge _ (by omega) _ (by omega)).mpr ?_,by omega,by omega⟩
      rwa [show f.fn (i-1)=a by omega,show f.fn (j-1)=c by omega]

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ForestEmbedding

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ForestEmbedding.join
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.ForestEmbedding.wrap
