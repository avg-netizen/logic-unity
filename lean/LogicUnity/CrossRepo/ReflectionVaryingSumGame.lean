import LogicUnity.CrossRepo.ReflectionTaggedSumGame

/-! Finite games compose over arbitrary ordered sums of varying fibers.
A local history contains all played coordinates of its own fiber;
histories in different fibers need not have equal lengths. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.VaryingSumGame

open TaggedSumGame

structure Pos {I : Type*} (U : I → Type*) where
  idx : I
  val : U idx

instance {I : Type*} {U : I → Type*} [LT I] [∀ i, LT (U i)] : LT (Pos U) where
  lt x y := x.idx<y.idx ∨ ∃ eq : x.idx=y.idx, eq ▸ x.val < y.val

@[simp] theorem mk_inj {I : Type*} {U : I → Type*} {i : I} (a b : U i) :
    Pos.mk i a=Pos.mk i b ↔ a=b := by simp

theorem mk_lt {I : Type*} {U : I → Type*} [LT I] [∀ i, LT (U i)]
    {i j : I} {a : U i} {b : U j} :
    Pos.mk i a<Pos.mk j b ↔ i<j ∨ ∃ eq : i=j, eq ▸ a < b := Iff.rfl

def rows {I : Type*} {U : I → Type*} (R : ∀ i, List (U i) → ℕ → Prop)
    (xs : List (Pos U)) (l : ℕ) : Prop :=
  ∃ i, ∃ ys : List (U i), xs=ys.map (Pos.mk i) ∧ R i ys l

private theorem inject_pos_map {I : Type*} {W : I → Type*} (i : I) :
    Function.Injective (List.map (Pos.mk i : W i → Pos W)) :=
  List.map_injective_iff.mpr (fun _ _ e => (mk_inj _ _).mp e)

section
variable {I : Type*} [LinearOrder I] {U V : I → Type*} [∀ i, LT (U i)] [∀ i, LT (V i)]
variable {R : ∀ i, List (U i) → ℕ → Prop} {S : ∀ i, List (V i) → ℕ → Prop}

structure Hist (d n : ℕ) (a : Fin n → Pos U) (b : Fin n → Pos V) where
  arity : I → ℕ
  left : ∀ i, Fin (arity i) → U i
  right : ∀ i, Fin (arity i) → V i
  games : ∀ i, Game (R i) (S i) d (left i) (right i)
  matchAt : ∀ j, ∀ i, (a j).idx=i →
    ∃ k, a j=Pos.mk i (left i k) ∧ b j=Pos.mk i (right i k)

omit [LinearOrder I] in
theorem Hist.idx {d n : ℕ} {a : Fin n → Pos U} {b : Fin n → Pos V}
    (h : Hist (R:=R) (S:=S) d n a b) (j : Fin n) : (a j).idx=(b j).idx := by
  obtain ⟨_,_,eq⟩ := h.matchAt j (a j).idx rfl
  exact (congrArg Pos.idx eq).symm

theorem Hist.atomic {d n : ℕ} {a : Fin n → Pos U} {b : Fin n → Pos V}
    (h : Hist (R:=R) (S:=S) d n a b) : Atomic (rows R) (rows S) a b := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro u v
    obtain ⟨k,ak,bk⟩ := h.matchAt u (a u).idx rfl
    by_cases iv : (a v).idx=(a u).idx
    · obtain ⟨j,aj,bj⟩ := h.matchAt v _ iv
      rw [ak,bk,aj,bj,mk_inj,mk_inj]
      exact (h.games _).atomic.1 k j
    · exact iff_of_false (fun e => iv ((congrArg Pos.idx e).symm))
        (fun e => iv ((h.idx v).trans ((congrArg Pos.idx e).symm.trans (h.idx u).symm)))
  · intro u v
    obtain ⟨k,ak,bk⟩ := h.matchAt u (a u).idx rfl
    by_cases iv : (a v).idx=(a u).idx
    · obtain ⟨j,aj,bj⟩ := h.matchAt v _ iv
      rw [ak,bk,aj,bj,mk_lt,mk_lt]
      simpa using (h.games _).atomic.2.1 k j
    · obtain ⟨j,aj,bj⟩ := h.matchAt v (a v).idx rfl
      rw [ak,bk,aj,bj,mk_lt,mk_lt]
      simp [show ¬ (a u).idx=(a v).idx from Ne.symm iv]
  · intro m l ids
    have ho (i : I) (same : ∀ j, (a (ids j)).idx=i) :
        ∃ f : Fin m → Fin (h.arity i),
          List.ofFn (a ∘ ids)=(List.ofFn (h.left i ∘ f)).map (Pos.mk i) ∧
          List.ofFn (b ∘ ids)=(List.ofFn (h.right i ∘ f)).map (Pos.mk i) := by
      choose f aa bb using fun j => h.matchAt (ids j) i (same j)
      exact ⟨f,by rw [List.map_ofFn]; exact congrArg List.ofFn (funext aa),
        by rw [List.map_ofFn]; exact congrArg List.ofFn (funext bb)⟩
    constructor
    · rintro ⟨i,xs,ex,rx⟩
      have same (j : Fin m) : (a (ids j)).idx=i := by
        have mem : a (ids j) ∈ xs.map (Pos.mk i) := ex ▸ List.mem_ofFn.mpr ⟨j,rfl⟩
        obtain ⟨p,_,e⟩ := List.mem_map.mp mem
        exact (congrArg Pos.idx e).symm
      obtain ⟨f,aa,bb⟩ := ho i same
      have eq := inject_pos_map i (ex.symm.trans aa)
      exact ⟨i,_,bb,((h.games i).atomic.2.2 m l f).mp (eq ▸ rx)⟩
    · rintro ⟨i,xs,ex,rx⟩
      have same (j : Fin m) : (a (ids j)).idx=i := by
        have mem : b (ids j) ∈ xs.map (Pos.mk i) := ex ▸ List.mem_ofFn.mpr ⟨j,rfl⟩
        obtain ⟨p,_,e⟩ := List.mem_map.mp mem
        exact (h.idx (ids j)).trans (congrArg Pos.idx e).symm
      obtain ⟨f,aa,bb⟩ := ho i same
      have eq := inject_pos_map i (ex.symm.trans bb)
      exact ⟨i,_,aa,((h.games i).atomic.2.2 m l f).mpr (eq ▸ rx)⟩

private theorem game_cast {X Y : Type*} [LT X] [LT Y]
    {R : List X → ℕ → Prop} {S : List Y → ℕ → Prop} {d p q : ℕ}
    {a : Fin q → X} {b : Fin q → Y} (eq : p=q) (g : Game R S d a b) :
    Game R S d (fun k : Fin p => a (Fin.cast eq k)) (fun k : Fin p => b (Fin.cast eq k)) := by
  subst p
  exact g

/-- Append a matched pair in exactly one history. -/
def Hist.extend {d n : ℕ} {a : Fin n → Pos U} {b : Fin n → Pos V}
    (h : Hist (R:=R) (S:=S) (d+1) n a b) (i : I) (x : U i) (y : V i)
    (g : Game (R i) (S i) d (Fin.snoc (h.left i) x) (Fin.snoc (h.right i) y)) :
    Hist (R:=R) (S:=S) d (n+1) (Fin.snoc a (Pos.mk i x)) (Fin.snoc b (Pos.mk i y)) := by
  classical
  let sz : I → ℕ := fun j => if j=i then h.arity j+1 else h.arity j
  let lx : Fin (h.arity i+1) → U i := Fin.snoc (h.left i) x
  let ry : Fin (h.arity i+1) → V i := Fin.snoc (h.right i) y
  let lf (j : I) : Fin (sz j) → U j := by
    by_cases e : j=i
    · subst j
      exact fun k => lx (Fin.cast (by simp [sz]) k)
    · exact fun k => h.left j (Fin.cast (by simp [sz,e]) k)
  let rt (j : I) : Fin (sz j) → V j := by
    by_cases e : j=i
    · subst j
      exact fun k => ry (Fin.cast (by simp [sz]) k)
    · exact fun k => h.right j (Fin.cast (by simp [sz,e]) k)
  have lif : lf i = fun k => lx (Fin.cast (by simp [sz]) k) := by
    funext k; simp [lf]
  have rif : rt i = fun k => ry (Fin.cast (by simp [sz]) k) := by
    funext k; simp [rt]
  have szif : sz i=h.arity i+1 := by simp [sz]
  refine ⟨sz,lf,rt,?_,?_⟩
  · intro j
    by_cases e : j=i
    · subst j
      rw [lif,rif]
      exact game_cast szif g
    · have castEq : sz j=h.arity j := by simp [sz,e]
      have lfo : lf j = fun k => h.left j (Fin.cast castEq k) := by funext k; simp [lf,e]
      have rfo : rt j = fun k => h.right j (Fin.cast castEq k) := by funext k; simp [rt,e]
      rw [lfo,rfo]
      exact game_cast castEq (h.games j).weaken
  · intro j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · intro q eq
      simp only [Fin.snoc_last] at eq ⊢
      change i=q at eq
      subst q
      refine ⟨Fin.cast szif.symm (Fin.last (h.arity i)),?_,?_⟩
      · rw [lif]; simp [lx]
      · rw [rif]; simp [ry]
    · intro q eq
      simp only [Fin.snoc_castSucc] at eq ⊢
      obtain ⟨v,av,bv⟩ := h.matchAt k q eq
      by_cases e : q=i
      · rcases e with rfl
        refine ⟨Fin.cast szif.symm v.castSucc,?_,?_⟩
        · rw [lif]; simpa [lx] using av
        · rw [rif]; simpa [ry] using bv
      · let castEq : sz q=h.arity q := by simp [sz,e]
        refine ⟨Fin.cast castEq.symm v,?_,?_⟩
        · simpa [lf,e] using av
        · simpa [rt,e] using bv

theorem Hist.game {d n : ℕ} {a : Fin n → Pos U} {b : Fin n → Pos V}
    (h : Hist (R:=R) (S:=S) d n a b) : Game (rows R) (rows S) d a b := by
  induction d generalizing n with
  | zero => exact h.atomic
  | succ d ih =>
    refine ⟨h.atomic,?_,?_⟩
    · rintro ⟨i,x⟩
      obtain ⟨y,g⟩ := (h.games i).2.1 x
      exact ⟨⟨i,y⟩,ih (h.extend i x y g)⟩
    · rintro ⟨i,y⟩
      obtain ⟨x,g⟩ := (h.games i).2.2 y
      exact ⟨⟨i,x⟩,ih (h.extend i x y g)⟩

theorem unpointed {d : ℕ}
    (games : ∀ i, Game (R i) (S i) d Fin.elim0 Fin.elim0) :
    Game (rows R) (rows S) d Fin.elim0 Fin.elim0 :=
  Hist.game ⟨fun _ => 0,fun _ => Fin.elim0,fun _ => Fin.elim0,games,
    fun j => Fin.elim0 j⟩

end
end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.VaryingSumGame

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.VaryingSumGame.unpointed
