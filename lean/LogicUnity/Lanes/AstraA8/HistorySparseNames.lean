import LogicUnity.Lanes.AstraA8.HistoryGapTransport

/-! Context moves on literal names only. Such an action may compress an
unused gap, while remaining ordered on all names tested by the block. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
variable {Γ : List ℕ} {B D : Pat} {i j x y : ℕ} {f g : ℕ→ℕ}

def Names (Γ : List ℕ) (i : ℕ) (D : Pat) (x : ℕ) :=
  x≤2 ∨ x∈Γ ∨ i≤x ∨ ∃ t∈D,x∈t.1

theorem Names.pre (m : B<+:D) : Names Γ i B x → Names Γ i D x := by
  rintro (a|a|a|⟨t,mt,mx⟩)
  · exact .inl a
  · exact .inr (.inl a)
  · exact .inr (.inr (.inl a))
  exact .inr (.inr (.inr ⟨t,m.subset mt,mx⟩))

structure SparseMove (Γ : List ℕ) (i : ℕ) (D : Pat) (f : ℕ→ℕ) : Prop where
  positive : (3 ≤ i)
  nonshrinking : (i ≤ f i)
  fix : ∀ x, x≤2 → f x=x
  tail : ∀ d, f (i+d)=f i+d
  lt : ∀ {x y}, Names Γ i D x → Names Γ i D y → x<y → f x<f y

theorem SparseMove.ren (m : SparseMove Γ i D f) :
    Ren (i-1) (f i-1) (Names Γ i D) f :=
  ⟨by have := m.positive;omega,by have := m.nonshrinking;omega,fun _ h=>.inl h,m.fix,
    fun _ h=>.inr (.inr (.inl (by omega))),by
      intro x hx
      obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i≤x by omega)
      rw [m.tail]
      have := m.nonshrinking
      have := m.positive
      omega,m.lt⟩

/-- A literal affine-tail action can be used directly on its actual
support. No completion by a total increasing map is required. -/
theorem SparseMove.ofRen {L : ℕ→Prop} {n : ℕ} (a : Ren (i-1) n L f)
    (positive : 3 ≤ i) (saved : ∀ x∈Γ,L x) (rows : OnRows L D) :
    SparseMove Γ i D f := by
  have h := a.le
  have e : f i=n+1 := by rw [a.shift _ (by omega)];omega
  refine ⟨positive,by rw [e];omega,a.fix,?_,?_⟩
  · intro d
    rw [a.shift _ (by omega),e]
    omega
  have support : ∀ x, Names Γ i D x → L x := by
    rintro x (lo|m|hi|⟨t,mt,mx⟩)
    · exact a.small _ lo
    · exact saved _ m
    · exact a.high _ (by omega)
    exact rows _ mt _ mx
  intro x y sx sy lt
  exact a.lt (support _ sx) (support _ sy) lt

theorem SparseMove.transports (m : SparseMove Γ i D f) (h : Names Γ i D x) :
    Names (Γ.map f) (f i) (D.map (mapRow f)) (f x) := by
  rcases h with lo|saved|hi|⟨t,mt,mx⟩
  · exact .inl (by rwa [m.fix _ lo])
  · exact .inr (.inl (List.mem_map_of_mem saved))
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact .inr (.inr (.inl (by rw [m.tail];omega)))
  exact .inr (.inr (.inr ⟨mapRow f t,List.mem_map_of_mem mt,List.mem_map_of_mem mx⟩))

theorem SparseMove.pre (m : SparseMove Γ i D f) (s : B<+:D) : SparseMove Γ i B f :=
  ⟨m.positive,m.nonshrinking,m.fix,m.tail,fun a b=>m.lt (Names.pre s a) (Names.pre s b)⟩

theorem SparseMove.identity (hi : 3 ≤ i) : SparseMove Γ i D id :=
  ⟨hi,le_rfl,fun _ _=>rfl,fun _=>rfl,fun _ _ h=>h⟩

theorem SparseMove.total (m : Move i f) (hi : 3 ≤ i) : SparseMove Γ i D f :=
  ⟨hi,m.mono.id_le _,m.fix,m.add,fun _ _ h=>m.mono h⟩

theorem SparseMove.comp (a : SparseMove Γ i D f)
    (b : SparseMove (Γ.map f) (f i) (D.map (mapRow f)) g) : SparseMove Γ i D (g∘f) :=
  ⟨a.positive,a.nonshrinking.trans b.nonshrinking,fun x hx=>by simp only [Function.comp_apply,a.fix _ hx,b.fix _ hx],
    fun d=>by simp only [Function.comp_apply,a.tail,b.tail],
    fun ax ay lt=>b.lt (a.transports ax) (a.transports ay) (a.lt ax ay lt)⟩

/-- A map tested at the leading block can also test the next block,
where the leading cut is now a saved name. -/
theorem SparseMove.after (m : SparseMove Γ i (B++D) f) (le : i≤j) :
    SparseMove (i::Γ) j D f := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  refine ⟨by have := m.positive;omega,by rw [m.tail];have := m.nonshrinking;omega,m.fix,
    fun n=>by rw [Nat.add_assoc,m.tail,m.tail,Nat.add_assoc],?_⟩
  have incl : ∀ x, Names (i::Γ) (i+d) D x → Names Γ i (B++D) x := by
    rintro x (l|s|r|⟨t,mt,mx⟩)
    · exact .inl l
    · rcases List.mem_cons.mp s with rfl|s
      · exact .inr (.inr (.inl le_rfl))
      exact .inr (.inl s)
    · exact .inr (.inr (.inl (by omega)))
    exact .inr (.inr (.inr ⟨t,List.mem_append_right _ mt,mx⟩))
  intro x y hx hy h
  exact m.lt (incl _ hx) (incl _ hy) h

theorem Clear.sparse_map (c : History.Clear Γ i D) (m : SparseMove Γ i D f) :
    History.Clear (Γ.map f) (f i) (D.map (mapRow f)) := by
  intro r mr y my
  obtain ⟨t,mt,rfl⟩ := List.mem_map.mp mr
  obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
  have sx : Names Γ i D x := .inr (.inr (.inr ⟨t,mt,mx⟩))
  rcases c _ mt _ mx with lo|saved|hi|⟨after,neq⟩
  · exact .inl (by rwa [m.fix _ lo])
  · exact .inr (.inl (List.mem_map_of_mem saved))
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hi
    exact .inr (.inr (.inl (by rw [m.tail];omega)))
  refine .inr (.inr (.inr ⟨?_,?_⟩))
  · intro z mz
    obtain ⟨a,ma,rfl⟩ := List.mem_map.mp mz
    exact m.lt (.inr (.inl ma)) sx (after _ ma)
  have has (k : ℕ) (mk : k∈t.1) : Names Γ i D k := .inr (.inr (.inr ⟨t,mt,mk⟩))
  have head : Names Γ i D (hd t) := by
    unfold hd
    cases e : t.1 with
    | nil => exact .inl (by decide)
    | cons a T => exact has a (by rw [e];simp)
  have source : Names Γ i D (src t) := by
    unfold src cutLo fromEnd
    split <;> rename_i w
    all_goals
      first
      | by_cases m : t.1.length-3<t.1.length
        · rw [List.getD_eq_getElem _ _ m]; exact has _ (List.getElem_mem _)
        rw [List.getD_eq_default _ _ (by omega)];exact .inl (by decide)
      | by_cases m : t.1.length-(t.2+2)<t.1.length
        · rw [List.getD_eq_getElem _ _ m]; exact has _ (List.getElem_mem _)
        rw [List.getD_eq_default _ _ (by omega)];exact .inl (by decide)
  rw [m.ren.src t head]
  rcases lt_or_gt_of_ne neq with h|h
  · exact (m.lt sx source h).ne
  exact (m.lt source sx h).ne.symm

#print axioms SparseMove.ren
#print axioms SparseMove.ofRen
#print axioms SparseMove.comp
#print axioms SparseMove.after
#print axioms Clear.sparse_map
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
