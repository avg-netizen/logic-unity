import LogicUnity.Lanes.AstraA8.HistorySparseWorld

/-! Restrict the domain of a read to the names that actually occur in its
current test. Descendants of that read inherit the same external support. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
variable {Γ : List ℕ} {B D : Pat} {i n m : ℕ} {f g : ℕ→ℕ} {L : ℕ→Prop}

def Keep (Γ : List ℕ) (n : ℕ) (B : Pat) (L : ℕ→Prop) (f : ℕ→ℕ) (x : ℕ) :=
  L x ∧ Names Γ (n+1) (B.map (mapRow f)) (f x)

theorem Ren.keep (F : Ren i n L f) :
    Ren i n (Keep Γ n B L f) f := by
  refine ⟨F.baseLen,F.le,?_,F.fix,?_,F.shift,fun a b=>F.lt a.1 b.1⟩
  · intro x lo
    exact ⟨F.small _ lo,.inl (by rwa [F.fix _ lo])⟩
  intro x hi
  refine ⟨F.high _ hi,.inr (.inr (.inl ?_))⟩
  rw [F.shift _ hi]
  have := F.le
  omega

theorem mapped_keep (h : OnRows L B) : OnRows (Keep Γ n B L f) B := by
  intro t mt x mx
  exact ⟨h _ mt _ mx,.inr (.inr (.inr ⟨mapRow f t,List.mem_map_of_mem mt,List.mem_map_of_mem mx⟩))⟩

theorem SparseMove.ren_comp (a : SparseMove Γ (n+1) (B.map (mapRow f)) g)
    (e : m+1=g (n+1)) (F : Ren i n L f) : Ren i m (Keep Γ n B L f) (g∘f) := by
  have z := a.nonshrinking
  have y := F.le
  refine ⟨F.baseLen,by omega,(Ren.keep (Γ:=Γ) (B:=B) F).small,
    fun x hx=>by simp only [Function.comp_apply,F.fix x hx,a.fix x hx],
    (Ren.keep (Γ:=Γ) (B:=B) F).high,?_,fun x y lt=>a.lt x.2 y.2 (F.lt x.1 y.1 lt)⟩
  intro x hx
  rw [Function.comp_apply,F.shift x hx,show x+(n-i)=n+1+(x-i-1) by omega,a.tail,←e]
  omega

/-- A descendant read may use more internally generated addresses, but
every used external name must belong to the original supported domain. -/
theorem SparseMove.inherit (a : SparseMove Γ (n+1) (B.map (mapRow f)) g)
    (h : OnRows (Keep Γ n B L f) D) : SparseMove Γ (n+1) (D.map (mapRow f)) g := by
  have incl : ∀ x, Names Γ (n+1) (D.map (mapRow f)) x → Names Γ (n+1) (B.map (mapRow f)) x := by
    rintro x (lo|s|hi|⟨t,mt,mx⟩)
    · exact .inl lo
    · exact .inr (.inl s)
    · exact .inr (.inr (.inl hi))
    obtain ⟨u,mu,rfl⟩ := List.mem_map.mp mt
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp mx
    exact (h u mu y my).2
  refine ⟨a.positive,a.nonshrinking,a.fix,a.tail,?_⟩
  intro x y hx hy lt
  exact a.lt (incl _ hx) (incl _ hy) lt

#print axioms Ren.keep
#print axioms SparseMove.ren_comp
#print axioms SparseMove.inherit
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse
