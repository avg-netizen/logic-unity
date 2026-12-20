import LogicUnity.CrossRepo.ImageCoreCofinalLift

/-!
# Lexicographically least positive realizations

Each unprescribed coordinate of a least realization is protected by
its own finite diagram. Every positive map on that diagram fixing the
points below the coordinate must send it weakly up. Hence that coordinate
cannot reach past the diagram, and no nontrivial row starting there can
have its roof above the diagram, even if the pivot was never prescribed.
-/

namespace LogicUnity.CrossRepo.ImageCoreCofinalLift

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse
open ImageCorePosCollapseAndTruncation ImageCoreBlocks

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable {a b c d p q r t x y z : Ω} {zs : List Ω} {l : ℕ}
variable {F G H W : Finset Ω} {f g : Ω → Ω}

def LexLeast (F : Finset Ω) (P : (Ω → Ω) → Prop) (f : Ω → Ω) : Prop :=
  P f ∧ ∀ x ∈ F, ∀ g, P g → (∀ y ∈ F, y < x → g y = f y) → f x ≤ g x

theorem exists_lex (F : Finset Ω) (P : (Ω → Ω) → Prop) (ne : ∃ f, P f) :
    ∃ f, LexLeast F P f := by
  classical
  induction F using Finset.induction_on_min generalizing P with
  | empty =>
    obtain ⟨f,p⟩ := ne
    exact ⟨f,p,by simp⟩
  | insert x F h ih =>
    let S := {y | ∃ f, P f ∧ f x = y}
    have hs : S.Nonempty := by
      obtain ⟨g,k⟩ := ne
      exact ⟨g x,g,k,rfl⟩
    let y := wellFounded_lt.min S hs
    obtain ⟨f,⟨k,e⟩,u⟩ := ih (fun g => P g ∧ g x = y) (wellFounded_lt.min_mem S hs)
    refine ⟨f,k,?_⟩
    intro t ht g hg v
    rcases Finset.mem_insert.mp ht with rfl|t'
    · rw [e]
      exact wellFounded_lt.min_le (s:=S) ⟨g,hg,rfl⟩
    exact u _ t' _ ⟨hg,(v x (Finset.mem_insert_self _ _) (h _ t')).trans e⟩
      (fun z hz => v z (Finset.mem_insert_of_mem hz))

theorem exists_lex_pos (d : Ω) (F : Finset Ω) : ∃ f, LexLeast F (PosCopy d F) f :=
  exists_lex F _ ⟨id,posCopy_id d F⟩

/-- The finite set itself prevents downward motion of a tested point. -/
def Locked (W : Finset Ω) (p : Ω) : Prop :=
  p ∈ W ∧ ∀ g, PosCopy p W g → p ≤ g p

/-- Each free coordinate of a least positive copy is locked, simultaneously
on the one image set. -/
theorem lex_locked (k : LexLeast F (PosCopy d F) f) (hx : x ∈ F) (dx : d ≤ x) :
    Locked (F.image f) (f x) := by
  classical
  have sub (z) (hz : z ∈ F) := Finset.mem_image_of_mem f hz
  refine ⟨sub _ hx,?_⟩
  intro g hg
  have e (z) (hz : z ∈ F) (zx : z < x) : (g ∘ f) z = f z :=
    hg.2.1 _ (sub _ hz) (k.1.1 _ hz _ hx zx)
  apply k.2 _ hx (g ∘ f) _ e
  refine ⟨fun _ i _ j u => hg.1 _ (sub _ i) _ (sub _ j) (k.1.1 _ i _ j u),
    fun z hz zd => (e _ hz (zd.trans_le dx)).trans (k.1.2.1 _ hz zd),?_⟩
  intro ys m t v
  have w := k.1.2.2 ys m t v
  rw [← List.map_map]
  apply hg.2.2 _ _ _ w
  intro q hq
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hq
  exact sub _ (t _ hr)

theorem lex_below (k : LexLeast F (PosCopy d F) f) (core : PosCoreI c) (dc : d ≤ c) :
    ∀ x ∈ F, f x < c := by
  classical
  by_contra! v
  let A := F.filter (fun x => c ≤ f x)
  have ne : A.Nonempty := by
    obtain ⟨x,hx,b⟩ := v
    exact ⟨x,Finset.mem_filter.mpr ⟨hx,b⟩⟩
  let x := A.min' ne
  obtain ⟨hx,hc⟩ := Finset.mem_filter.mp (A.min'_mem ne)
  have dx : d ≤ x := by
    by_contra! h
    exact h.not_ge (dc.trans (hc.trans_eq (k.1.2.1 _ hx h)))
  obtain ⟨g,hg,u⟩ := core (F.image f)
  have sub (z) (hz : z ∈ F) := Finset.mem_image_of_mem f hz
  have e (z) (hz : z ∈ F) (zx : z < x) : (g ∘ f) z = f z :=
    hg.2.1 _ (sub _ hz) (lt_of_not_ge fun ge =>
      zx.not_ge (A.min'_le _ (Finset.mem_filter.mpr ⟨hz,ge⟩)))
  have j := posCopy_comp le_rfl k.1 sub (posCopy_mono_param dc hg)
  exact (u _ (sub _ hx)).not_ge (hc.trans (k.2 _ hx _ j e))

theorem Locked.no_reach (h : Locked W p) (b : ∀ y ∈ W, y < z) : ¬ Reach p z := by
  intro r
  obtain ⟨g,k,u⟩ := r.2 W b
  exact (u p h.1).not_ge (h.2 g k)

theorem Locked.no_triple (h : Locked W p) (b : ∀ y ∈ W, y < z) (q : Ω) :
    ¬ Fact [p,q,z] 1 := by
  intro t
  obtain ⟨pq,qz⟩ := triple_shape t
  have e : ∀ y ∈ insert q W, y < z := by
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | v
    exacts [qz,b _ v]
  obtain ⟨g,u,w,_⟩ := (triple_iff pq qz).mp t _ (Finset.mem_insert_self _ _) e
  have down := (u.1 _ (Finset.mem_insert_of_mem h.1) _ (Finset.mem_insert_self _ _) pq).trans_eq w
  exact down.not_ge (h.2 g (posCopy_mono_subset u (Finset.subset_insert q W)))

def Ended (F : Finset Ω) (f : Ω → Ω) : Prop :=
  ∀ x ∈ F, ∀ z, (∀ y ∈ F, f y < z) → ∀ q, ¬ Fact [f x,q,z] 1

theorem lex_ended (k : LexLeast F (PosCopy d F) f) (u : ∀ x ∈ F, d ≤ x) :
    Ended F f := by
  classical
  intro x hx z hz
  apply (lex_locked k hx (u _ hx)).no_triple
  intro y hy
  obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hy
  exact hz t ht


/-- A point below a positive core which has any locking witness already
has one wholly below the core. -/
theorem Locked.inside (h : Locked W p) (k : PosCoreI d) (v : p < d) :
    ∃ H : Finset Ω, Locked H p ∧ ∀ x ∈ H, x < d := by
  classical
  obtain ⟨f,u,t⟩ := k W
  have sub (y) (hy : y ∈ W) := Finset.mem_image_of_mem f hy
  have e := u.2.1 _ h.1 v
  refine ⟨W.image f,⟨by rw [← e]; exact sub _ h.1,?_⟩,?_⟩
  · intro g hg
    have l := h.2 (g ∘ f) (posCopy_comp v.le u sub hg)
    simpa only [Function.comp_apply,e] using l
  intro y hy
  obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hy
  exact t z hz

theorem Locked.bound (h : Locked W p) (k : PosCoreI d) (v : p < d) :
    ∃ b < d, p ≤ b ∧ ∀ z, b < z → ¬ Reach p z ∧ ∀ q, ¬ Fact [p,q,z] 1 := by
  obtain ⟨H,e,u⟩ := h.inside k v
  have ne : H.Nonempty := ⟨p,e.1⟩
  refine ⟨_,u _ (H.max'_mem ne),H.le_max' _ e.1,?_⟩
  intro z bz
  have t (x) (hx : x ∈ H) := (H.le_max' _ hx).trans_lt bz
  exact ⟨e.no_reach t,e.no_triple t⟩

theorem Locked.no_escape (h : Locked W p) (k : PosCoreI d) (v : p < d) :
    ¬ EscapeAt d p := by
  rintro ⟨xs,l,_,e,r,s,_⟩
  obtain ⟨b,hb,_,u⟩ := h.bound k v
  obtain ⟨z,_,bz,t⟩ := r.above hb
  obtain ⟨w,rfl⟩ := List.head?_eq_some_iff.mp e
  have n := s.1
  have m := s.2
  have y := pivot_triple t (by simp only [List.length_append,List.length_singleton] at n ⊢; omega) (c:=z) List.getLast?_concat
  exact (u z bz).2 _ y

/-- A least realization fixing the low parameters automatically ends
every high row at or before its own last point. -/
theorem ended_over (k : PosCoreI d) (b : Ω) (v : b < d)
    (low : ∀ x ∈ F, x < d) (high : ∀ x ∈ G, d ≤ x) :
    ∃ f, PosCopy d (F ∪ G) f ∧ (∀ x ∈ G, b < f x ∧ f x < d) ∧ Ended G f ∧
      ∀ x ∈ G, Locked ((insert b (F ∪ G)).image f) (f x) := by
  classical
  let H := insert b (F ∪ G)
  have sub : F ∪ G ⊆ H := Finset.subset_insert _ _
  have subG : G ⊆ H := Finset.subset_union_right.trans sub
  obtain ⟨f,m⟩ := exists_lex_pos d H
  have bound := lex_below m k le_rfl
  have fix := m.1.2.1 b (Finset.mem_insert_self _ _) v
  have lock (x) (hx : x ∈ G) := lex_locked m (subG hx) (high _ hx)
  refine ⟨f,posCopy_mono_subset m.1 sub,?_,?_,lock⟩
  · intro x hx
    exact ⟨fix.symm.trans_lt (m.1.1 b (Finset.mem_insert_self _ _) _ (subG hx)
      (v.trans_le (high _ hx))),bound _ (subG hx)⟩
  intro x hx z t
  apply (lock x hx).no_triple
  intro y hy
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
  have w (u : q < d) := (m.1.1 q hq x (subG hx) (u.trans_le (high _ hx))).trans (t x hx)
  rcases Finset.mem_insert.mp hq with rfl|h'
  · exact w v
  rcases Finset.mem_union.mp h' with a|a
  exacts [w (low _ a),t _ a]

theorem ended_positive (k : PosCoreI d) (b : Ω) (v : b < d) (high : ∀ x ∈ G, d ≤ x) :
    ∃ f, PosCopy d G f ∧ (∀ x ∈ G, b < f x ∧ f x < d) ∧ Ended G f := by
  obtain ⟨f,m,w,h,_⟩ := ended_over (F:=∅) k b v (by simp) high
  exact ⟨f,by simpa using m,w,h⟩

end LogicUnity.CrossRepo.ImageCoreCofinalLift

#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.lex_locked
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.lex_below
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.Locked.no_escape
#print axioms LogicUnity.CrossRepo.ImageCoreCofinalLift.ended_over
