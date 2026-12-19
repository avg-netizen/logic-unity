import LogicUnity.CrossRepo.RealizeDirectCuts

/-!
# Intrinsic block positions in the algebraic limit

A level and a point determine a slot. Two names determine the same slot
exactly when they have the same level and the same restriction there.
Every slot occurs and the slots at a given level form an interval.
-/

namespace LogicUnity.CrossRepo.RealizeDirect
open RealizeLaverLimit Filter

open RealizeOrderLimit RealizeDyadicSlots

theorem pairs {A B X Y Z : Type*} {d : ℕ → A → A} {e : ℕ → B → B}
    {l : ℕ → A → X} {r : ℕ → B → Y}
    (a : Compatible d l) (b : Compatible e r)
    (u : ∀ i, Function.Injective (l i)) (v : ∀ i, Function.Injective (r i))
    (s : ∀ x, ∃ i t, l i t = x) (t : ∀ y, ∃ i p, r i p = y)
    (g : ℕ → A → B → Z)
    (c : ∀ i x y, g (i+1) (d i x) (e i y) = g i x y) :
    ∃! F : X → Y → Z, ∀ i x y, F (l i x) (r i y) = g i x y := by
  let D (i : ℕ) (q : A × B) := (d i q.1,e i q.2)
  let L (i : ℕ) (q : A × B) := (l i q.1,r i q.2)
  have h : Compatible D L := fun i q => Prod.ext (a _ _) (b _ _)
  have inj (i) : Function.Injective (L i) := fun _ _ k =>
    Prod.ext (u i (congrArg Prod.fst k)) (v i (congrArg Prod.snd k))
  have all (p : X × Y) : ∃ i q, L i q = p := by
    obtain ⟨i,x,hx⟩ := s p.1
    obtain ⟨j,y,hy⟩ := t p.2
    obtain ⟨m,o,w,f,k⟩ := common a b i j x y
    exact ⟨_,(o,w),Prod.ext (f.trans hx) (k.trans hy)⟩
  obtain ⟨F,p,_⟩ := h.colimit inj all (fun i q => g i q.1 q.2) (fun i q => c i _ _)
  refine ⟨fun x y => F (x,y),fun i x y => p i (x,y),fun G q => ?_⟩
  funext x y
  obtain ⟨i,u,rfl⟩ := s x
  obtain ⟨j,v,rfl⟩ := t y
  obtain ⟨m,w,z,f,k⟩ := common a b i j u v
  rw [←f,←k,q]
  exact (p m (w,z)).symm

def address (k : ℕ) (x : Point) := mark k (sample x k)

theorem address_value (k : ℕ) (x : Point) : address k x = start k + (2^k - x.val k) := by
  rw [address,mark,sample_eq _ le_rfl]

theorem address_eq (k l : ℕ) (x y : Point) :
    address k x = address l y ↔ k = l ∧ x.val k = y.val l := by
  rw [address,address,mark_eq,sample_eq _ le_rfl,sample_eq _ le_rfl]

theorem address_lt (k l : ℕ) (x y : Point) :
    address k x < address l y ↔ k < l ∨ k = l ∧ y.val l < x.val k := by
  rw [address,address,mark_lt,sample_eq _ le_rfl,sample_eq _ le_rfl]

theorem address_onto (u : ℕ) : address (level u) (word (label u)) = u := by
  rw [address_value]
  exact encode _

theorem address_render {x : Point} (r : Regular x) (k : ℕ) (y : Point) :
    render r (address k y) = address (image r k) (app x y) := by
  have h : (app x (word (label (address k y)))).val (image r k) =
      (app x y).val (image r k) := by
    rw [app_eq_iff,width_image]
    exact (decode k (sample y k)).trans (sample_eq y le_rfl)
  rw [render,address_value (image r k)]
  rw [show level (address k y) = k from level_mark _ _,h]

namespace Series
variable (C : Series)


noncomputable def slotSteps (i : ℕ) : ℕ ↪o ℕ := OrderEmbedding.ofStrictMono _ (render_mono (C.reg i))
abbrev Slots := Limit C.slotSteps
noncomputable def atSlot := leg C.slotSteps

theorem place_exists : ∃! P : C.Levels → C.Space → C.Slots,
    ∀ i k x, P (C.atLevel i k) (C.put i x) = C.atSlot i (address k x) := by
  refine pairs (compatible C.steps) C.consistent (fun i => (leg_mono _ i).injective)
    C.put_inj (full _) C.covered (fun i k x => C.atSlot i (address k x)) ?_
  intro i k x
  change C.atSlot (i+1) (address (image (C.reg i) k) (app (C.f i) x)) = _
  rw [←address_render]
  exact compatible C.slotSteps i _

noncomputable def place := C.place_exists.choose

theorem place_at (i k : ℕ) (x : Point) :
    C.place (C.atLevel i k) (C.put i x) = C.atSlot i (address k x) :=
  C.place_exists.choose_spec.1 _ _ _

theorem place_hits (s : C.Slots) : ∃ k p, C.place k p = s := by
  obtain ⟨i,u,rfl⟩ := full _ s
  exact ⟨_,_,(C.place_at i _ _).trans (congrArg (C.atSlot i) (address_onto u))⟩

theorem place_same (k : C.Levels) (p q : C.Space) :
    C.place k p = C.place k q ↔ C.cut k p = C.cut k q := by
  obtain ⟨i,j,x,y,rfl,rfl,rfl⟩ := C.level_two k p q
  rw [place_at,place_at,cut_test,atSlot,(leg_mono _ _).injective.eq_iff,address_eq,and_iff_right rfl]

theorem joint_places (k l : C.Levels) (p q : C.Space) :
    ∃ i a b x y, C.atLevel i a = k ∧ C.atLevel i b = l ∧ C.put i x = p ∧ C.put i y = q := by
  obtain ⟨i,a,b,rfl,rfl⟩ := C.levels_together k l
  obtain ⟨j,x,y,rfl,rfl⟩ := C.together p q
  obtain ⟨c,u,_⟩ := (compatible C.steps).push (compatible _) (le_max_left i j) a
  obtain ⟨d,v,_⟩ := (compatible C.steps).push (compatible _) (le_max_left i j) b
  obtain ⟨z,w,_⟩ := C.consistent.push C.consistent (le_max_right i j) x
  obtain ⟨t,s,_⟩ := C.consistent.push C.consistent (le_max_right i j) y
  exact ⟨_,c,d,z,t,u,v,w,s⟩

theorem place_before {k l : C.Levels} (h : k < l) (p q : C.Space) :
    C.place k p < C.place l q := by
  obtain ⟨i,a,b,x,y,rfl,rfl,rfl,rfl⟩ := C.joint_places k l p q
  rw [place_at,place_at,atSlot,(leg_mono _ _).lt_iff_lt,address_lt]
  exact .inl ((leg_mono _ _).lt_iff_lt.mp h)

theorem place_eq (k l : C.Levels) (p q : C.Space) :
    C.place k p = C.place l q ↔ k = l ∧ C.cut k p = C.cut k q := by
  rcases lt_trichotomy k l with h|rfl|h
  · exact iff_of_false (C.place_before h p q).ne (fun t => h.ne t.1)
  · rw [place_same,and_iff_right rfl]
  · exact iff_of_false (C.place_before h q p).ne' (fun t => h.ne' t.1)

end Series
end LogicUnity.CrossRepo.RealizeDirect

#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.place_at
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.place_hits
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.place_before
#print axioms LogicUnity.CrossRepo.RealizeDirect.Series.place_eq
