import LogicUnity.CrossRepo.ImageCoreInteriorBound

/-!
# Positive copies between initial segments

Every reflected test can be answered inside its actual segment.
Two distinct points below the roof let us force this by the
short two-point facts. On a singleton segment every pin is trivial.
-/

namespace LogicUnity.CrossRepo.ImageCoreBlocks

open SubtleOmega SubtleReflection ReflectionCompletion
open ImageCore ImageCoreStageOne ImageCoreNoCrossingCollapse ImageCorePosCollapseAndTruncation

universe u
variable {Ω : Type u} [LinearOrder Ω] [WellFoundedLT Ω]
variable (reg : Reg Ω)
variable {a b c d p q r t z : Ω} {xs ys zs us : List Ω} {m n i j l : ℕ}
variable {F G : Finset Ω} {f g : Ω → Ω}
local notation "P" => posStageOneI reg
local notation "S" => stageOneI reg
local notation "C" => leastCoreI reg


theorem pair_fact (t : a < b) : Fact [a,b] 1 :=
  (fact_iff_shape_of_len_lt (by simp)).mpr
    ⟨by simp [t],by decide,by simp⟩

theorem bounded_refl (v : ∀ y ∈ xs, y < c) (h : Refl (BelowR Fact c) xs c l)
    (t : ∀ y ∈ F, y < c) :
    ∃ f : Ω → Ω, (∀ y ∈ F, f y < c) ∧
      (∀ y ∈ F, ∀ z ∈ F, y < z → f y < f z) ∧
      (∀ y ∈ F, (∀ z ∈ xs, y < z) → f y = y) ∧
      (∀ i a b, xs[i]? = some a → xs[i+l]? = some b → b ∈ F → f b = a) ∧
      (∀ ys m, Fact ys m → (∀ y ∈ ys, y ∈ F) → Fact (ys.map f) m) := by
  classical
  by_cases k : ∃ p q, p < q ∧ q < c
  · obtain ⟨p,q,l',u⟩ := k
    let G := insert p (insert q F)
    have b : ∀ y ∈ G, y < c := by
      intro y z
      simp only [G,Finset.mem_insert] at z
      rcases z with rfl|rfl|z
      exacts [l'.trans u,u,t _ z]
    have s : F ⊆ G := (Finset.subset_insert _ _).trans (Finset.subset_insert _ _)
    have mp : p ∈ G := by simp [G]
    have mq : q ∈ G := by simp [G]
    obtain ⟨f,m,w,i,r⟩ := h _ b
    have upper {y} (e : y ∈ G) (j : p < y) : f y < c := by
      have d : BelowR Fact c [p,y] 1 :=
        ⟨pair_fact j,fun z a => by simp at a;subst z;exact b _ e⟩
      have k := r _ _ d (by simp [mp,e])
      exact k.2 (f y) (by simp)
    refine ⟨f,?_,fun _ j _ r d => m _ (s j) _ (s r) d,fun _ j => w _ (s j),
      fun _ _ _ y z d => i _ _ _ y z (s d),
      fun ys l x e => below_map b r _ _ x (fun _ k => s (e _ k))⟩
    intro y e
    rcases lt_or_ge p y with d|d
    · exact upper (s e) d
    exact (m y (s e) q mq (d.trans_lt l')).trans (upper mq l')
  push Not at k
  refine ⟨id,t,fun _ _ _ _ t => t,fun _ _ _ => rfl,?_,fun _ _ t _ => by simpa using t⟩
  intro i x y j d r
  have b := v _ (List.mem_of_getElem? j)
  exact le_antisymm (le_of_not_gt fun w => (k _ _ w).not_gt (t _ r))
    (le_of_not_gt fun w => (k _ _ w).not_gt b)

/-- Each finite test in the segment below c is positively copied below b,
fixing every tested point below a. -/
def Local (a b c : Ω) := ∀ F : Finset Ω, (∀ x ∈ F, x < c) →
  ∃ f, PosCopy a F f ∧ ∀ x ∈ F, f x < b

theorem Local.of_le (h : c ≤ b) : Local a b c :=
  fun _ v => ⟨id,posCopy_id _ _,fun _ s => (v _ s).trans_le h⟩

theorem Local.mono (k : Local a b c) (r : t ≤ a) (u : b ≤ p) (v : q ≤ c) : Local t p q := by
  intro F l
  obtain ⟨f,s,w⟩ := k F (fun _ i => (l _ i).trans_le v)
  exact ⟨f,posCopy_mono_param r s,fun _ i => (w _ i).trans_le u⟩

theorem Local.trans (k : Local a b c) (m : Local a c d) : Local a b d := by
  classical
  intro F l
  obtain ⟨f,u,v⟩ := m F l
  have s : ∀ y ∈ F.image f, y < c := by
    intro y e
    obtain ⟨x,r,rfl⟩ := Finset.mem_image.mp e
    exact v _ r
  obtain ⟨g,p,q⟩ := k _ s
  have t (x) (j : x ∈ F) := Finset.mem_image_of_mem f j
  exact ⟨_,posCopy_comp le_rfl u t p,fun _ r => q _ (t _ r)⟩


theorem Local.of_covers (v : PosCovers a b) : Local a b c :=
  fun F _ => v F

theorem Local.refl (v : ∀ x ∈ xs, x < a) (ne : xs ≠ []) (b : a ≤ c)
    (u : Local a c d) (k : Local a d c) (w : Refl (BelowR Fact c) xs c l) :
    Refl (BelowR Fact d) xs d l := by
  classical
  intro F t
  obtain ⟨g,e,r⟩ := u F t
  have q : ∀ y ∈ F.image g, y < c := by
    intro y s
    obtain ⟨x,z,rfl⟩ := Finset.mem_image.mp s
    exact r x z
  have m (y) (s : y ∈ F) := Finset.mem_image_of_mem g s
  obtain ⟨h,hb,i,z,pin,keep⟩ := bounded_refl (fun _ j => (v _ j).trans_le b) w q
  have ht : ∀ y ∈ (F.image g).image h, y < c := by
    intro y s
    obtain ⟨x,j,rfl⟩ := Finset.mem_image.mp s
    exact hb x j
  obtain ⟨f,t',fb⟩ := k _ ht
  have n (x) (j : x ∈ F) := Finset.mem_image_of_mem h (m x j)
  refine ⟨f ∘ h ∘ g,fun _ s _ j l =>
    t'.1 _ (n _ s) _ (n _ j) (i _ (m _ s) _ (m _ j) (e.1 _ s _ j l)),?_,?_,?_⟩
  · intro y s l
    obtain ⟨x,j⟩ := List.exists_mem_of_ne_nil xs ne
    have ya := (l _ j).trans (v _ j)
    have dy := e.2.1 y s ya
    have d' := (z _ (m y s) (dy.symm ▸ l)).trans dy
    exact (t'.2.1 _ (n _ s) (d'.trans_lt ya)).trans d'
  · intro j x y m₁ m₂ s
    have dy := e.2.1 y s (v _ (List.mem_of_getElem? m₂))
    have d' := pin j _ _ m₁ (by rw [dy];exact m₂) (m _ s)
    exact (t'.2.1 _ (n _ s) (d'.trans_lt (v _ (List.mem_of_getElem? m₁)))).trans d'
  intro ys j l s
  have on : ∀ y ∈ ys.map g, y ∈ F.image g := by
    intro y w
    obtain ⟨x,r,rfl⟩ := List.mem_map.mp w
    exact m x (s _ r)
  have on' : ∀ y ∈ (ys.map g).map h, y ∈ (F.image g).image h := by
    intro y w
    obtain ⟨x,r,rfl⟩ := List.mem_map.mp w
    exact Finset.mem_image_of_mem _ (on _ r)
  have c' := t'.2.2 _ _ on' (keep _ _ (e.2.2 _ _ s l.1) on)
  refine ⟨by simpa only [List.map_map,Function.comp_assoc] using c',?_⟩
  intro y a
  obtain ⟨x,r,rfl⟩ := List.mem_map.mp (List.mem_of_getLast? a)
  exact fb _ (n _ (s _ r))

end LogicUnity.CrossRepo.ImageCoreBlocks

#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.pair_fact
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.bounded_refl
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Local.of_le
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Local.mono
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Local.trans
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Local.of_covers
#print axioms LogicUnity.CrossRepo.ImageCoreBlocks.Local.refl
