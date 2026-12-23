import P2
set_option autoImplicit false
universe u v
namespace TreeGap
open Tree
variable {α : Type u} {Λ : Type v}
/-! ## 5. The theorem -/
section Theorem
variable [LinearOrder Λ] {ℓ : α → Λ} {r : α → α → Prop}

/-- `t` goes into `s`; the root of `t` may go to any vertex of `s`, if the labels up to it allow it. -/
def Fits (ℓ : α → Λ) (r : α → α → Prop) (t s : Tree α) : Prop := ∃ f, GapEmbedding ℓ r t s f

/-- **Root to root**: from embeddings of the trees above the root of `t` into trees above the root of `s`, in order. -/
theorem fits_of_children {t s : Tree α} (hr : r t.root s.root) (hl : ℓ t.root ≤ ℓ s.root) (h : List.SublistForall₂ (Fits ℓ r) t.children s.children) :
    ∃ f, GapEmbedding ℓ r t s f ∧ f [] = [] := by
  obtain ⟨k, hk, h⟩ := exists_strictMono_of_sublistForall₂ h
  have ex : ∀ i, ∃ g : List ℕ → List ℕ, ∀ u, t.children[i]? = some u → ∃ w, s.children[k i]? = some w ∧ GapEmbedding ℓ r u w g := fun i => by
    rcases e : t.children[i]? with _ | u
    · exact ⟨id, fun u h => by cases h⟩
    · obtain ⟨w, hw, g, hg⟩ := h i u e
      exact ⟨g, fun u' h => by cases h; exact ⟨w, hw, hg⟩⟩
  choose g hg using ex
  let f : List ℕ → List ℕ := fun p => match p with
    | [] => []
    | i :: p => k i :: g i p
  refine ⟨f, ⟨⟨fun p a hp => ?_, fun p => ?_⟩, fun p i a hp x b hx ne hx' hb => ?_, fun x b hx hb => ?_⟩, rfl⟩
  · rcases p with _ | ⟨i, p⟩
    · rw [mark?_nil] at hp; cases hp; exact ⟨_, mark?_nil s, hr⟩
    · obtain ⟨u, hu, hp⟩ := exists_child hp
      obtain ⟨w, hw, G⟩ := hg i u hu
      obtain ⟨b, hb, hab⟩ := G.mark p a hp
      exact ⟨b, (mark?_cons hw _).trans hb, hab⟩
  · rcases p with _ | ⟨i, p⟩
    · exact ⟨k, hk, fun i _ => ⟨g i [], rfl⟩⟩
    · rcases e : t.children[i]? with _ | u
      · refine ⟨id, strictMono_id, fun j v => ?_⟩
        obtain ⟨a, ha⟩ := vertex_iff.mp v
        obtain ⟨u, hu, _⟩ := exists_child ha
        rw [e] at hu; cases hu
      · obtain ⟨w, hw, G⟩ := hg i u e
        obtain ⟨m, hm, h⟩ := G.child p
        refine ⟨m, hm, fun j v => ?_⟩
        rw [Vertex, List.cons_append, mark?_cons e] at v
        exact List.cons_prefix_cons.mpr ⟨rfl, h j v⟩
  · rcases p with _ | ⟨j, p⟩
    · obtain ⟨u, hu, hp⟩ := exists_child hp
      obtain ⟨w, hw, G⟩ := hg i u hu
      rw [mark?_nil] at hp; cases hp
      rcases List.prefix_cons_iff.mp hx' with rfl | ⟨x, rfl, h'⟩
      · exact (ne rfl).elim
      · exact G.base x b h' ((mark?_cons hw x).symm.trans hb)
    · obtain ⟨u, hu, hp⟩ := exists_child hp
      obtain ⟨w, hw, G⟩ := hg j u hu
      obtain ⟨x, rfl, h'⟩ := List.cons_prefix_iff.mp hx
      exact G.gap p i a hp x b h' (fun e => ne (by rw [e])) (List.cons_prefix_cons.mp hx').2 ((mark?_cons hw x).symm.trans hb)
  · obtain rfl := List.prefix_nil.mp hx
    rw [mark?_nil] at hb; cases hb; exact hl

/-- **Deeper**: from an embedding into a tree above the root. -/
theorem fits_of_child {t s w : Tree α} (hl : ℓ t.root ≤ ℓ s.root) (hw : w ∈ s.children) (h : Fits ℓ r t w) : Fits ℓ r t s := by
  obtain ⟨n, hn⟩ := List.mem_iff_getElem?.mp hw
  obtain ⟨f, F⟩ := h
  refine ⟨fun p => n :: f p, ⟨⟨fun p a hp => ?_, fun p => ?_⟩, fun p i a hp x b hx ne hx' hb => ?_, fun x b hx hb => ?_⟩⟩
  · rw [mark?_cons hn]; exact F.mark p a hp
  · obtain ⟨k, hk, h⟩ := F.child p
    exact ⟨k, hk, fun i v => List.cons_prefix_cons.mpr ⟨rfl, h i v⟩⟩
  · obtain ⟨x, rfl, h'⟩ := List.cons_prefix_iff.mp hx
    exact F.gap p i a hp x b h' (fun e => ne (by rw [e])) (List.cons_prefix_cons.mp hx').2 ((mark?_cons hn x).symm.trans hb)
  · rcases List.prefix_cons_iff.mp hx with rfl | ⟨x, rfl, h'⟩
    · rw [mark?_nil] at hb; cases hb; exact hl
    · exact F.base x b h' ((mark?_cons hn x).symm.trans hb)

theorem Fits.label_le {t s : Tree α} (h : Fits ℓ r t s) : ℓ t.root ≤ ℓ s.root := by
  obtain ⟨f, F⟩ := h
  exact F.base [] _ List.nil_prefix s.mark?_nil

/-- `s` is a proper subtree of `t`, and the roots of all trees strictly between them have labels `≥ m`. -/
inductive Above (ℓ : α → Λ) (m : Λ) : Tree α → Tree α → Prop
  | child {s t : Tree α} : s ∈ t.children → Above ℓ m s t
  | step {s u t : Tree α} : Above ℓ m s u → m ≤ ℓ u.root → u ∈ t.children → Above ℓ m s t

theorem Above.weaken {m n : Λ} {s t : Tree α} (h : Above ℓ m s t) (l : n ≤ m) : Above ℓ n s t := by
  induction h with
  | child h => exact .child h
  | step _ k h ih => exact .step ih (l.trans k) h
theorem Above.trans {m : Λ} {s u t : Tree α} (h : Above ℓ m s u) (l : m ≤ ℓ u.root) (k : Above ℓ m u t) : Above ℓ m s t := by
  induction k with
  | child k => exact .step h l k
  | step _ k' k ih => exact .step ih k' k
theorem Above.size {m : Λ} {s t : Tree α} (h : Above ℓ m s t) : sizeOf s < sizeOf t := by
  induction h with
  | child h => exact sizeOf_child h
  | step _ _ h ih => exact ih.trans (sizeOf_child h)
/-- What goes into `s` goes into `t`, if its label is at most all labels on the way. -/
theorem Fits.above {m : Λ} {c s t : Tree α} (h : Above ℓ m s t) (k : Fits ℓ r c s) (l : ℓ c.root ≤ m) (l' : ℓ c.root ≤ ℓ t.root) : Fits ℓ r c t := by
  induction h with
  | child h => exact fits_of_child l' h k
  | step _ h' h ih => exact fits_of_child l' h (ih (l.trans h'))

/-- `s` is a proper subtree of `t`, and no label strictly between them is smaller than both of theirs. -/
def GapPart (ℓ : α → Λ) (s t : Tree α) : Prop := Above ℓ (min (ℓ s.root) (ℓ t.root)) s t

theorem gapParts (ℓ : α → Λ) (r : α → α → Prop) : Parts (Fits ℓ r) (GapPart ℓ) fun t => ℓ t.root where
  wf := Subrelation.wf (fun {_ _} h => Above.size h) (InvImage.wf sizeOf wellFounded_lt)
  up h p l := h.above p (le_min h.label_le l) l
  trans h k l := (h.weaken (le_min (min_le_left _ _) ((min_le_right _ _).trans l))).trans ((min_le_right _ _).trans l)
    (k.weaken (le_min ((min_le_right _ _).trans l) (min_le_right _ _)))

/-- If embeddability is a well-quasi-order on the trees above the roots of the `g n`, then two roots and the lists of trees above them are related. -/
theorem exists_children_good (hr : WellQuasiOrdered r) (g : ℕ → Tree α)
    (H : ∀ h : ℕ → Tree α, (∀ j, ∃ i, h j ∈ (g i).children) → ¬ Bad (Fits ℓ r) h) :
    ∃ i j, i < j ∧ r (g i).root (g j).root ∧ List.SublistForall₂ (Fits ℓ r) (g i).children (g j).children := by
  let Y := {s : Tree α // ∃ i, s ∈ (g i).children}
  have hY : WellQuasiOrdered fun s s' : Y => Fits ℓ r s.1 s'.1 := wqo_iff.mpr fun h => H (fun j => (h j).1) fun j => (h j).2
  let L : ℕ → List Y := fun n => (g n).children.attach.map fun s => ⟨s.1, n, s.2⟩
  have hL : ∀ n, (L n).map Subtype.val = (g n).children := fun n => by
    simp only [L, List.map_map]; exact List.attach_map_subtype_val _
  obtain ⟨i, j, hij, h, h'⟩ := hr.and_comap (higman hY) (fun n => (g n).root) L id
  refine ⟨i, j, hij, h, ?_⟩
  rw [id, id] at h'
  rw [← hL i, ← hL j, List.sublistForall₂_map_left_iff, List.sublistForall₂_map_right_iff]
  exact h'

/-- **The gap theorem, strong gap condition**: the root may go to a vertex above the root, if all labels up to it are at least its own. -/
theorem fits_wqo [WellFoundedLT Λ] (ℓ : α → Λ) (hr : WellQuasiOrdered r) : WellQuasiOrdered (Fits ℓ r) := by
  by_contra H
  obtain ⟨g, bad, mono, least⟩ := minimality (gapParts ℓ r) H
  obtain ⟨i, j, hij, h, h'⟩ := exists_children_good (ℓ := ℓ) hr g fun h hh hb => least h hb fun j => (hh j).imp fun _ h => .child h
  obtain ⟨f, F, _⟩ := fits_of_children h (mono hij.le) h'
  exact bad i j hij ⟨f, F⟩

/-- **The gap theorem for finite ordered trees.** Let `r` be a well-quasi-order on the marks and `ℓ` labels of the marks in a linear well-order. In every infinite sequence of finite
ordered trees there are an earlier tree `t` and a later tree `s` with an embedding `f` of `t` into `s` that sends the root to the root and satisfies the gap condition. -/
theorem gap_theorem [WellFoundedLT Λ] (ℓ : α → Λ) (hr : WellQuasiOrdered r) :
    WellQuasiOrdered fun t s : Tree α => ∃ f, GapEmbedding ℓ r t s f ∧ f [] = [] := fun g => by
  have hr' : WellQuasiOrdered fun a b => r a b ∧ ℓ a ≤ ℓ b := hr.and_comap wellQuasiOrdered_le id ℓ
  obtain ⟨s, sm, hs⟩ := exists_good_subseq hr' fun n => (g n).root
  obtain ⟨i, j, hij, h, h'⟩ := exists_children_good (ℓ := ℓ) hr (fun n => g (s n)) fun h _ => wqo_iff.mp (fits_wqo ℓ hr) h
  exact ⟨s i, s j, sm hij, fits_of_children h (hs i j hij).2 h'⟩
end Theorem
end TreeGap
#print axioms TreeGap.gap_theorem
