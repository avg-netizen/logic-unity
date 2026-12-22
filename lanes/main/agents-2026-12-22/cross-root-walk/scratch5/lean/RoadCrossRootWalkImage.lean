import LogicUnity.CrossRepo.RoadCrossRootWalkParse

/-!
# CROSS-ROOT: the rows of a source image

For the completeness of the parser: which rows can occur in the image of a source, and what
a relabeled image looks like.

* `Ptr m r`: if the row `r` begins with `0,1,2`, its next entry is at least `m`.
  **`image_rows`**: the image of every source is `nodeRow 3 4` followed by rows with `Ptr 4`.
  So no row of an image after the first is an initial node `nodeRow 3 _`.
* `jump_ne_three`, `jump_small`, `jump_four`: the relabeling of a block never produces the
  entry 3, fixes the entries below 3 and shifts the entries from 4 on.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Walk
open LogicUnity.TrackA LogicUnity.TrackA.Raw
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOGainMultiplication (stub)
open LogicUnity.CrossRepo.RoadCrossRoot.Calc

variable {pivot d a j k m x : ℕ} {r : Row × ℕ} {V W : Pat}

/-! ## Entries under the two renamings -/

theorem jump_ne_three (hp : 0 < pivot) (hd : 0 < d) : jump pivot d x ≠ 3 := by
  unfold jump sh
  split_ifs <;> omega

theorem jump_small (h : jump pivot d x ≤ 2) : x = jump pivot d x := by
  unfold jump sh at h ⊢
  split_ifs at h ⊢ <;> omega

theorem jump_four (h : 4 ≤ x) : jump pivot d x = x + d := by
  unfold jump sh
  split_ifs <;> omega

theorem jump_three : jump pivot d 3 = 3 + min pivot d := by
  unfold jump
  rw [if_pos rfl]

theorem jump_ge (hp : 0 < pivot) (hd : 0 < d) (h : 3 ≤ x) : 4 ≤ jump pivot d x := by
  unfold jump sh
  split_ifs <;> omega

theorem sh_small (ha : 4 ≤ a) (h : sh a d x ≤ 2) : x = sh a d x := by
  unfold sh at h ⊢
  split_ifs at h ⊢ <;> omega

theorem sh_ge (h : 4 ≤ x) : 4 ≤ sh a d x := by
  unfold sh
  split_ifs <;> omega

/-! ## Rows that begin with `0,1,2` -/

/-- If the row begins with `0,1,2`, its fourth entry is at least `m`. -/
def Ptr (m : ℕ) (r : Row × ℕ) : Prop := r.1.take 3 = [0,1,2] → ∀ x, r.1[3]? = some x → m ≤ x

def AllPtr (m : ℕ) (V : Pat) : Prop := ∀ r ∈ V, Ptr m r

theorem Ptr.mono {n : ℕ} (h : Ptr m r) (l : n ≤ m) : Ptr n r :=
  fun t x e => l.trans (h t x e)

theorem AllPtr.mono {n : ℕ} (h : AllPtr m V) (l : n ≤ m) : AllPtr n V :=
  fun r hr => (h r hr).mono l

theorem allPtr_nil : AllPtr m [] := fun _ h => by cases h

theorem allPtr_cons : AllPtr m (r :: V) ↔ Ptr m r ∧ AllPtr m V := by
  constructor
  · intro h
    exact ⟨h r List.mem_cons_self,fun s hs => h s (List.mem_cons_of_mem _ hs)⟩
  · rintro ⟨a,b⟩ s hs
    rcases List.mem_cons.mp hs with rfl|t
    · exact a
    · exact b s t

theorem allPtr_append : AllPtr m (V ++ W) ↔ AllPtr m V ∧ AllPtr m W := by
  constructor
  · intro h
    exact ⟨fun s hs => h s (List.mem_append_left _ hs),fun s hs => h s (List.mem_append_right _ hs)⟩
  · rintro ⟨a,b⟩ s hs
    rcases List.mem_append.mp hs with t|t
    · exact a s t
    · exact b s t

/-- A row that does not begin with `0,1,2`. -/
theorem ptr_of_head {l : Row} {st : ℕ} (h : l.head? ≠ some 0) : Ptr m (l,st) := by
  intro t
  cases l with
  | nil => simp at t
  | cons y ys =>
    simp only [List.take_succ_cons,List.cons.injEq] at t
    exact (h (by rw [List.head?_cons,t.1])).elim

theorem ptr_stub : Ptr m (stub j) := ptr_of_head (by simp)
theorem ptr_back : Ptr m (back j k) := ptr_of_head (by simp)
theorem ptr_readAt {p : ℕ} : Ptr m (readAt j p k) := ptr_of_head (by simp)

theorem ptr_node (h : m ≤ j) (hj : j ≠ 0) : Ptr m (nodeRow j k) := by
  intro _ x e
  rw [nodeRow,if_neg hj] at e
  simp at e
  omega

/-- A relabeled row. -/
theorem ptr_jump (hp : 0 < pivot) (hd : 0 < d) (h : Ptr 3 r) :
    Ptr 4 (mapRow (jump pivot d) r) := by
  obtain ⟨l,st⟩ := r
  intro t y e
  simp only [mapRow] at t e
  rcases l with _|⟨a0,_|⟨a1,_|⟨a2,_|⟨a3,rest⟩⟩⟩⟩
  · simp at e
  · simp at e
  · simp at e
  · simp at e
  · simp only [List.map_cons,List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] at t
    obtain ⟨t0,t1,t2⟩ := t
    have e0 := jump_small (x:=a0) (pivot:=pivot) (d:=d) (by omega)
    have e1 := jump_small (x:=a1) (pivot:=pivot) (d:=d) (by omega)
    have e2 := jump_small (x:=a2) (pivot:=pivot) (d:=d) (by omega)
    have three : 3 ≤ a3 := h (by simp; omega) a3 (by simp)
    have y3 : y = jump pivot d a3 := by simpa using e.symm
    rw [y3]
    exact jump_ge hp hd three

theorem allPtr_relabel (hp : 0 < pivot) (hd : 0 < d) (h : AllPtr 3 V) :
    AllPtr 4 (relabel pivot d V) := by
  intro s hs
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
  exact ptr_jump hp hd (h r hr)

/-- A shifted row. -/
theorem ptr_sh (ha : 4 ≤ a) (h : Ptr 4 r) : Ptr 4 (mapRow (sh a d) r) := by
  obtain ⟨l,st⟩ := r
  intro t y e
  simp only [mapRow] at t e
  rcases l with _|⟨a0,_|⟨a1,_|⟨a2,_|⟨a3,rest⟩⟩⟩⟩
  · simp at e
  · simp at e
  · simp at e
  · simp at e
  · simp only [List.map_cons,List.take_succ_cons,List.take_zero,List.cons.injEq,and_true] at t
    obtain ⟨t0,t1,t2⟩ := t
    have e0 := sh_small (x:=a0) (d:=d) ha (by omega)
    have e1 := sh_small (x:=a1) (d:=d) ha (by omega)
    have e2 := sh_small (x:=a2) (d:=d) ha (by omega)
    have four : 4 ≤ a3 := h (by simp; omega) a3 (by simp)
    have y3 : y = sh a d a3 := by simpa using e.symm
    rw [y3]
    exact sh_ge four

theorem allPtr_copies (ha : 4 ≤ a) (h : AllPtr 4 V) : ∀ n, AllPtr 4 (RawTransientClosure.copies a V n)
  | 0 => allPtr_nil
  | n+1 => by
    rw [RawTransientClosure.copies]
    refine allPtr_append.mpr ⟨allPtr_copies ha h n,?_⟩
    intro s hs
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact ptr_sh ha (h r hr)

/-! ## The pieces of an image -/

theorem allPtr_eps (hj : 4 ≤ j) : AllPtr 4 (epsStep j) := by
  rw [epsStep]
  exact allPtr_cons.mpr ⟨ptr_stub,allPtr_cons.mpr ⟨ptr_node hj (by omega),allPtr_nil⟩⟩

theorem allPtr_atBlock (hj : 4 ≤ j) (hk : 4 ≤ k) (hV : AllPtr 3 V) : AllPtr 4 (atBlock V j k) := by
  unfold atBlock extendBy pairAt Product.placed arityPair
  refine allPtr_append.mpr ⟨allPtr_cons.mpr ⟨ptr_back,allPtr_cons.mpr ⟨ptr_node hj (by omega),
    allPtr_nil⟩⟩,allPtr_append.mpr ⟨allPtr_cons.mpr ⟨ptr_readAt,
      allPtr_cons.mpr ⟨ptr_node hj (by omega),allPtr_nil⟩⟩,?_⟩⟩
  exact allPtr_relabel (by simp; omega) (by simp) hV

theorem allPtr_attach (hj : 4 ≤ j) (hV : AllPtr 3 V) :
    AllPtr 4 (Product.attach (atBlock V) epsStep j) := by
  unfold Product.attach
  exact allPtr_append.mpr ⟨allPtr_eps hj,allPtr_atBlock hj (by omega) hV⟩

theorem allPtr_move (hj : 4 ≤ j) : AllPtr 4 (movePosition epsStep j) := by
  unfold movePosition
  exact allPtr_append.mpr ⟨allPtr_attach hj allPtr_nil,allPtr_cons.mpr ⟨ptr_readAt,allPtr_nil⟩⟩

theorem allPtr_reader (hj : 4 ≤ j) (hV : AllPtr 3 V) :
    AllPtr 4 (Product.withReader (atBlock V) epsStep j) := by
  unfold Product.withReader
  exact allPtr_append.mpr ⟨allPtr_attach hj hV,allPtr_cons.mpr ⟨ptr_readAt,allPtr_nil⟩⟩

theorem allPtr_inscribe (hj : 4 ≤ j) (hV : AllPtr 3 V) (hW : AllPtr 3 W) :
    AllPtr 4 (inscribe (atBlock V) W epsStep j) := by
  unfold inscribe Product.attach writeAt Product.placed
  refine allPtr_append.mpr ⟨allPtr_eps hj,allPtr_append.mpr ⟨allPtr_atBlock hj (by omega) hV,?_⟩⟩
  exact allPtr_relabel (by simp [epsStep]; omega) (by
    simp only [atBlock,extendBy,pairAt,List.length_append,List.length_cons,List.length_nil]
    omega) hW

theorem allPtr_factor_tail : AllPtr 4 factorRows.tail := by
  intro s hs
  simp only [factorRows,List.tail_cons,List.mem_cons,List.not_mem_nil,or_false] at hs
  rcases hs with rfl|rfl|rfl|rfl
  · exact ptr_of_head (by simp)
  · exact ptr_of_head (by simp)
  · exact ptr_of_head (by simp)
  · exact ptr_node (by omega) (by omega)

/-- **The rows of a source image**: an initial node, then rows whose pointers are at least 4. -/
theorem image_rows : ∀ s : Src, ∃ R, Src.im4 epsStep s = nodeRow 3 4 :: R ∧ AllPtr 4 R
  | .seed => ⟨factorRows.tail,rfl,allPtr_factor_tail⟩
  | .mv p q => by
    obtain ⟨Rp,ep,hp⟩ := image_rows p
    obtain ⟨Rq,eq,hq⟩ := image_rows q
    have three : ∀ {s : Src} {R : Pat}, Src.im4 epsStep s = nodeRow 3 4 :: R → AllPtr 4 R →
        AllPtr 3 (Src.im4 epsStep s) := by
      intro s R e h
      rw [e]
      exact allPtr_cons.mpr ⟨ptr_node (by omega) (by omega),h.mono (by omega)⟩
    have hV := three ep hp
    have hW := three eq hq
    rw [Src.im4,img,seqB,pb,Product.sequence,Product.sequence]
    refine ⟨_,by
      rw [show factorRows = nodeRow 3 4 :: factorRows.tail from rfl]
      simp only [List.cons_append,List.append_assoc]
      rfl,?_⟩
    refine allPtr_append.mpr ⟨allPtr_factor_tail,allPtr_append.mpr ⟨allPtr_copies (by decide)
      (allPtr_move (by decide)) _,allPtr_append.mpr ⟨allPtr_copies (by rw [slot_eq]; omega)
        (allPtr_reader (by rw [slot_eq]; omega) hV) _,allPtr_inscribe (by rw [slot_eq]; omega) hV hW⟩⟩⟩

/-- Every image begins with `factorRows`. -/
theorem image_factor (s : Src) : factorRows <+: Src.im4 epsStep s := by
  cases s with
  | seed => exact List.prefix_refl _
  | mv p q =>
    rw [Src.im4,img]
    exact (factor_seqB _ _ _ _).trans (List.prefix_append _ _)

end LogicUnity.CrossRepo.RoadCrossRoot.Walk

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.jump_ne_three
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.ptr_jump
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.ptr_sh
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.image_rows
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Walk.image_factor
