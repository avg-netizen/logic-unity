import LogicUnity.CrossRepo.ReflectionCertificatesClean
import Mathlib.Data.Nat.Find
import Mathlib.Data.Prod.Lex

/-! Independent finite-window reflection on an ordinal grid.
Arbitrary gaps between row pins can be filled for a finite request;
only facts with wholly earlier disjoint hulls are used. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Separated

abbrev Grid := ℕ ×ₗ ℕ

abbrev grid (a b : ℕ) : Grid := toLex (a,b)
abbrev cell (x : Grid) : ℕ := (ofLex x).1
abbrev offset (x : Grid) : ℕ := (ofLex x).2
abbrev seam (i : ℕ) : Grid := grid (i+1) 0

@[simp] private theorem cell_grid (a b : ℕ) : cell (grid a b) = a := rfl
@[simp] private theorem offset_grid (a b : ℕ) : offset (grid a b) = b := rfl

private theorem lex {x y : Grid} :
    x < y ↔ cell x < cell y ∨ cell x = cell y ∧ offset x < offset y :=
  Prod.Lex.lt_iff

private theorem cell_mono {x y : Grid} (h : x < y) : cell x ≤ cell y := by
  rcases lex.mp h with h | ⟨h,_⟩
  · exact h.le
  · exact h.le

private def code (B : ℕ) (x : Grid) : ℕ := cell x * B + offset x

private theorem code_lt {B : ℕ} {x y : Grid} (hx : offset x < B) (h : x < y) :
    code B x < code B y := by
  rcases lex.mp h with h | ⟨eq,off⟩
  · unfold code
    have edge : (cell x + 1) * B ≤ cell y * B :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt h)
    rw [Nat.add_mul, one_mul] at edge
    omega
  · simp [code,eq,off]

private def pinFloor (p : ℕ → ℕ) (N u : ℕ) : ℕ :=
  Nat.findGreatest (fun j => p j ≤ u) N

private theorem pinFloor_le (p : ℕ → ℕ) (N u : ℕ) : pinFloor p N u ≤ N :=
  Nat.findGreatest_le (P := fun j => p j ≤ u) N

private theorem pinFloor_spec {p : ℕ → ℕ} {N u : ℕ} (h : p 0 ≤ u) :
    p (pinFloor p N u) ≤ u :=
  Nat.findGreatest_spec (P := fun j => p j ≤ u) (Nat.zero_le N) h

private theorem pinFloor_mono (p : ℕ → ℕ) (N : ℕ) {u v : ℕ} (h : u ≤ v) :
    pinFloor p N u ≤ pinFloor p N v :=
  Nat.findGreatest_mono_left (fun _ ha => ha.trans h) _

private theorem pinFloor_exact {p : ℕ → ℕ} {N j : ℕ}
    (mono : ∀ a b, a < b → b ≤ N → p a < p b) (jN : j ≤ N) :
    pinFloor p N (p j) = j := by
  apply le_antisymm _ (Nat.le_findGreatest (P := fun i => p i ≤ p j) jN le_rfl)
  by_contra! gt
  have first : p 0 ≤ p j := by
    rcases Nat.eq_zero_or_pos j with rfl | jp
    · exact le_rfl
    · exact (mono 0 _ jp jN).le
  exact (not_lt_of_ge (pinFloor_spec first)) (mono _ _ gt (pinFloor_le _ _ _))

private def move (B head N : ℕ) (p q : ℕ → ℕ) (x : Grid) : Grid :=
  if cell x < head then x
  else if cell x < p 0 then grid (head - 1) (B + code B x)
  else let j := pinFloor p N (cell x)
       grid (q j) (code B x - p j * B)

private theorem move_fixes {B head N : ℕ} {p q : ℕ → ℕ} {x : Grid}
    (h : cell x < head) : move B head N p q x = x := by simp [move,h]

private theorem move_hits {B head N j : ℕ} {p q : ℕ → ℕ}
    (head_p0 : head ≤ p 0)
    (mono : ∀ a b, a < b → b ≤ N → p a < p b) (jN : j ≤ N) :
    move B head N p q (grid (p j) 0) = grid (q j) 0 := by
  have first : p 0 ≤ p j := by
    rcases Nat.eq_zero_or_pos j with rfl | jp
    · exact le_rfl
    · exact (mono 0 _ jp jN).le
  change (if p j < head then grid (p j) 0 else if p j < p 0 then
      grid (head-1) (B+code B (grid (p j) 0)) else
      let i := pinFloor p N (p j)
      grid (q i) (code B (grid (p j) 0)-p i*B)) = grid (q j) 0
  rw [if_neg (not_lt_of_ge (head_p0.trans first)),if_neg (not_lt_of_ge first)]
  simp [pinFloor_exact mono jN,code]

private theorem move_inc {B head N : ℕ} {p q : ℕ → ℕ}
    (headPos : 0 < head) (first : ∀ j ≤ N, head ≤ q j)
    (qmono : ∀ a b, a < b → b ≤ N → q a < q b)
    {x y : Grid} (hx : offset x < B) (xy : x < y) :
    move B head N p q x < move B head N p q y := by
  have cells := cell_mono xy
  have codes := code_lt hx xy
  by_cases yl : cell y < head
  · rw [move_fixes (cells.trans_lt yl),move_fixes yl]
    exact xy
  · unfold move at *
    rw [if_neg yl]
    by_cases xl : cell x < head
    · rw [if_pos xl]
      split
      · apply lex.mpr
        by_cases small : cell x < head-1
        · exact Or.inl small
        · exact Or.inr ⟨by simpa only [cell_grid] using (show cell x = head-1 by omega),
          by simp only [offset_grid]; omega⟩
      · exact lex.mpr (Or.inl (xl.trans_le (first _ (pinFloor_le ..))))
    · rw [if_neg xl]
      by_cases ym : cell y < p 0
      · rw [if_pos (cells.trans_lt ym),if_pos ym]
        exact lex.mpr (Or.inr ⟨rfl, Nat.add_lt_add_left codes _⟩)
      · rw [if_neg ym]
        by_cases xm : cell x < p 0
        · rw [if_pos xm]
          exact lex.mpr (Or.inl (by
            change head-1 < q (pinFloor p N (cell y))
            have lower : head ≤ q (pinFloor p N (cell y)) := first _ (pinFloor_le ..)
            omega))
        · rw [if_neg xm]
          let i := pinFloor p N (cell x)
          let j := pinFloor p N (cell y)
          have ij : i ≤ j := pinFloor_mono p N cells
          rcases eq_or_lt_of_le ij with eq | lt
          · apply lex.mpr
            have bounded : p i * B ≤ cell x * B := Nat.mul_le_mul_right B (pinFloor_spec (N := N) (not_lt.mp xm))
            exact Or.inr ⟨congrArg q eq,by
              change code B x - p i*B < code B y - p j*B
              rw [← eq]
              change p i*B ≤ cell x*B at bounded
              unfold code at codes ⊢
              omega⟩
          · exact lex.mpr (Or.inl (qmono i j lt (pinFloor_le ..)))

/-- A finite active row with its top written separately. -/
structure Window where
  body : List ℕ
  top : ℕ
  step : ℕ

def Window.points (w : Window) : List ℕ := w.body ++ [w.top]

def Before (u v : Window) : Prop :=
  ∀ x ∈ u.points, ∀ y ∈ v.points, x < y

/-- All demands are allowed to have unrelated widths and steps.
Only the complete pin hulls of distinct active rows must be disjoint. -/
structure SeparatedFacts (A : Set Window) : Prop where
  increasing : ∀ w ∈ A, w.points.Pairwise (· < ·)
  fits : ∀ w ∈ A, w.step < w.body.length
  disjoint : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → Before u v ∨ Before v u

theorem seam_inc : StrictMono seam :=
  fun _ _ h => lex.mpr (Or.inl (Nat.succ_lt_succ h))

private theorem before_seam {x : Grid} {i : ℕ} :
    x < seam i ↔ cell x < i+1 := by
  rw [lex]
  simp [seam]

/-- Universal reflection for an isolated collection of separated
windows. This is an actual noncanonical system, not a per-tape
ordinal rank supplied as an extra hypothesis. -/
noncomputable def separatedSystem (A : Set Window) (H : SeparatedFacts A) : Sys Grid where
  Act xs l := ∃ w ∈ A, xs = w.points.map seam ∧ l = w.step
  reflect := by
    classical
    rintro xs top l ⟨w,hw,e,hl⟩ F below
    subst l
    have e' : xs ++ [top] = w.body.map seam ++ [seam w.top] := by
      simpa [Window.points] using e
    have ht : top = seam w.top := by
      have last := congrArg List.getLast? e'
      simpa using last
    subst top
    have row : xs = w.body.map seam := List.append_cancel_right e'
    subst xs
    have hfit := H.fits w hw
    have wpos : 0 < w.body.length := by omega
    have wi := H.increasing w hw
    have bi : w.body.Pairwise (· < ·) := (List.pairwise_append.mp wi).1
    let N := w.body.length - w.step - 1
    let p (i : ℕ) := w.body.getD (i+w.step) 0 + 1
    let q (i : ℕ) := w.body.getD i 0 + 1
    let head := q 0
    let B := F.sup offset + 1
    have bel (i : ℕ) (iN : i ≤ N) : i+w.step < w.body.length := by dsimp [N] at iN; omega
    have qel (i : ℕ) (iN : i ≤ N) : i < w.body.length := by have := bel i iN; omega
    have incr {i j : ℕ} (lt : i < j) (fit : j < w.body.length) :
        w.body.getD i 0 < w.body.getD j 0 := by
      rw [List.getD_eq_getElem _ _ (lt.trans fit),List.getD_eq_getElem _ _ fit]
      exact List.pairwise_iff_getElem.mp bi _ _ _ _ lt
    have pi (i j : ℕ) (lt : i < j) (band : j ≤ N) : p i < p j :=
      Nat.succ_lt_succ (incr (by omega) (bel j band))
    have qi (i j : ℕ) (lt : i < j) (band : j ≤ N) : q i < q j :=
      Nat.succ_lt_succ (incr lt (qel j band))
    have qhead (i : ℕ) (iN : i ≤ N) : head ≤ q i := by
      rcases Nat.eq_zero_or_pos i with rfl | pos
      · exact le_rfl
      · exact (qi 0 i pos iN).le
    have phead : head ≤ p 0 := by
      rcases Nat.eq_zero_or_pos w.step with z | pos
      · simp [head,p,q,z]
      · simpa only [head,p,q,zero_add] using (Nat.succ_lt_succ (incr pos hfit)).le
    have headPos : 0 < head := by simp [head,q]
    have head_mem : w.body.getD 0 0 ∈ w.body := by
      rw [List.getD_eq_getElem _ _ wpos]
      exact List.getElem_mem _
    have old_head : seam (w.body.getD 0 0) ∈ w.body.map seam := by
      exact List.mem_map.mpr ⟨_,head_mem,rfl⟩
    let h := move B head N p q
    have init (y : Grid) (hi : y < seam (w.body.getD 0 0)) : h y = y :=
      move_fixes (before_seam.mp hi)
    have off (y : Grid) (hy : y ∈ F) : offset y < B :=
      Nat.lt_succ_of_le (Finset.le_sup (f := offset) hy)
    refine ⟨h,fun y hy z _ yz => move_inc headPos qhead qi (off y hy) yz, ?_, ?_, ?_⟩
    · intro y _ hy
      exact init y (hy _ old_head)
    · intro i a b ha hb _
      have atIndex {j : ℕ} {x : Grid} (he : (w.body.map seam)[j]? = some x) :
          j < w.body.length ∧ x = seam (w.body.getD j 0) := by
        have ij : j < w.body.length := by
          simpa using (List.getElem?_eq_some_iff.mp he).1
        refine ⟨ij,?_⟩
        rw [List.getD_eq_getElem _ _ ij]
        simpa only [List.getElem_map] using (List.getElem?_eq_some_iff.mp he).2.symm
      obtain ⟨_,av⟩ := atIndex ha
      obtain ⟨bound,bv⟩ := atIndex hb
      have iN : i ≤ N := by dsimp [N]; omega
      rw [av,bv]
      exact move_hits phead pi iN
    · rintro ys m ⟨u,hu,ue,um⟩ members
      have atTop : seam u.top ∈ ys := by
        rw [ue]
        simp [Window.points]
      have top_lt := below _ (members _ atTop)
      have ne : u ≠ w := by
        rintro rfl
        exact (lt_irrefl _ top_lt)
      rcases H.disjoint u hu w hw ne with earlier | later
      · have fixed : ys.map h = ys := by
          nth_rw 2 [← List.map_id ys]
          apply List.map_congr_left
          intro y hy
          have pre : w.body.getD 0 0 ∈ w.points := List.mem_append_left _ head_mem
          rw [ue] at hy
          obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hy
          exact init _ (seam_inc (earlier k hk _ pre))
        exact ⟨u,hu,fixed.trans ue,um⟩
      · have htop : w.top < u.top := later _ (by simp [Window.points]) _ (by simp [Window.points])
        exact (lt_asymm (seam_inc htop) top_lt).elim

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA8 in
/-- A separated family need only contain the exact demands of the
Clean tape, not base rows or passive roots. -/
theorem separated_cert (A : Set Window) (H : SeparatedFacts A) (P : Pat)
    (active : ∀ r ∈ P, 3 ≤ hd r →
      ∃ w ∈ A, w.points = r.1 ∧ w.step = r.2)
    (pointer : ∀ p i j, ([0,1,2,p,i,j],3) ∈ P →
      ∃ w ∈ A, w.points = [p,i,j] ∧ w.step = 1) :
    Cert (separatedSystem A H) P seam := by
  refine ⟨fun i j ij _ => seam_inc ij,?_⟩
  intro r hr
  constructor
  · intro head
    obtain ⟨w,hw,points,step⟩ := active r hr head
    exact ⟨w,hw,congrArg (List.map seam) points.symm,step.symm⟩
  · rintro p i j rfl
    obtain ⟨w,hw,points,step⟩ := pointer p i j hr
    exact ⟨w,hw,congrArg (List.map seam) points.symm,step.symm⟩

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA8 RawBLPWellFormed RawMacroLeaves in
theorem ranked_of_separated_cert (A : Set Window) (H : SeparatedFacts A) {P : Pat}
    (v : Valid P) (c : Clean P)
    (active : ∀ r ∈ P, 3 ≤ hd r →
      ∃ w ∈ A, w.points = r.1 ∧ w.step = r.2)
    (pointer : ∀ p i j, ([0,1,2,p,i,j],3) ∈ P →
      ∃ w ∈ A, w.points = [p,i,j] ∧ w.step = 1) :
    Ranked P :=
  clean_ranked_of_cert _ v c (separated_cert A H P active pointer)

def Window.rename (g : ℕ → ℕ) (w : Window) : Window :=
  ⟨w.body.map g,g w.top,w.step⟩

@[simp] theorem Window.points_rename (g : ℕ → ℕ) (w : Window) :
    (w.rename g).points = w.points.map g := by simp [Window.rename,Window.points]

/-- Inserting spacers cannot separate the hulls of two retained active
rows. A strictly increasing chart preserves and reflects this test. -/
theorem before_rename_iff {g : ℕ → ℕ} (mono : StrictMono g) (u v : Window) :
    Before (u.rename g) (v.rename g) ↔ Before u v := by
  constructor
  · intro after x hx y hy
    apply mono.lt_iff_lt.mp
    exact after _ (by rw [Window.points_rename]; exact List.mem_map.mpr ⟨x,hx,rfl⟩)
      _ (by rw [Window.points_rename]; exact List.mem_map.mpr ⟨y,hy,rfl⟩)
  · intro before x hx y hy
    rw [Window.points_rename] at hx hy
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hy
    exact mono (before _ ha _ hb)

theorem Window.rename_injective {g : ℕ → ℕ} (mono : StrictMono g) :
    Function.Injective (Window.rename g) := by
  rintro ⟨xs,top,l⟩ ⟨ys,other,k⟩ e
  change Window.mk (xs.map g) (g top) l = Window.mk (ys.map g) (g other) k at e
  obtain ⟨body,dest,step⟩ := Window.mk.inj e
  have be : xs = ys := (List.map_injective_iff.mpr mono.injective) body
  have te : top = other := mono.injective dest
  subst ys other k
  rfl

/-- Any separated receiving family containing the renamed native
windows already implies native separation. Thus this independently
ranked class is not a way to turn overlapping active rows into
separated ones by insertion of spacers. -/
theorem separated_reflects_rename {A B : Set Window} {g : ℕ → ℕ} (mono : StrictMono g)
    (H : SeparatedFacts B) (included : ∀ w ∈ A, w.rename g ∈ B) : SeparatedFacts A where
  increasing w hw := by
    have h := H.increasing (w.rename g) (included w hw)
    rw [Window.points_rename, List.pairwise_map] at h
    exact h.imp (fun he => mono.lt_iff_lt.mp he)
  fits w hw := by
    simpa [Window.rename] using H.fits (w.rename g) (included w hw)
  disjoint u hu v hv ne := by
    have new : u.rename g ≠ v.rename g := fun eq => ne (Window.rename_injective mono eq)
    rcases H.disjoint _ (included u hu) _ (included v hv) new with earlier | later
    · exact .inl ((before_rename_iff mono u v).mp earlier)
    · exact .inr ((before_rename_iff mono v u).mp later)

end LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Separated

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Separated.move_inc

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Separated.separatedSystem
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Separated.ranked_of_separated_cert

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Separated.before_rename_iff

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Separated.separated_reflects_rename
