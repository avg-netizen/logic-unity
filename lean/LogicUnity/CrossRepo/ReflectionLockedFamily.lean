import LogicUnity.CrossRepo.ReflectionLockedWindow
import LogicUnity.CrossRepo.ReflectionLockedBlockSum

/-! Any separated family of lockable active windows can be
certified as one well-founded system. Multiple high suitable
rows, and arbitrary mixed even rows, are allowed. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked

open Separated SingleChain
open LogicUnity.CrossRepo.ReflectionCompletion.BlockSum (World tag lt_iff block_tag point_tag)
open LogicUnity.CrossRepo.RawBLPWellFormed LogicUnity.CrossRepo.RawMacroLeaves
open LogicUnity.CrossRepo.RawAffineTransient LogicUnity.CrossRepo.RawOrderedCopy
open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA8

private theorem Packable.first_in_points {w : Window} (p : Packable w) :
    w.first ∈ w.points := by
  unfold Window.first Window.points
  rw [List.getD_eq_getElem _ _ (by have := p.fits; omega)]
  exact List.mem_append_left _ (List.getElem_mem _)

private theorem Packable.points_bounds {w : Window} (p : Packable w) {x : ℕ} (hx : x ∈ w.points) :
    w.first ≤ x ∧ x ≤ w.top := by
  rw [Window.points,List.mem_append,List.mem_singleton] at hx
  rcases hx with h | rfl
  · obtain ⟨i,hi,rfl⟩ := List.getElem_of_mem h
    have e := List.getD_eq_getElem w.body 0 hi
    exact ⟨e ▸ p.first_le_body hi,(e ▸ p.body_lt_top hi).le⟩
  · exact ⟨(p.first_lt_mid.trans (p.body_lt_top p.fits)).le,le_rfl⟩

private theorem same_head {A : Set Window} (sep : SeparatedFacts A)
    (pack : ∀ w ∈ A, Packable w)
    {v w : Window} (hv : v ∈ A) (hw : w ∈ A) (eq : v.first = w.first) :
    v = w := by
  by_contra! ne
  have fv := (pack v hv).first_in_points
  have fw := (pack w hw).first_in_points
  rcases sep.disjoint v hv w hw ne with before | after
  · exact (before _ fv _ fw).ne eq
  · exact (after _ fw _ fv).ne eq.symm

/-- Slot zero stays available below the first active window. -/
def HeadAt (A : Set Window) (i : ℕ) : Prop := ∃ w ∈ A, w.first+1=i

private noncomputable def indexFor (A : Set Window) (x : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (HeadAt A) (x+1)

private theorem index_le (A : Set Window) (x : ℕ) : indexFor A x ≤ x+1 := by
  classical
  exact Nat.findGreatest_le (P := HeadAt A) _

private theorem index_mono (A : Set Window) : Monotone (indexFor A) := by
  classical
  intro x y xy
  exact Nat.findGreatest_mono_right (HeadAt A) (Nat.succ_le_succ xy)

private theorem indexAt {A : Set Window} (sep : SeparatedFacts A)
    (pack : ∀ w ∈ A, Packable w) {w : Window} (hw : w ∈ A)
    {x : ℕ} (hx : x ∈ w.points) :
    indexFor A x = w.first+1 := by
  classical
  have lo : w.first+1 ≤ x+1 := Nat.succ_le_succ ((pack w hw).points_bounds hx).1
  have found : HeadAt A (w.first+1) := ⟨w,hw,rfl⟩
  have enough : w.first+1 ≤ indexFor A x := Nat.le_findGreatest (P := HeadAt A) lo found
  apply le_antisymm _ enough
  by_contra! gt
  have existsV : HeadAt A (indexFor A x) := Nat.findGreatest_spec (P := HeadAt A) lo found
  obtain ⟨v,hv,id⟩ := existsV
  have ne : w ≠ v := by rintro rfl; omega
  rcases sep.disjoint w hw v hv ne with wb | vb
  · have past := wb w.top (by simp [Window.points]) v.first (pack v hv).first_in_points
    have up := index_le A x
    have xTop := ((pack w hw).points_bounds hx).2
    omega
  · have past := vb v.first (pack v hv).first_in_points w.first (pack w hw).first_in_points
    omega

private noncomputable def localInside (A : Set Window) (pack : ∀ w ∈ A, Packable w)
    (i : ℕ) : LockedSys (Ω := Carrier) := by
  classical
  exact if h : HeadAt A i then localSystem h.choose (pack _ h.choose_spec.1) else emptyLocked

private noncomputable def pointInside (A : Set Window) (i x : ℕ) : Carrier := by
  classical
  exact if h : HeadAt A i then localChart h.choose x else low x

noncomputable def familySystem (A : Set Window) (pack : ∀ w ∈ A, Packable w) :
    LockedSys (Ω := World ℕ Carrier) :=
  orderedSum (localInside A pack) (by
    classical
    intro i x0 x1 x2 a b c e f
    by_cases h : HeadAt A i
    · rw [localInside,dif_pos h] at e f ⊢
      exact localPointer (pack _ h.choose_spec.1) _ _ _ _ _ _ e f
    · simp [localInside,h,emptyLocked] at e)

noncomputable def familyChart (A : Set Window) (x : ℕ) : World ℕ Carrier :=
  tag (indexFor A x) (pointInside A (indexFor A x) x)

theorem familyChart_strict (A : Set Window) (pack : ∀ w ∈ A, Packable w) :
    StrictMono (familyChart A) := by
  classical
  intro x y lt
  have order := index_mono A lt.le
  apply (lt_iff ..).mpr
  rcases eq_or_lt_of_le order with equal | strict
  · refine Or.inr ⟨equal,?_⟩
    change pointInside A (indexFor A x) x < pointInside A (indexFor A y) y
    rw [← equal]
    unfold pointInside
    split
    · rename_i h
      have lower : h.choose.first ≤ x := by
        have eq := h.choose_spec.2
        have bd := index_le A x
        omega
      exact localChart_inc (pack _ h.choose_spec.1) lower lt
    · exact Sum.Lex.inl_lt_inl_iff.mpr lt
  · exact Or.inl strict

private theorem choose_same {A : Set Window} (sep : SeparatedFacts A)
    (pack : ∀ w ∈ A, Packable w) {w : Window} (hw : w ∈ A)
    (h : HeadAt A (w.first+1)) : h.choose = w := by
  apply same_head sep pack h.choose_spec.1 hw
  have eq := h.choose_spec.2
  omega

theorem familyChart_on_window {A : Set Window} (sep : SeparatedFacts A)
    (pack : ∀ w ∈ A, Packable w) {w : Window} (hw : w ∈ A)
    {x : ℕ} (hx : x ∈ w.points) :
    familyChart A x = tag (w.first+1) (localChart w x) := by
  classical
  unfold familyChart
  rw [indexAt sep pack hw hx]
  have h : HeadAt A (w.first+1) := ⟨w,hw,rfl⟩
  unfold pointInside
  rw [dif_pos h,choose_same sep pack hw h]

theorem familyFact {A : Set Window} (sep : SeparatedFacts A)
    (pack : ∀ w ∈ A, Packable w) {w : Window} (hw : w ∈ A) :
    (familySystem A pack).Act (w.points.map (familyChart A)) w.step := by
  classical
  have e : w.points.map (familyChart A) = (w.points.map (localChart w)).map (tag (w.first+1)) := by
    rw [List.map_map]
    exact List.map_congr_left (fun _ hx => familyChart_on_window sep pack hw hx)
  rw [e]
  unfold familySystem
  apply orderedSum_fact
  have h : HeadAt A (w.first+1) := ⟨w,hw,rfl⟩
  unfold localInside
  rw [dif_pos h]
  have s := choose_same sep pack hw h
  change w.points.map (localChart w) = h.choose.points.map (localChart h.choose) ∧
    w.step = h.choose.step
  rw [s]
  exact ⟨rfl,rfl⟩

/-- Uniform outside-Clean class. It allows multiple suitable high
rows of arbitrary widths, provided their active windows are separated
and their initial completion pairs are adjacent. The canonical
diagram need not certify any of them. -/
theorem ranked_of_packable_separated {A : Set Window} (sep : SeparatedFacts A)
    (pack : ∀ w ∈ A, Packable w) {P : Pat} (v : Valid P) (m : MildTape P)
    (active : ∀ r ∈ P, 3 ≤ hd r →
      ∃ w ∈ A, w.points = r.1 ∧ w.step = r.2)
    (pointer : ∀ p i j, ([0,1,2,p,i,j],3) ∈ P →
      ∃ w ∈ A, w.points = [p,i,j] ∧ w.step = 1) :
    Ranked P := by
  letI : WellFoundedLT Carrier := ⟨Sum.lex_wf Nat.lt_wfRel.wf Nat.lt_wfRel.wf⟩
  apply ranked_of_locked (familySystem A pack) (θ := familyChart A) v m
  refine ⟨fun i j ij _ => familyChart_strict A pack ij,?_⟩
  intro r hr
  constructor
  · intro high
    obtain ⟨w,hw,points,step⟩ := active _ hr high
    have row := familyFact sep pack hw
    rw [points,step] at row
    exact row
  · rintro p i j rfl
    obtain ⟨w,hw,points,step⟩ := pointer p i j hr
    have row := familyFact sep pack hw
    rw [points,step] at row
    exact row

/-- Exactly the nonpassive demands of the native tape, without
requiring the caller to present auxiliary windows. -/
def ofRow (r : Row × ℕ) : Window := ⟨r.1.dropLast,r.1.getLastD 0,r.2⟩

theorem ofRow_points {r : Row × ℕ} (ne : r.1 ≠ []) :
    (ofRow r).points = r.1 := by
  unfold ofRow Window.points
  rcases List.eq_nil_or_concat r.1 with h | ⟨s,a,h⟩
  · exact (ne h).elim
  · rw [h]
    change (s.concat a).dropLast ++ [(s.concat a).getLastD 0] = s.concat a
    simp

private theorem ofRow_packable {r : Row × ℕ} {i : ℕ} (row : RowAt i r)
    (adj : suitable r.1 = true → gapHi r = gapLo r+1) :
    Packable (ofRow r) := by
  have length := row.nontrivial
  have ne : r.1 ≠ [] := by intro e; simp [e] at length
  have points := ofRow_points ne
  have fit := row.step_fits
  have wf : r.2 < r.1.dropLast.length := by rw [List.length_dropLast]; omega
  refine ⟨points.symm ▸ row.increasing,row.step_pos,wf,?_,?_⟩
  · rw [points]
    change r.1.length ≤ 2*r.2+2
    have shape := row.step
    rcases shape with h | h | h <;> omega
  · intro odd
    have len := odd.1
    have l2 := odd.2
    rw [points] at len
    change r.1.length = 2*r.2+1 at len
    change 2≤r.2 at l2
    have suit : suitable r.1 = true := by
      have big : 3<r.1.length := by omega
      have rem : r.1.length%2=1 := by omega
      simp [suitable,big,rem]
    have small : r.2-1<r.1.dropLast.length := by omega
    have eL : (ofRow r).leftPin = gapLo r := by
      unfold Window.leftPin ofRow gapLo
      rw [List.getD_eq_getElem _ _ small,List.getElem_dropLast,
        List.getD_eq_getElem _ _ (by omega)]
    have eR : (ofRow r).mid = gapHi r := by
      unfold Window.mid ofRow gapHi
      rw [List.getD_eq_getElem _ _ wf,List.getElem_dropLast,
        List.getD_eq_getElem _ _ (by omega)]
    rw [eR,eL,adj suit]

def NativeWindows (P : Pat) : Set Window := {w |
  (∃ r ∈ P, 3 ≤ hd r ∧ w=ofRow r) ∨
  (∃ p i j, ([0,1,2,p,i,j],3) ∈ P ∧ w=⟨[p,i],j,1⟩)}

private theorem native_packable {P : Pat} (v : Valid P)
    (adj : ∀ r ∈ P, 3 ≤ hd r → suitable r.1=true → gapHi r=gapLo r+1) :
    ∀ w ∈ NativeWindows P, Packable w := by
  intro w inSet
  rcases inSet with ⟨r,hr,high,rfl⟩ | ⟨p,i,j,hr,rfl⟩
  · obtain ⟨_,row⟩ := row_mem v hr
    exact ofRow_packable row (adj _ hr high)
  · obtain ⟨_,row⟩ := row_mem v hr
    have sort := row.increasing
    have three : [p,i,j].Pairwise (· < ·) :=
      (List.pairwise_cons.mp (List.pairwise_cons.mp
        (List.pairwise_cons.mp sort).2).2).2
    refine ⟨by simpa [Window.points] using three,by simp,by simp,by simp [Window.points],?_⟩
    intro bad
    have e := bad.2
    contradiction

/-- Direct syntactic criterion: no bound on the number or width of
windows. Suitable high rows are allowed exactly as demanded by
the locked construction, provided their native middle pins are
consecutive and active pin hulls do not meet. -/
theorem ranked_of_native_separated_locked {P : Pat} (v : Valid P) (m : MildTape P)
    (adj : ∀ r ∈ P, 3 ≤ hd r → suitable r.1 = true → gapHi r = gapLo r+1)
    (apart : ∀ u ∈ NativeWindows P, ∀ w ∈ NativeWindows P, u ≠ w → Before u w ∨ Before w u) :
    Ranked P := by
  let A := NativeWindows P
  have pack : ∀ w ∈ A, Packable w := native_packable v adj
  have sep : SeparatedFacts A :=
    ⟨fun w h => (pack w h).sorted,fun w h => (pack w h).fits,apart⟩
  apply ranked_of_packable_separated sep pack v m
  · intro r hr high
    obtain ⟨_,row⟩ := row_mem v hr
    have size := row.nontrivial
    exact ⟨ofRow r,Or.inl ⟨r,hr,high,rfl⟩,
      ofRow_points (by intro e; simp [e] at size),rfl⟩
  · intro p i j mem
    exact ⟨⟨[p,i],j,1⟩,Or.inr ⟨p,i,j,mem,rfl⟩,rfl,rfl⟩

end LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.familyFact
#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.ranked_of_packable_separated

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.ranked_of_native_separated_locked
