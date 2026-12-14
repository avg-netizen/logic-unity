import LogicUnity.CrossRepo.ReflectionLayeredLocked
import LogicUnity.CrossRepo.ReflectionLockedFamily

/-! Rank native Mild tapes with a graph of bottom-anchor pointer
triples and arbitrary lockable high rows between consecutive anchors.
Horizontal pointer hulls may nest or cross the high windows. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.Layered

open LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawMacroLeaves
open RecursiveTriples Separated
open Ordinal Cardinal Set

def PointerRow (P : Pat) (p i j : ℕ) : Prop := ([0,1,2,p,i,j],3)∈P
def AnchorName (P : Pat) (n : ℕ) : Prop :=
  ∃ p i j, PointerRow P p i j ∧ (n=p ∨ n=i ∨ n=j)
def PointerRoof (P : Pat) (j : ℕ) : Prop := ∃ p i, PointerRow P p i j
def NeverReenter (P : Pat) : Prop :=
  ∀ p i j, PointerRow P p i j → ¬PointerRoof P p ∧ ¬PointerRoof P i

private theorem pointer_shape {P : Pat} (v : Valid P) {p i j : ℕ} (h : PointerRow P p i j) :
    p < i ∧ j = i+1 := by
  obtain ⟨n,r⟩ := row_mem v h
  have pair := (List.pairwise_cons.mp (List.pairwise_cons.mp
    (List.pairwise_cons.mp r.increasing).2).2).2
  have pi : p < i := (List.pairwise_cons.mp pair).1 i (by simp)
  have owner : i = n := by simpa [fromEnd] using r.own
  have next : j = n+1 := by simpa [fromEnd] using r.next
  exact ⟨pi,owner.symm ▸ next⟩

private noncomputable abbrev κ : Cardinal.{0} := ℵ_ (0+1)
private abbrev I := RegPoint κ
private theorem unc : ℵ₀<κ := by simp

private noncomputable def sites (P : Pat) (X : ℕ → I) (i : ℕ) : I := by
  classical
  exact if PointerRoof P i then regSucc unc (X (i-1)) else X i

private theorem site_low {P : Pat} {X : ℕ → I} {i : ℕ} (h : ¬PointerRoof P i) :
    sites P X i=X i := by
  classical
  exact if_neg h

private theorem site_roof {P : Pat} {X : ℕ → I} {i : ℕ} (h : PointerRoof P i) :
    sites P X i=regSucc unc (X (i-1)) := by
  classical
  exact if_pos h

private theorem sites_strict {P : Pat} (v : Valid P) {X : ℕ → I}
    (inc : StrictMono X) (gap : ∀ i, regSucc unc (X i)<X (i+1)) : StrictMono (sites P X) := by
  intro i j ij
  have le (k : ℕ) : sites P X k≤X k := by
    by_cases e : PointerRoof P k
    · rw [site_roof e]
      obtain ⟨p,n,r⟩ := e
      have e' : k-1+1=k := by have := (pointer_shape v r).2; omega
      exact (e' ▸ gap (k-1)).le
    · rw [site_low e]
  by_cases hj : PointerRoof P j
  · rw [site_roof hj]
    exact ((le _).trans (inc.monotone (Nat.le_pred_of_lt ij))).trans_lt (point_lt_succ unc _)
  · rw [site_low hj]
    exact (le _).trans_lt (inc ij)

private def Marked (P : Pat) (n : ℕ) : Prop := n=0 ∨ AnchorName P n
private noncomputable def slot (P : Pat) (x : ℕ) : ℕ := by
  classical
  exact Nat.findGreatest (Marked P) x

private theorem slot_le (P : Pat) (x : ℕ) : slot P x≤x := by
  classical
  exact Nat.findGreatest_le (P := Marked P) _

private theorem slot_mono (P : Pat) : Monotone (slot P) := by
  classical
  exact fun _ _ h => Nat.findGreatest_mono_right _ h

private theorem slot_active (P : Pat) (x : ℕ) (a : AnchorName P x) : slot P x=x := by
  classical
  exact le_antisymm (slot_le P _) (Nat.le_findGreatest (P := Marked P) le_rfl (Or.inr a))

private theorem slot_same {P : Pat} {x y : ℕ} (xy : x≤y)
    (empty : ∀ n, x<n → n≤y → ¬AnchorName P n) : slot P y=slot P x := by
  classical
  apply le_antisymm _ (slot_mono P xy)
  by_contra! bad
  have w : Marked P (slot P y) := Nat.findGreatest_spec (P := Marked P)
    (Nat.zero_le y) (Or.inl rfl)
  have past : x < slot P y := by
    by_contra! ss
    exact (not_le_of_gt bad) (Nat.le_findGreatest (P := Marked P) ss w)
  exact w.elim (fun e => by omega) (empty _ past (slot_le P y))

private abbrev Inner := ReflectionCompletion.BlockSum.World ℕ SingleChain.Carrier
private noncomputable def diagram (P : Pat) (A : Set Window) (X : ℕ → I) (n : ℕ) :
    Layered.Carrier I Inner := by
  classical
  exact if AnchorName P n then anchor (sites P X n)
    else fiber (sites P X (slot P n)) (familyChart A n)

private theorem diagram_anchor {P : Pat} {A : Set Window} {X : ℕ → I} {n : ℕ}
    (h : AnchorName P n) : diagram P A X n=anchor (sites P X n) := by
  classical exact if_pos h

private theorem diagram_fiber {P : Pat} {A : Set Window} {X : ℕ → I} {n : ℕ}
    (h : ¬AnchorName P n) :
    diagram P A X n=fiber (sites P X (slot P n)) (familyChart A n) := by
  classical exact if_neg h

private theorem diagram_strict {P : Pat} {A : Set Window} {X : ℕ → I}
    (ss : StrictMono (sites P X)) (pack : ∀ w∈A,Packable w) :
    StrictMono (diagram P A X) := by
  intro i j ij
  have f := familyChart_strict A pack
  by_cases ia : AnchorName P i <;> by_cases ja : AnchorName P j
  · rw [diagram_anchor ia,diagram_anchor ja]
    exact (ReflectionCompletion.BlockSum.lt_iff ..).2 (Or.inl (ss ij))
  · rw [diagram_anchor ia,diagram_fiber ja]
    have le : i≤slot P j := (slot_active _ _ ia) ▸ slot_mono P ij.le
    rcases le.lt_or_eq with gt | e
    · exact (ReflectionCompletion.BlockSum.lt_iff ..).2 (Or.inl (ss gt))
    · exact (ReflectionCompletion.BlockSum.lt_iff ..).2
        (Or.inr ⟨congrArg (sites P X) e,WithBot.bot_lt_coe _⟩)
  · rw [diagram_fiber ia,diagram_anchor ja]
    exact (ReflectionCompletion.BlockSum.lt_iff ..).2 (Or.inl (ss ((slot_le P _).trans_lt ij)))
  · rw [diagram_fiber ia,diagram_fiber ja]
    rcases (slot_mono P ij.le).lt_or_eq with gt | e
    · exact (ReflectionCompletion.BlockSum.lt_iff ..).2 (Or.inl (ss gt))
    · exact (ReflectionCompletion.BlockSum.lt_iff ..).2
        (Or.inr ⟨congrArg (sites P X) e,WithBot.coe_lt_coe.mpr (f ij)⟩)

theorem ranked_of_nested_windows {P : Pat} {A : Set Window}
    (v : Valid P) (m : MildTape P) (nr : NeverReenter P)
    (sep : SeparatedFacts A) (pack : ∀ w∈A,Packable w)
    (active : ∀ r∈P, 3≤hd r → ∃ w∈A, w.points=r.1 ∧ w.step=r.2)
    (between : ∀ w∈A, ∀ n, w.first≤n → n≤w.top → ¬AnchorName P n) : Ranked P := by
  let q : I := ⟨0,ord_pos.mpr (zero_le.trans_lt unc)⟩
  obtain ⟨X,_,inc,gap,_,edges⟩ := countable_marked_ladder q
  letI : WellFoundedLT SingleChain.Carrier := ⟨Sum.lex_wf Nat.lt_wfRel.wf Nat.lt_wfRel.wf⟩
  letI : WellFoundedLT Inner := ⟨(wellFounded_lt (α := ℕ)).prod_lex wellFounded_lt⟩
  letI : WellFoundedLT (Layered.Carrier I Inner) :=
    ⟨(wellFounded_lt (α := I)).prod_lex (wellFounded_lt (α := WithBot Inner))⟩
  let S := familySystem A pack
  apply ranked_of_locked (system S) v m (θ := diagram P A X)
  refine ⟨fun _ _ ij _ => diagram_strict (sites_strict v inc gap) pack ij,?_⟩
  intro r hr
  refine ⟨?_,?_⟩
  · intro high
    obtain ⟨w,hw,points,step⟩ := active _ hr high
    have fact := familyFact sep pack hw
    let i := sites P X (slot P w.first)
    have carried := local_fact S i fact
    have map_eq : w.points.map (diagram P A X) = (w.points.map (familyChart A)).map (fiber i) := by
      rw [List.map_map]
      apply List.map_congr_left
      intro n hn
      have bd := (pack w hw).points_bounds hn
      rw [diagram_fiber (between _ hw n bd.1 bd.2),
        slot_same bd.1 (fun x lo hi => between _ hw x lo.le (hi.trans bd.2))]
      rfl
    rw [← points,← step,map_eq]
    exact carried
  · rintro p i j rfl
    have hp : AnchorName P p := ⟨p,i,j,hr,Or.inl rfl⟩
    have hi : AnchorName P i := ⟨p,i,j,hr,Or.inr (Or.inl rfl)⟩
    have hj : AnchorName P j := ⟨p,i,j,hr,Or.inr (Or.inr rfl)⟩
    have no := nr p i j hr
    have shp := pointer_shape v hr
    rw [diagram_anchor hp,diagram_anchor hi,diagram_anchor hj,site_low no.1,site_low no.2,
      site_roof ⟨p,i,hr⟩,shp.2,Nat.add_sub_cancel]
    exact horizontal_fact S (top_down (edges _ _ shp.1)
      (point_lt_succ unc _) (point_lt_succ unc _))

def HighWindows (P : Pat) : Set Window :=
  {w | ∃ r∈P, 3≤hd r ∧ w=ofRow r}

/-- Direct criterion on the literal native rows. Only the high
windows must be disjoint, and their address hulls avoid the bottom
anchors. A pointer may span any number of those windows. -/
theorem ranked_of_layered_native {P : Pat} (v : Valid P) (m : MildTape P)
    (nr : NeverReenter P)
    (adj : ∀ r∈P, 3≤hd r → suitable r.1=true → gapHi r=gapLo r+1)
    (apart : ∀ u∈HighWindows P, ∀ w∈HighWindows P, u≠w → Before u w ∨ Before w u)
    (between : ∀ w∈HighWindows P, ∀ n, w.first≤n → n≤w.top → ¬AnchorName P n) :
    Ranked P := by
  have pack : ∀ w∈HighWindows P,Packable w := by
    rintro _ ⟨r,hr,high,rfl⟩
    obtain ⟨_,row⟩ := row_mem v hr
    exact ofRow_packable row (adj _ hr high)
  have sep : SeparatedFacts (HighWindows P) :=
    ⟨fun w h => (pack _ h).sorted,fun w h => (pack _ h).fits,apart⟩
  apply ranked_of_nested_windows v m nr sep pack _ between
  intro r hr high
  obtain ⟨_,row⟩ := row_mem v hr
  have size := row.nontrivial
  exact ⟨ofRow r,⟨r,hr,high,rfl⟩,ofRow_points (by intro bad; simp [bad] at size),rfl⟩

end LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.Layered

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.Layered.ranked_of_nested_windows

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.CleanRows.Locked.Layered.ranked_of_layered_native
