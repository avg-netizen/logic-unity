import LogicUnity.CrossRepo.CapCeiling

/-! The number of positive sources above the floor bounds the level needed
for a minimal finite epsilon assignment. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61
open scoped Ordinal Classical
universe u
private abbrev O := Ordinal.{0}
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {R : Rows}

omit [Fintype ι] in
private theorem lower_positive_atom (hR : presents (·≤1) true R)
    {g : ι→O} {p y : O} (S : Finset ι) (t : ι→EpsTerm ι)
    (gm : StrictMono g) (ge : ∀ i,(ω:O)^g i=g i)
    (tv : ∀ i∈S,(t i).Valid g)
    (pos : ∀ i∈S,R 1 (g i) ((t i).val g))
    (j : ι) (py : p<y) (ye : (ω:O)^y=y) (yj : y≤g j) (before : ∀ i,i<j → g i<y) :
    ∃ h : ι→O, StrictMono h ∧ (∀ i,(ω:O)^h i=h i) ∧
      (∀ i∈S.erase j,R 1 (h i) ((t i).val h)) ∧ h≤g ∧
      (∀ i,g i≤p → h i=g i) ∧ (∀ i,p<g i → p<h i) ∧ h j=y ∧ ∀ i, i≠j → h i=g i := by
  let h := Function.update g j y
  have hj : h j=y := Function.update_self _ _ _
  have eq (i : ι) (n : i≠j) : h i=g i := Function.update_of_ne n _ _
  have le : h≤g := by
    intro i
    by_cases e : i=j
    · subst i
      exact hj.trans_le yj
    · exact (eq i e).le
  have hm : StrictMono h := by
    intro i k ik
    by_cases e : k=j
    · subst k
      exact (le i).trans_lt ((before i ik).trans_eq hj.symm)
    · exact (le i).trans_lt ((gm ik).trans_eq (eq k e).symm)
  have he (i : ι) : (ω:O)^h i=h i := by
    by_cases e : i=j
    · subst i
      rwa [hj]
    · rw [eq i e,ge]
  refine ⟨h,hm,he,?_,le,fun i ip=>eq i (fun e=>py.not_ge (yj.trans (e ▸ ip))),?_,hj,eq⟩
  · intro i hmem
    obtain ⟨ne,is'⟩ := Finset.mem_erase.mp hmem
    have iv := tv i is'
    have bound : h i≤(t i).val h := le_of_not_gt
      ((EpsTerm.lt_transport gm hm ge he iv
        (show (EpsTerm.eps i).Valid g from trivial) (EpsTerm.transfer_valid gm hm ge he _ iv)
        (show (EpsTerm.eps i).Valid h from trivial)).not.mp (presented_row_le hR le_rfl (pos i is')).not_gt)
    apply rowOne_between hR le_rfl bound ((t i).val_mono_atoms le)
    rw [eq i ne]
    exact pos i is'
  · intro i pi
    by_cases e : i=j
    · exact py.trans_eq (e ▸ hj.symm)
    · exact pi.trans_eq (eq i e).symm


-- A doubled upper bound contains all markers used by hereditary terms.
private theorem double_marker_closed {B : O} (bp : 0<B) (D : O) :
    MarkerClosed B (D+D) := by
  intro s q ub
  have L : (ω:O)^s ≤ D := by
    by_contra! h
    exact ub.not_gt ((isPrincipal_add_omega0_opow s) h h)
  by_cases z : s=0
  · subst s
    rw [opow_zero] at q
    exact (q.not_ge (Order.one_le_iff_pos.mpr bp)).elim
  exact add_le_add L ((trailingPower_le (pos_of_ne_zero z)).trans
    ((right_le_opow s one_lt_omega0).trans L))

/-- If all atoms are below a reachable epsilon point, one finite copy
lowers the entire suffix starting at the reaching source. -/
private theorem lower_positive_suffix (hR : presents (·≤1) true R)
    {g : ι→O} {p B L : O} (S : Finset ι) (t : ι→EpsTerm ι)
    (gm : StrictMono g) (ge : ∀ i,(ω:O)^g i=g i)
    (tv : ∀ i∈S,(t i).Valid g)
    (pos : ∀ i∈S,R 1 (g i) ((t i).val g))
    (pB : p<B) (be : (ω:O)^B=B) (leps : (ω:O)^L=L)
    (bl : B<L) (reach : R 1 B L) (bound : ∀ i,g i<L) :
    ∃ h : ι→O, StrictMono h ∧ (∀ i,(ω:O)^h i=h i) ∧
      (∀ i∈S,R 1 (h i) ((t i).val h)) ∧ h≤g ∧
      (∀ i,g i≤p → h i=g i) ∧ (∀ i,p<g i → p<h i) ∧ ∀ i,h i<B := by
  let T := fun i=>(t i).val g
  let D := max B (max (Finset.univ.sup g) (S.sup T))
  have BD : B≤D := le_max_left _ _
  have DL : D<L := max_lt bl (max_lt
    ((Finset.sup_lt_iff (epsilon_pos leps)).mpr (fun i _=>bound i))
    ((Finset.sup_lt_iff (epsilon_pos leps)).mpr
      (fun i _=>(t i).val_below_epsilon_of_atoms leps g (fun k _=>bound k))))
  have principal : IsPrincipal (·+·) L := leps ▸ isPrincipal_add_omega0_opow _
  have edge := rowOne_between hR le_rfl
    ((BD.trans le_self_add).trans (Order.le_succ _)) (Order.succ_le_of_lt (principal DL DL)) reach
  have atoms (i : ι) : g i≤D+D := (Finset.le_sup (f:=g) (Finset.mem_univ i)).trans
    (((le_max_left _ _).trans (le_max_right _ _)).trans le_self_add)
  have targets (i : ι) (hi : i∈S) : (t i).val g≤D+D := (Finset.le_sup (f:=T) hi).trans
    (((le_max_right _ _).trans (le_max_right _ _)).trans le_self_add)
  obtain ⟨h,hm,he,hp,left,_,mid⟩ := lower_interval_of_marker_closed hR S t gm ge be
    pB (add_le_add BD BD) (double_marker_closed (epsilon_pos be) D)
    edge tv (fun i hi _ _=>targets i hi) pos
  have small (i : ι) : h i<B ∧ h i≤g i := by
    rcases lt_or_ge (g i) B with hi|hi
    · rw [left i hi]
      exact ⟨hi,le_rfl⟩
    · have lt := (mid i hi (atoms i)).2
      exact ⟨lt,lt.le.trans hi⟩
  refine ⟨h,hm,he,hp,fun i=>(small i).2,fun i ip=>left i (ip.trans_lt pB),?_,
    fun i=>(small i).1⟩
  intro i pi
  rcases lt_or_ge (g i) B with hi|hi
  · exact pi.trans_eq (left i hi).symm
  · exact (mid i hi (atoms i)).1

set_option maxHeartbeats 1500000 in
/-- Every active positive source costs at most one successor level.
The first crossing atom is placed at B. Its required target is then
inside the next lower-level ceiling by induction. A finite copy of
that whole suffix gives the strict decrease even in the equality case. -/
theorem minimal_card_ceiling (hR : presents (·≤1) true R)
    {g : ι→O} {p B : O} (S : Finset ι) (t : ι→EpsTerm ι)
    (gm : StrictMono g) (ge : ∀ i,(ω:O)^g i=g i)
    (tv : ∀ i∈S,(t i).Valid g)
    (pos : ∀ i∈S,R 1 (g i) ((t i).val g))
    (minimal : ∀ h : ι→O, StrictMono h → (∀ i,(ω:O)^h i=h i) →
      (∀ i∈S,R 1 (h i) ((t i).val h)) → (∀ i,g i≤p → h i=g i) →
      (∀ i,p<g i → p<h i) → ¬h<g)
    (n : ℕ) (pB : p<B) (b : B∈level R n)
    (count : (S.filter (fun i=>p<g i)).card < n) :
    ∀ i,g i<B := by
  induction n generalizing g p B S with
  | zero => exact (Nat.not_lt_zero _ count).elim
  | succ n ih =>
    intro i
    by_contra! bi
    let A := Finset.univ.filter (fun k=>B≤g k)
    have ai : i∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ _,bi⟩
    let j := A.min' ⟨i,ai⟩
    have bj : B≤g j := (Finset.mem_filter.mp (show j∈A from Finset.min'_mem _ _)).2
    have before (k : ι) (kj : k<j) : g k<B :=
      lt_of_not_ge fun bk=>kj.not_ge (Finset.min'_le A k
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _,bk⟩))
    have pj := pB.trans_le bj
    have js : j∈S := by
      by_contra no
      let D := Finset.univ.filter (fun k=>k<j)
      have sb : D.sup g<B := (Finset.sup_lt_iff (epsilon_pos (level_epsilon _ b))).mpr
        fun k kd=>before k (Finset.mem_filter.mp kd).2
      obtain ⟨y,yb,hy,yl⟩ := level_succ_cofinal hR b _ (max_lt pB sb)
      obtain ⟨h,hm,he,hp,le,fix,high,hj,_⟩ := lower_positive_atom hR S t gm ge tv pos j
        ((le_max_left _ _).trans_lt hy) (level_epsilon _ yl) (yb.le.trans bj)
        (fun k kj=>(Finset.le_sup (f:=g) (show k∈D from Finset.mem_filter.mpr
          ⟨Finset.mem_univ _,kj⟩)).trans_lt ((le_max_right _ _).trans_lt hy))
      rw [Finset.erase_eq_of_notMem no] at hp
      exact minimal h hm he hp fix high ⟨le,fun gh=>(hj.trans_lt (yb.trans_le bj)).not_ge (gh j)⟩
    -- Place j at B and temporarily omit only its own reach condition.
    obtain ⟨w,wm,we,wp,wg,wfix,whigh,wj,_⟩ :=
      lower_positive_atom hR S t gm ge tv pos j pB (level_epsilon _ b) bj before
    obtain ⟨h,hm,he,hp,hw,hfix,hhigh,hmin⟩ :=
      positive_minimal (p:=B) (S.erase j) t wm we wp
    have hj : h j=B := (hfix j wj.le).trans wj
    let L := nextEpsLevel hR B n
    have nxt := nextEpsLevel_isLeast hR B n
    have reach : R 1 B L := by
      obtain ⟨_,_,least,r⟩ := b
      change R 1 B (nextEpsLevel hR B n)
      exact (least.unique nxt) ▸ r
    have hl := hw.trans wg
    have valid (i : ι) (is' : i∈S) := EpsTerm.transfer_valid gm hm ge he _ (tv i is')
    have fewer : ((S.erase j).filter (fun i=>B<h i)).card <
        (S.filter (fun i=>p<g i)).card := by
      apply Finset.card_lt_card
      constructor
      · intro k hk
        obtain ⟨ks,bk⟩ := Finset.mem_filter.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase ks,(pB.trans bk).trans_le (hl k)⟩
      · intro back
        have bad := back (Finset.mem_filter.mpr ⟨js,pj⟩)
        exact (Finset.mem_erase.mp (Finset.mem_filter.mp bad).1).1 rfl
    have bound := ih (S.erase j) hm he
      (fun k ks=>valid k (Finset.mem_of_mem_erase ks)) hp hmin nxt.1.2 nxt.1.1
      (fewer.trans_le (Nat.le_of_lt_succ count))
    have small : (t j).val h<L :=
      (t j).val_below_epsilon_of_atoms (level_epsilon _ nxt.1.1) h (fun k _=>bound k)
    have start : h j≤(t j).val h := le_of_not_gt
      ((EpsTerm.lt_transport gm hm ge he (tv j js)
        (show (EpsTerm.eps j).Valid g from trivial) (valid j js)
        (show (EpsTerm.eps j).Valid h from trivial)).not.mp
        (presented_row_le hR le_rfl (pos j js)).not_gt)
    have all (k : ι) (ks : k∈S) : R 1 (h k) ((t k).val h) := by
      by_cases e : k=j
      · subst k
        exact rowOne_between hR le_rfl start small.le (hj.symm ▸ reach)
      · exact hp k (Finset.mem_erase.mpr ⟨e,ks⟩)
    have fix (k : ι) (kp : g k≤p) : h k=g k :=
      (hfix k ((wg k).trans (kp.trans pB.le))).trans (wfix k kp)
    have high (k : ι) (pk : p<g k) : p<h k := by
      rcases le_or_gt (w k) B with kb|bk
      · exact (whigh k pk).trans_eq (hfix k kb).symm
      · exact pB.trans (hhigh k bk)
    obtain ⟨k,km,ke,kp,kh,kfix,khigh,kb⟩ := lower_positive_suffix hR S t hm he valid all
      pB (level_epsilon _ b) (level_epsilon _ nxt.1.1) nxt.1.2 reach bound
    exact minimal k km ke kp
      (fun l lp=>(kfix l ((hl l).trans lp)).trans (fix l lp))
      (fun l pl=>khigh l (high l pl))
      ⟨kh.trans hl,fun gk=>(kb j).not_ge (bj.trans (gk j))⟩

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.minimal_card_ceiling
