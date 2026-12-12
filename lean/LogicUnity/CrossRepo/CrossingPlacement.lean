import LogicUnity.CrossRepo.UniqueCrossing
import Proofs.Dec9.IV6HereditaryMarkerTransport

/-! A finite family of hereditary terminal profiles can be made
exact simultaneously by descending among positive assignments. A
single finite copy lowers all the atoms of an overshot interval. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.Dec9.IV6
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
universe u
variable {ι : Type u} [LinearOrder ι] [Fintype ι] {R : Rows}
set_option maxHeartbeats 3000000

omit [Fintype ι] in
/-- Each selected descendant's positive endpoint stays within the ancestor's cap
under any ordered epsilon valuation. -/
private theorem moved_reach_nested (hR : presents (·≤1) true R)
    {f g : ι→O} {i j : ι} {s t : EpsTerm ι}
    (fm : StrictMono f) (fe : ∀ i,(ω:O)^f i=f i)
    (gm : StrictMono g) (ge : ∀ i,(ω:O)^g i=g i)
    (sv : s.Valid f) (tv : t.Valid f)
    (sc : RowOneExactCap R (f i) (s.val f)) (tc : R 1 (f j) (t.val f))
    (ij : i≤j) (under : g j≤s.val g) : t.val g≤s.val g := by
  have sg := EpsTerm.transfer_valid fm gm fe ge _ sv
  have tg := EpsTerm.transfer_valid fm gm fe ge _ tv
  have inner := (EpsTerm.lt_transport fm gm fe ge sv
    (show (EpsTerm.eps j).Valid f from trivial) sg
    (show (EpsTerm.eps j).Valid g from trivial)).not
  have hit := (sc.2 _ (fm.monotone ij)).mpr (le_of_not_gt (inner.mpr under.not_gt))
  have bound := (sc.2 _ ((fm.monotone ij).trans (presented_row_le hR le_rfl tc))).mp
    (rowOne_transitive hR le_rfl hit tc)
  exact le_of_not_gt ((EpsTerm.lt_transport fm gm fe ge sv tv sg tg).not.mp bound.not_gt)

omit [Fintype ι] in
/-- Each selected descendant's cap stays within the ancestor's cap
under any ordered epsilon valuation. -/
theorem moved_caps_nested (hR : presents (·≤1) true R)
    {f g : ι→O} {i j : ι} {s t : EpsTerm ι}
    (fm : StrictMono f) (fe : ∀ i,(ω:O)^f i=f i)
    (gm : StrictMono g) (ge : ∀ i,(ω:O)^g i=g i)
    (sv : s.Valid f) (tv : t.Valid f)
    (sc : RowOneExactCap R (f i) (s.val f)) (tc : RowOneExactCap R (f j) (t.val f))
    (ij : i≤j) (under : g j≤s.val g) : t.val g≤s.val g := by
  exact moved_reach_nested hR fm fe gm ge sv tv sc ((tc.2 _ tc.1).mpr le_rfl) ij under

/-- Copy all selected cap endpoints inside a marker-closed interval
at once. The copy is extended by the identity above the interval. -/
theorem lower_interval_of_marker_closed (hR : presents (·≤1) true R)
    {g : ι→O} {p a c : O} (S : Finset ι) (t : ι→EpsTerm ι)
    (gm : StrictMono g) (ge : ∀ i,(ω:O)^g i=g i)
    (ae : (ω:O)^a=a) (pa : p<a) (double : a+a≤c) (closed : MarkerClosed a c)
    (reach : R 1 a (Order.succ c))
    (valid : ∀ j∈S,(t j).Valid g)
    (nested : ∀ j∈S,a≤g j → g j≤c → (t j).val g≤c)
    (pos : ∀ j∈S,R 1 (g j) ((t j).val g)) :
    ∃ h : ι→O,StrictMono h ∧ (∀ i,(ω:O)^h i=h i) ∧ (∀ i∈S,R 1 (h i) ((t i).val h)) ∧
      (∀ j,g j<a → h j=g j) ∧ (∀ j,c<g j → h j=g j) ∧
      ∀ j,a≤g j → g j≤c → p<h j ∧ h j<a := by
  have ac : a≤c := le_self_add.trans double
  let K := S.filter fun j=>a≤g j ∧ g j≤c
  have traces (j : K) : HereditaryTrace R g a c (t j.val).val := by
    obtain ⟨js,aj,jc⟩ := Finset.mem_filter.mp j.property
    exact hereditary_trace hR gm ge ae closed _ (valid j.val js) (nested j.val js aj jc)
  choose D member bounded force using traces
  let A := Finset.univ.filter fun j : ι=>g j≤c
  let F : Finset O := {0,p} ∪ (A.image g ∪
    (A.image (fun j=>g j+g j) ∪ Finset.univ.biUnion D))
  have inA (j : ι) (jc : g j≤c) : j∈A := Finset.mem_filter.mpr ⟨Finset.mem_univ j,jc⟩
  have dbl (j : ι) (jc : g j≤c) : g j+g j≤c := by
    rcases lt_trichotomy (g j) a with l|e|r
    · exact ((ae ▸ isPrincipal_add_omega0_opow a : IsPrincipal (·+·) a) l l).le.trans ac
    · rw [e]
      exact double
    · have mark := closed (g j) (r.trans_eq (ge j).symm) ((ge j).trans_le jc)
      have tp : trailingPower (g j)=g j := le_antisymm (trailingPower_le (epsilon_pos (ge j)))
        ((powOmega_dvd_trailingPower_iff (epsilon_pos (ge j)) _).mp (by rw [ge j]))
      rwa [ge j,tp] at mark
  have below (x : O) (xf : x∈F) : x≤c := by
    rcases Finset.mem_union.mp xf with base|rest
    · simp only [Finset.mem_insert,Finset.mem_singleton] at base
      rcases base with rfl|rfl
      · exact zero_le
      · exact pa.le.trans ac
    rcases Finset.mem_union.mp rest with atoms|rest
    · obtain ⟨j,jA,rfl⟩ := Finset.mem_image.mp atoms
      exact (Finset.mem_filter.mp jA).2
    rcases Finset.mem_union.mp rest with doubles|terms
    · obtain ⟨j,jA,rfl⟩ := Finset.mem_image.mp doubles
      exact dbl j (Finset.mem_filter.mp jA).2
    · obtain ⟨j,_,xd⟩ := Finset.mem_biUnion.mp terms
      exact bounded j x xd
  obtain ⟨v,vb,vfix,order,rows,add⟩ :=
    ((rowOne_iff_finiteCopy hR le_rfl _ _).mp reach).2 F
      (fun x hx=>(below x hx).trans_lt (Order.lt_succ _))
  let w (x : O) := if x≤c then v x else x
  have agree (x : O) (xf : x∈F) : w x=v x := if_pos (below x xf)
  have fixed (x : O) (xf : x∈F) (xa : x<a) : w x=x := (agree x xf).trans (vfix x xf xa)
  have mono : StrictMonoOn w (F : Set O) := by
    intro x xf y yf xy
    rw [agree x xf,agree y yf]
    exact lt_of_not_ge fun le=>xy.not_ge ((order y yf x xf).mpr le)
  have posA := epsilon_pos ae
  have zeroF : (0:O)∈F := Finset.mem_union_left _ (by simp)
  have pF : p∈F := Finset.mem_union_left _ (by simp)
  have C : AddCopy R 1 F w := by
    refine ⟨mono,fun x xf=>⟨fun e=>(congrArg w e).trans (fixed _ zeroF posA),
      fun e=>mono.injOn xf zeroF (e.trans (fixed _ zeroF posA).symm)⟩,?_,?_⟩
    · intro x xf y yf z zf eq
      rw [agree x xf,agree y yf,agree z zf]
      exact (add rfl x xf y yf z zf).mp eq
    · intro k hk x xf y yf hit
      rw [agree x xf,agree y yf]
      exact (rows k hk x xf y yf).mp hit
  have atom (j : ι) (jc : g j≤c) : g j∈F :=
    Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (inA j jc)))
  have small (j : ι) (jc : g j≤c) : w (g j)<a :=
    (agree _ (atom j jc)).trans_lt (vb _ (atom j jc))
  have left (j : ι) (ja : g j<a) : w (g j)=g j := fixed _ (atom j (ja.le.trans ac)) ja
  have right (j : ι) (cj : c<g j) : w (g j)=g j := if_neg cj.not_ge
  have middle (j : ι) (aj : a≤g j) (jc : g j≤c) : p<w (g j) ∧ w (g j)<a :=
    ⟨(fixed _ pF pa).symm.trans_lt (mono pF (atom j jc) (pa.trans_le aj)),small j jc⟩
  have le (j : ι) : w (g j)≤g j := by
    rcases lt_or_ge (g j) a with l|r
    · exact (left j l).le
    rcases lt_or_ge c (g j) with l|t'
    · exact (right j l).le
    · exact (small j t').le.trans r
  have wm : StrictMono (fun j=>w (g j)) := by
    intro j k jk
    rcases lt_or_ge c (g k) with ck|kc
    · exact ((le j).trans_lt (gm jk)).trans_eq (right _ ck).symm
    · exact mono (atom j ((gm jk).le.trans kc)) (atom k kc) (gm jk)
  have we (j : ι) : (ω:O)^w (g j)=w (g j) := by
    rcases lt_or_ge c (g j) with cj|jc
    · rw [right j cj]
      exact ge j
    have jf := atom j jc
    have dj : g j+g j∈F := Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (inA j jc))))
    have jp := epsilon_pos (ge j)
    have wp : 0<w (g j) := (fixed _ zeroF posA).symm.trans_lt (mono zeroF jf jp)
    apply (rowOne_double_iff hR wp).mp
    rw [C.add _ jf _ jf _ dj rfl]
    exact C.row 1 le_rfl _ jf _ dj ((rowOne_double_iff hR jp).mpr (ge j))
  refine ⟨fun j=>w (g j),wm,we,?_,left,right,middle⟩
  intro j js
  have tval := EpsTerm.transfer_valid gm wm ge we _ (valid j js)
  have start : w (g j)≤(t j).val (fun k=>w (g k)) := by
    have cmp := EpsTerm.lt_transport gm wm ge we (valid j js)
      (show (EpsTerm.eps j).Valid g from trivial) tval (show (EpsTerm.eps j).Valid (fun k=>w (g k)) from trivial)
    exact le_of_not_gt (cmp.not.mp (presented_row_le hR le_rfl (pos j js)).not_gt)
  by_cases jk : a≤g j ∧ g j≤c
  · let k : K := ⟨j,Finset.mem_filter.mpr ⟨js,jk⟩⟩
    have sub : D k⊆F := fun x hx=>Finset.mem_union_right _ (Finset.mem_union_right _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k,Finset.mem_univ _,hx⟩)))
    have tr := force k w (fun i=>w (g i)) (C.restrict sub) (fun x hx=>fixed x (sub hx))
      ⟨wm,we,left⟩ (fun _=>le_rfl)
    exact rowOne_between hR le_rfl start tr
      (C.row 1 le_rfl _ (atom j jk.2) _ (sub (member k)) (pos j js))
  · have eq : w (g j)=g j := by
      rcases lt_or_ge (g j) a with ja|aj
      · exact left j ja
      exact right j (lt_of_not_ge fun jc=>jk ⟨aj,jc⟩)
    exact rowOne_between hR le_rfl start ((t j).val_mono_atoms le) (show R 1 (w (g j)) ((t j).val g) from eq.symm ▸ pos j js)

/-- If a pointwise minimal positive assignment overshot one cap,
one finite copy would lower the full interval of descendants.
Every other source stays fixed and its required endpoint can only
decrease. This argument works for arbitrary finite nesting. -/
theorem selected_exact_of_minimal (hR : presents (·≤1) true R)
    {f g : ι→O} {p : O} (S : Finset ι) (t : ι→EpsTerm ι)
    (fm : StrictMono f) (fe : ∀ i,(ω:O)^f i=f i)
    (tv : ∀ i∈S,(t i).Valid f)
    (orig : ∀ i∈S,R 1 (f i) ((t i).val f))
    (gm : StrictMono g) (ge : ∀ i,(ω:O)^g i=g i)
    (pos : ∀ i∈S,R 1 (g i) ((t i).val g))
    (minimal : ∀ h : ι→O, StrictMono h → (∀ i,(ω:O)^h i=h i) →
      (∀ i∈S,R 1 (h i) ((t i).val h)) → (∀ i,g i≤p → h i=g i) →
      (∀ i,p<g i → p<h i) → ¬h<g) :
    ∀ i∈S,RowOneExactCap R (f i) ((t i).val f) → p<g i →
      RowOneExactCap R (g i) ((t i).val g) := by
  intro i si cap pi
  let c := (t i).val g
  have valid (j : ι) (js : j∈S) := EpsTerm.transfer_valid fm gm fe ge _ (tv j js)
  have ac : g i≤c := presented_row_le hR le_rfl (pos i si)
  refine ⟨ac,fun y iy=>⟨?_,fun yc=>rowOne_between hR le_rfl iy yc (pos i si)⟩⟩
  intro hit
  by_contra! cy
  obtain ⟨double,closed⟩ := EpsTerm.terminal_profile_transport_anywhere hR (t i) i
    fm gm fe ge (tv i si) (valid i si) cap
  have reach := rowOne_between hR le_rfl (ac.trans (Order.le_succ _)) (Order.succ_le_of_lt cy) hit
  have nested (j : ι) (js : j∈S) (ij : g i≤g j) (jc : g j≤c) : (t j).val g≤c :=
    moved_reach_nested hR fm fe gm ge (tv i si) (tv j js) cap (orig j js)
      (gm.le_iff_le.mp ij) jc
  obtain ⟨h,hm,he,hp,left,right,mid⟩ :=
    lower_interval_of_marker_closed hR S t gm ge (ge i) pi double closed reach valid nested pos
  have old (j : ι) (jp : g j≤p) := left j (jp.trans_lt pi)
  have high (j : ι) (pj : p<g j) : p<h j := by
    rcases lt_or_ge (g j) (g i) with before|after
    · exact pj.trans_eq (left _ before).symm
    rcases lt_or_ge c (g j) with past|inside
    · exact pj.trans_eq (right _ past).symm
    · exact (mid j after inside).1
  apply minimal h hm he hp old high
  refine ⟨?_,fun le=>(mid i le_rfl ac).2.not_ge (le i)⟩
  intro j
  rcases lt_or_ge (g j) (g i) with before|after
  · exact (left j before).le
  rcases lt_or_ge c (g j) with past|inside
  · exact (right j past).le
  · exact (mid j after inside).2.le.trans after

/-- When every selected target was originally exact, minimality
realizes all the caps above the floor at once. -/
theorem simultaneous_exact_of_minimal (hR : presents (·≤1) true R)
    {f g : ι→O} {p : O} (S : Finset ι) (t : ι→EpsTerm ι)
    (fm : StrictMono f) (fe : ∀ i,(ω:O)^f i=f i)
    (tv : ∀ i∈S,(t i).Valid f)
    (caps : ∀ i∈S,RowOneExactCap R (f i) ((t i).val f))
    (gm : StrictMono g) (ge : ∀ i,(ω:O)^g i=g i)
    (pos : ∀ i∈S,R 1 (g i) ((t i).val g))
    (minimal : ∀ h : ι→O, StrictMono h → (∀ i,(ω:O)^h i=h i) →
      (∀ i∈S,R 1 (h i) ((t i).val h)) → (∀ i,g i≤p → h i=g i) →
      (∀ i,p<g i → p<h i) → ¬h<g) :
    ∀ i∈S,p<g i → RowOneExactCap R (g i) ((t i).val g) := by
  intro i si
  exact selected_exact_of_minimal hR S t fm fe tv
    (fun j js=>((caps j js).2 _ (caps j js).1).mpr le_rfl) gm ge pos minimal i si (caps i si)

end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.moved_caps_nested
#print axioms LogicUnity.CrossRepo.lower_interval_of_marker_closed
#print axioms LogicUnity.CrossRepo.selected_exact_of_minimal
#print axioms LogicUnity.CrossRepo.simultaneous_exact_of_minimal
