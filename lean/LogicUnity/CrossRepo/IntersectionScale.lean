import LogicUnity.CrossRepo.HigherSourceTransfer
import LogicUnity.CrossRepo.OmegaPowerSentinel
import LogicUnity.Lanes.OpusA.ReachEps
import Proofs.N61.AdditiveAnchors

/-! The first IV-6 level above epsilon points as a supremum of forced
minima. Each step uses one new row edge to force a double omega power. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.OpusA
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
private theorem μspec : IsLeast (allEpsLevels Q) epsilonIntersectionMin :=
  (iv6_intersection_min hQ le_rfl).choose_spec
variable {a b : O} {R : Rows} {n : ℕ}

/-- The first positive index gives the omega power of an epsilon base. -/
noncomputable def bandTower (a : O) : ℕ → O
  | 0 => a+1
  | k+1 => B (bandTower a k)

private theorem tower_small (eb : (ω:O)^b=b) (ab : a<b) (k : ℕ) :
    bandTower a k < b := by
  induction k with
  | zero => exact (epsilon_is_limit eb).add_one_lt ab
  | succ k ih =>
    have H {x : O} (h : x < b) : (ω:O)^x < b :=
      ((isNormal_opow one_lt_omega0).strictMono h).trans_eq eb
    exact H (H ih)

private theorem tower_above (ea : (ω:O)^a=a) (k : ℕ) : a < bandTower a k := by
  induction k with
  | zero => exact lt_add_one _
  | succ k ih =>
    have H {x : O} (h : a < x) : a < (ω:O)^x :=
      ea.symm.trans_lt ((isNormal_opow one_lt_omega0).strictMono h)
    exact H (H ih)

private theorem tower_step (ea : (ω:O)^a=a) (k : ℕ) :
    bandTower a k < bandTower a (k+1) ∧
    Q 1 (bandTower a (k+1)) (bandTower a (k+1) + bandTower a k) := by
  let t := bandTower a k
  let u : O := ω^t
  have E := nextEpsLevel_isLeast hQ a 0
  have at' : a<t := tower_above ea k
  have tu : t<u := lt_of_le_of_ne (right_le_opow t one_lt_omega0)
    (fun h => (tower_small E.1.1 E.1.2 k).not_ge (E.2 ⟨h.symm,at'⟩))
  have uv : u < (ω:O)^u := (isNormal_opow one_lt_omega0).strictMono tu
  have tr : trailingPower u=t := by
    simpa only [Nat.cast_one,mul_one] using trailingPower_of_pure_term t (n:=1) Nat.one_pos
  refine ⟨tu.trans uv, (nonEpsilon_rowOne_exact_terminal hQ (opow_pos t omega0_pos)
    uv.ne').mpr ⟨le_self_add,?_⟩⟩
  exact add_le_add_right tr.ge _

private theorem transfer_below (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    (ha : a ≤ epsilonIntersectionMin) (hb : b < nextEpsLevel hQ a 0) (x : O) :
    R 1 x b ↔ Q 1 x b := by
  have E := (nextEpsLevel_isLeast hQ epsilonIntersectionMin 0).1
  exact iv6_epsilon_conservation hR (Nat.zero_le _) hn hQ ((iv6_exact_remaining _).mpr rfl)
    ((hb.le.trans ((nextEpsLevel_isLeast hQ a 0).2 ⟨E.1,ha.trans_lt E.2⟩)).trans (Order.le_succ _)) x

/-- The sample is small enough to reflect at the very next tower
step. Its last coordinate only needs a lower bound under a copy. -/
private theorem tower_sample (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    (ea : (ω:O)^a=a) (ha : a ≤ epsilonIntersectionMin) (k : ℕ) :
    ∃ S : Finset O, a ∈ S ∧ a+a ∈ S ∧ bandTower a k ∈ S ∧ AddClosed (S : Set O) ∧
      (∀ z ∈ S, z < bandTower a (k+1)) ∧
      ∀ g, AddCopy R n S g →
        bandTower (g a) k ≤ g (bandTower a k) ∧
        (a ≤ g a → ∀ z ∈ S, z ≤ g z) := by
  have ap := epsilon_pos ea
  have p : IsPrincipal (·+·) a := ea ▸ isPrincipal_add_omega0_opow _
  have pr (j : ℕ) : IsPrincipal (·+·) (bandTower a (j+1)) := isPrincipal_add_omega0_opow _
  induction k with
  | zero =>
    let S : Finset O := {a,1}
    have sa : a ∈ S := by simp [S]
    have so : 1 ∈ S := by simp [S]
    have empty : AddClosed ((∅ : Finset O) : Set O) := by simp [AddClosed]
    have C : AddClosed (S : Set O) := addClosed_insert_principal
      (addClosed_insert_principal empty isPrincipal_add_one) p
    let T := insert (a+a) (insert (a+1) S)
    have ma : a ∈ T := by simp [T,S]
    have mo : 1 ∈ T := by simp [T,S]
    have m1 : a+1 ∈ T := by simp [T]
    have m2 : a+a ∈ T := by simp [T]
    refine ⟨T,ma,m2,m1,addClosed_insert_sum (addClosed_insert_sum C sa so)
      (Finset.mem_insert_of_mem sa) (Finset.mem_insert_of_mem sa),?_,?_⟩
    · intro z hz
      have H := tower_above ea 1
      have J := (one_lt_omega0.trans (omega_lt_of_epsilon ea)).trans H
      simp only [T,S,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact pr 0 H H
      · exact pr 0 H J
      · exact H
      · exact J
    · intro g cp
      have h1 : 1 ≤ g 1 := Order.one_le_iff_pos.mpr
        (pos_of_ne_zero (fun h=>one_ne_zero ((cp.zero 1 mo).mpr h)))
      have e := cp.add a ma 1 mo (a+1) m1 rfl
      refine ⟨(add_le_add le_rfl h1).trans_eq e,?_⟩
      intro ag z hz
      simp only [T,S,Finset.mem_insert,Finset.mem_singleton] at hz
      rcases hz with rfl|rfl|rfl|rfl
      · exact (add_le_add ag ag).trans_eq (cp.add a ma a ma _ m2 rfl)
      · exact (add_le_add ag h1).trans_eq e
      · exact ag
      · exact h1
  | succ k ih =>
    obtain ⟨S,sa,sd,st,C,bd,H⟩ := ih
    let t := bandTower a k
    let v := bandTower a (k+1)
    let T := insert (v+t) (insert v S)
    have inc : S ⊆ T := fun _ h=>Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
    have mv : v ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    have mt : t ∈ T := inc st
    have me : v+t ∈ T := Finset.mem_insert_self _ _
    have tv : t<v := (tower_step ea k).1
    refine ⟨T,inc sa,inc sd,mv,addClosed_insert_sum (addClosed_insert_principal C (pr k))
      (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem st),?_,?_⟩
    · intro z hz
      have hi := (tower_step ea (k+1)).1
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact pr (k+1) hi (tv.trans hi)
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact hi
      · exact (bd z hz).trans hi
    · intro g cp
      obtain ⟨low,F⟩ := H g (cp.restrict inc)
      have E := (nextEpsLevel_isLeast hQ a 0).1
      have P : IsPrincipal (·+·) (nextEpsLevel hQ a 0) := E.1 ▸ isPrincipal_add_omega0_opow _
      have sm : v+t < nextEpsLevel hQ a 0 :=
        P (tower_small E.1 E.2 _) (tower_small E.1 E.2 _)
      have edge := cp.row 1 hn _ mv _ me ((transfer_below hR hn ha sm v).mpr (tower_step ea k).2)
      have eq := cp.add v mv t mt (v+t) me rfl
      rw [←eq] at edge
      have gt : 0 < g t :=
        pos_of_ne_zero (fun h=>(ap.trans (tower_above ea k)).ne' ((cp.zero t mt).mpr h))
      have gv := cp.mono mt mv tv
      have lower : B (g t) ≤ g v := by
        have step := closure_le gt.ne' (reach_closure hR hn _ _ edge gv.le)
          ((Order.one_le_iff_pos.mpr gt).trans_lt gv)
        rwa [one_mul] at step
      have mon : Monotone B := (isNormal_opow one_lt_omega0).monotone.comp
        (isNormal_opow one_lt_omega0).monotone
      refine ⟨(mon low).trans lower,?_⟩
      intro ag z hz
      have high : v ≤ g v := (mon (F ag t st)).trans lower
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact (add_le_add high (F ag t st)).trans_eq eq
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact high
      · exact F ag z hz

private theorem tower_least_exists (k : ℕ) :
    ∃ a, IsLeast {x : O | (ω:O)^x=x ∧ Q 1 x (bandTower x k)} a := by
  obtain ⟨e,b,nb,hit⟩ := μspec.1 1
  have mem : (ω:O)^epsilonIntersectionMin=epsilonIntersectionMin ∧
      Q 1 epsilonIntersectionMin (bandTower epsilonIntersectionMin k) :=
    ⟨e,rowOne_between hQ le_rfl (tower_above e k).le (tower_small nb.1.1 nb.1.2 k).le hit⟩
  obtain ⟨x,hx,H⟩ := wellFounded_lt.has_min {x : O | (ω:O)^x=x ∧ Q 1 x (bandTower x k)}
    ⟨_,mem⟩
  exact ⟨x,hx,fun y hy=>not_lt.mp (H y hy)⟩

/-- Least epsilon point reaching its own tower at the specified index. -/
noncomputable def towerMinimum (k : ℕ) := (tower_least_exists k).choose

theorem towerMinimum_least (k : ℕ) :
    IsLeast {x : O | (ω:O)^x=x ∧ canon (· ≤ 1) true 1 x (bandTower x k)} (towerMinimum k) :=
  (tower_least_exists k).choose_spec

theorem towerMinimum_le_of_level_one (k : ℕ) (ha : a ∈ level (canon (· ≤ 1) true) 1) : towerMinimum k ≤ a := by
  obtain ⟨e,b,nb,hit⟩ := ha
  exact (towerMinimum_least k).2 ⟨e,rowOne_between hQ le_rfl (tower_above e k).le
    (tower_small nb.1.1 nb.1.2 k).le hit⟩

theorem towerMinimum_anchor (hR : presents (· ≤ n) true R) (hn : 1 ≤ n) (k : ℕ) :
    Anchor R n (towerMinimum k) := by
  let a := towerMinimum k
  have H := towerMinimum_least k
  have ea : (ω:O)^a=a := H.1.1
  have ha := towerMinimum_le_of_level_one k (μspec.1 1)
  obtain ⟨S,sa,sd,st,C,_,F⟩ := tower_sample hR hn ea ha k
  refine ⟨S,sa,C,?_⟩
  intro g cp
  obtain ⟨low,force⟩ := F g cp
  apply force
  by_cases m : g a ≤ epsilonIntersectionMin
  · have E := (nextEpsLevel_isLeast hQ a 0).1
    have p : IsPrincipal (·+·) (nextEpsLevel hQ a 0) := E.1 ▸ isPrincipal_add_omega0_opow _
    have gp : 0<g a := pos_of_ne_zero (fun h=>(epsilon_pos ea).ne' ((cp.zero a sa).mpr h))
    have dbl := cp.row 1 hn _ sa _ sd ((transfer_below hR hn ha (p E.2 E.2) a).mpr
      ((rowOne_double_iff hQ (epsilon_pos ea)).mpr ea))
    rw [←cp.add a sa a sa _ sd rfl] at dbl
    have eg := omega0_opow_eq_of_reach_double hR hn gp dbl
    have hit := cp.row 1 hn _ sa _ st
      ((transfer_below hR hn ha (tower_small E.1 E.2 k) a).mpr H.1.2)
    have D := (nextEpsLevel_isLeast hQ (g a) 0).1
    exact H.2 ⟨eg,(transfer_below hR hn m (tower_small D.1 D.2 k) _).mp
      (rowOne_between hR hn (tower_above eg k).le low hit)⟩
  · exact ha.trans (le_of_not_ge m)

theorem towerMinimum_one : towerMinimum 1 = smallVeblenOrdinal := by
  have eq {x : O} (e : (ω:O)^x=x) : bandTower x 1 = x^ω := by
    simp only [bandTower,B,←epsilon_mul_omega_as_power e,←epsilon_omega_power_as_power e]
  have S := smallVeblen_least_original_omega_power hQ
  have T := towerMinimum_least 1
  exact le_antisymm (T.2 ⟨S.1.1,by rw [eq S.1.1]; exact S.1.2⟩)
    (S.2 ⟨T.1.1,by rw [←eq T.1.1]; exact T.1.2⟩)

theorem smallVeblen_anchor (hR : presents (· ≤ n) true R) (hn : 1 ≤ n) :
    Anchor R n smallVeblenOrdinal := towerMinimum_one ▸ towerMinimum_anchor hR hn 1

theorem ii6_smallVeblen_core : smallVeblenOrdinal ∈ canonicalCore 2 true :=
  anchor_mem_signed_core (smallVeblen_anchor (presents_canon (· ≤ 2) true) (by decide))

/-- The boundedness of the support is essential here. If a source
reaches the next tower, reflect the whole preceding test strictly
below the source. -/
theorem towerMinimum_strictMono : StrictMono towerMinimum := by
  apply strictMono_nat_of_lt_succ
  intro k
  let a := towerMinimum (k+1)
  have H := towerMinimum_least (k+1)
  have ea : (ω:O)^a=a := H.1.1
  have ap := epsilon_pos ea
  have ha := towerMinimum_le_of_level_one (k+1) (μspec.1 1)
  obtain ⟨S,sa,sd,st,_,bd,F⟩ := tower_sample hQ le_rfl ea ha k
  let T := insert 0 S
  have inc : S ⊆ T := fun _ h=>Finset.mem_insert_of_mem h
  have zt : 0 ∈ T := Finset.mem_insert_self _ _
  have bound (x : O) (hx : x ∈ T) : x < bandTower a (k+1) := by
    rcases Finset.mem_insert.mp hx with rfl|hx
    · exact ap.trans (tower_above ea _)
    · exact bd x hx
  obtain ⟨g,small,fix,ord,row,add⟩ := ((rowOne_iff_finiteCopy hQ le_rfl _ _).mp H.1.2).2 T bound
  have g0 := fix 0 zt ap
  have cp : AddCopy Q 1 S g := by
    refine ⟨fun x hx y hy h=>lt_of_not_ge (fun e=>h.not_ge ((ord y (inc hy) x (inc hx)).mpr e)),
      ?_,fun x hx y hy z hz h=>(add rfl x (inc hx) y (inc hy) z (inc hz)).mp h,
      fun j hj x hx y hy h=>(row j hj x (inc hx) y (inc hy)).mp h⟩
    intro x hx
    constructor
    · rintro rfl
      exact g0
    · intro E
      exact le_antisymm ((ord x (inc hx) 0 zt).mpr (by rw [E,g0])) zero_le
  have gp := pos_of_ne_zero (fun h=>ap.ne' ((cp.zero a sa).mpr h))
  have dbl := cp.row 1 le_rfl _ sa _ sd ((rowOne_double_iff hQ ap).mpr ea)
  rw [←cp.add a sa a sa _ sd rfl] at dbl
  have eg := (rowOne_double_iff hQ gp).mp dbl
  have hit := cp.row 1 le_rfl _ sa _ st
    (rowOne_between hQ le_rfl (tower_above ea k).le (tower_step ea k).1.le H.1.2)
  exact ((towerMinimum_least k).2 ⟨eg,rowOne_between hQ le_rfl
    (tower_above eg k).le (F g cp).1 hit⟩).trans_lt (small a (inc sa))

private noncomputable def towerTerm : ℕ → BandTerm
  | 0 => .node .root 1 (.old 1)
  | k+1 => .node (.node (towerTerm k) 1 (.old 0)) 1 (.old 0)

private theorem towerTerm_spec (ea : (ω:O)^a=a) (k : ℕ) :
    (towerTerm k).Valid a ∧ (towerTerm k).val a = bandTower a k := by
  induction k with
  | zero =>
    have A := one_lt_omega0.trans (omega_lt_of_epsilon ea)
    simpa only [towerTerm,BandTerm.Valid,BandTerm.val,Nat.cast_one,mul_one,ea,bandTower,and_true]
      using (show True ∧ (1:O)<a ∧ a≤a ∧ 0<(1:ℕ) ∧ 1<a ∧ a<a+1 from
        ⟨trivial,A,le_rfl,Nat.one_pos,A,lt_add_one _⟩)
  | succ k ih =>
    have H {t : BandTerm} (ht : t.Valid a) (gt : a < t.val a) :
        (BandTerm.node t 1 (.old 0)).Valid a := by
      refine ⟨ht,epsilon_pos ea,gt.le,Nat.one_pos,opow_pos _ omega0_pos,?_⟩
      simpa only [BandTerm.val,Nat.cast_one,mul_one,add_zero] using
        ea.symm.trans_lt ((isNormal_opow one_lt_omega0).strictMono gt)
    have hi := H ih.1 (ih.2.symm ▸ tower_above ea k)
    refine ⟨H hi ?_,?_⟩
    · simpa only [BandTerm.val,ih.2,Nat.cast_one,mul_one,add_zero] using
        ea.symm.trans_lt ((isNormal_opow one_lt_omega0).strictMono (tower_above ea k))
    · simp only [towerTerm,BandTerm.val,ih.2,Nat.cast_one,mul_one,add_zero,bandTower,B]

/-- The local test at every finite tower is equivalent to reaching
the next epsilon. The double powers have no smaller common ceiling. -/
theorem level_one_iff_bandTower (ea : (ω:O)^a=a) :
    a ∈ level (canon (· ≤ 1) true) 1 ↔ ∀ k : ℕ, canon (· ≤ 1) true 1 a (bandTower a k) := by
  constructor
  · rintro ⟨_,b,nb,hit⟩ k
    exact rowOne_between hQ le_rfl (tower_above ea k).le (tower_small nb.1.1 nb.1.2 k).le hit
  · intro hit
    let s := ⨆ k : ℕ, bandTower a k
    have lt (k : ℕ) : bandTower a k < s :=
      (tower_step ea k).1.trans_le (Ordinal.le_iSup (bandTower a) (k+1))
    have as' := (tower_above ea 0).trans (lt 0)
    have es : (ω:O)^s=s := by
      refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
      unfold s
      rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le
      intro k
      exact (right_le_opow ((ω:O)^(bandTower a k)) one_lt_omega0).trans (lt (k+1)).le
    have E := nextEpsLevel_isLeast hQ a 0
    refine ⟨ea,_,E,?_⟩
    have below : nextEpsLevel hQ a 0 ≤ s := E.2 ⟨es,as'⟩
    apply rowOne_between hQ le_rfl E.1.2.le below
    apply rowOne_right_at_limit hQ le_rfl as'
      (fun _ h => (epsilon_is_limit es).isSuccPrelimit.lt_iff_exists_lt.mp h)
    intro b ab bs
    obtain ⟨k,hk⟩ := Ordinal.lt_iSup_iff.mp bs
    exact rowOne_between hQ le_rfl ab hk.le (hit k)

/-- Continuity at each fixed band term identifies the supremum of
the strictly increasing minima with the first level-one point. -/
theorem towerMinimum_sup_least :
    IsLeast (level (canon (· ≤ 1) true) 1) (⨆ k : ℕ, towerMinimum k) := by
  let s := ⨆ k : ℕ, towerMinimum k
  have lt (k : ℕ) : towerMinimum k < s :=
    (towerMinimum_strictMono (Nat.lt_succ_self k)).trans_le (Ordinal.le_iSup towerMinimum (k+1))
  have es : (ω:O)^s=s := by
    refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
    unfold s
    rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
    exact Ordinal.iSup_le (fun k=> (towerMinimum_least k).1.1.le.trans (lt k).le)
  refine ⟨(level_one_iff_bandTower es).mpr ?_,
    fun x hx=>Ordinal.iSup_le (fun k=>towerMinimum_le_of_level_one k hx)⟩
  intro k
  obtain ⟨valid,eq⟩ := towerTerm_spec es k
  rw [←eq]
  apply rowOne_of_cofinal_bandTerms hQ es valid (by cases k <;> exact trivial)
  intro p ps
  obtain ⟨j,pj⟩ := Ordinal.lt_iSup_iff.mp ps
  let m := max j k
  obtain ⟨em,hit⟩ := (towerMinimum_least m).1
  obtain ⟨v,e⟩ := towerTerm_spec em k
  refine ⟨towerMinimum m,lt m,pj.trans_le (towerMinimum_strictMono.monotone (le_max_left j k)),
    em,v,?_⟩
  rw [e]
  have mon : Monotone (bandTower (towerMinimum m)) :=
    (strictMono_nat_of_lt_succ (fun i=>(tower_step em i).1)).monotone
  exact rowOne_between hQ le_rfl (tower_above em k).le (mon (le_max_right j k)) hit

theorem towerMinimum_sup_lt_intersection :
    (⨆ k : ℕ, towerMinimum k) < epsilonIntersectionMin := by
  obtain ⟨b,bm,_,hb⟩ := level_succ_cofinal hQ (μspec.1 2) 0 (epsilon_pos (μspec.1 0))
  exact (towerMinimum_sup_least.2 hb).trans_lt bm

theorem ii6_tower_cofinal {α : O} (hα : α < ⨆ k : ℕ, towerMinimum k) :
    ∃ k : ℕ, towerMinimum k ∈ canonicalCore 2 true ∧
      max α smallVeblenOrdinal < towerMinimum k ∧ towerMinimum k < ⨆ j : ℕ, towerMinimum j := by
  obtain ⟨i,hi⟩ := Ordinal.lt_iSup_iff.mp hα
  let k := max i 1 + 1
  refine ⟨k,anchor_mem_signed_core (towerMinimum_anchor (presents_canon (· ≤ 2) true)
    (by decide) k),max_lt ?_ ?_,?_⟩
  · exact hi.trans (towerMinimum_strictMono (show i<k by unfold k; omega))
  · rw [←towerMinimum_one]
    exact towerMinimum_strictMono (show 1<k by unfold k; omega)
  · exact (towerMinimum_strictMono (Nat.lt_succ_self k)).trans_le (Ordinal.le_iSup towerMinimum (k+1))


/-! A finite chain also forces the endpoint of the tower, and more
generally the next point of any finite level above an anchored floor. -/

private theorem level_next_small (ha : a < epsilonIntersectionMin) (k : ℕ) :
    nextEpsLevel hQ a k < epsilonIntersectionMin := by
  obtain ⟨b,bm,ab,hb⟩ := level_succ_cofinal hQ (μspec.1 (k+1)) a ha
  exact ((nextEpsLevel_isLeast hQ a k).2 ⟨hb,ab⟩).trans_lt bm

private theorem transfer_to_min (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    (hb : b ≤ epsilonIntersectionMin) (x : O) : R 1 x b ↔ Q 1 x b :=
  transfer_below hR hn le_rfl (hb.trans_lt (nextEpsLevel_isLeast hQ epsilonIntersectionMin 0).1.2) x

/-- Each copy starting below the intersection still starts at a
point of the claimed level. A copied successor beyond the intersection
can be replaced by the intersection itself in this comparison. -/
private theorem level_sample (hR : presents (· ≤ n) true R) (hn : 1 ≤ n) (k : ℕ)
    (ha : a < epsilonIntersectionMin) (ha' : a ∈ level Q k) :
    ∃ S : Finset O, a ∈ S ∧ AddClosed (S : Set O) ∧
      ∀ g, AddCopy R n S g →
        (g a < epsilonIntersectionMin → g a ∈ level Q k) ∧
        (a ≤ g a → ∀ z ∈ S, z ≤ g z) := by
  have ea := level_epsilon k ha'
  have P : IsPrincipal (·+·) a := ea ▸ isPrincipal_add_omega0_opow _
  induction k generalizing a with
  | zero =>
    let S : Finset O := {a}
    have ma : a ∈ S := by simp [S]
    have empty : AddClosed ((∅ : Finset O) : Set O) := by simp [AddClosed]
    have C : AddClosed (S : Set O) := addClosed_insert_principal empty P
    let T := insert (a+a) S
    have ma' : a ∈ T := Finset.mem_insert_of_mem ma
    have md : a+a ∈ T := Finset.mem_insert_self _ _
    refine ⟨T,ma',addClosed_insert_sum C ma ma,?_⟩
    intro g cp
    have eq := cp.add a ma' a ma' _ md rfl
    constructor
    · intro _
      have em : (ω:O)^epsilonIntersectionMin=epsilonIntersectionMin := μspec.1 0
      have add : IsPrincipal (·+·) epsilonIntersectionMin := em ▸ isPrincipal_add_omega0_opow _
      have edge := cp.row 1 hn _ ma' _ md ((transfer_to_min hR hn (add ha ha).le a).mpr
        ((rowOne_double_iff hQ (epsilon_pos ea)).mpr ea))
      rw [←eq] at edge
      exact omega0_opow_eq_of_reach_double hR hn
        (pos_of_ne_zero (fun h=>(epsilon_pos ea).ne' ((cp.zero a ma').mpr h))) edge
    · intro ag z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact (add_le_add ag ag).trans_eq eq
      · rwa [Finset.mem_singleton.mp hz]
  | succ k ih =>
    obtain ⟨_,b,nb,edge⟩ := ha'
    have bm : b < epsilonIntersectionMin :=
      (nb.unique (nextEpsLevel_isLeast hQ a k)).trans_lt (level_next_small ha k)
    have ab : a < b := nb.1.2
    obtain ⟨S,sb,C,F⟩ := ih bm nb.1.1 (level_epsilon k nb.1.1)
      ((level_epsilon k nb.1.1) ▸ isPrincipal_add_omega0_opow _)
    let T := insert a S
    have ma : a ∈ T := Finset.mem_insert_self _ _
    have inc : S ⊆ T := fun _ h=>Finset.mem_insert_of_mem h
    refine ⟨T,ma,addClosed_insert_principal C P,?_⟩
    intro g cp
    obtain ⟨lev,force⟩ := F g (cp.restrict inc)
    have glt := cp.mono ma (inc sb) ab
    have hit := cp.row 1 hn _ ma _ (inc sb) ((transfer_to_min hR hn bm.le a).mpr edge)
    constructor
    · intro gm
      by_cases sm : g b < epsilonIntersectionMin
      · exact reach_level_raises hQ k glt (lev sm) ((transfer_to_min hR hn sm.le _).mp hit)
      · exact reach_level_raises hQ k gm (μspec.1 k) ((transfer_to_min hR hn le_rfl _).mp
          (rowOne_between hR hn gm.le (le_of_not_gt sm) hit))
    · intro ag z hz
      rcases Finset.mem_insert.mp hz with rfl|hz
      · exact ag
      apply force _ z hz
      by_cases sm : g b < epsilonIntersectionMin
      · exact nb.2 ⟨lev sm,ag.trans_lt glt⟩
      · exact bm.le.trans (le_of_not_gt sm)

theorem nextEpsLevel_anchor (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    (ha : a < epsilonIntersectionMin) (A : Anchor R n a) (k : ℕ) :
    Anchor R n (nextEpsLevel (presents_canon (· ≤ 1) true) a k) := by
  let b := nextEpsLevel hQ a k
  have L := nextEpsLevel_isLeast hQ a k
  have bm := level_next_small ha k
  obtain ⟨S,sb,C,F⟩ := level_sample hR hn k bm L.1.1
  obtain ⟨T,ta,G⟩ := A
  refine ⟨S ∪ T,Finset.mem_union_left _ sb,addClosed_union C G.1,?_⟩
  intro g cp
  have inc : S ⊆ S ∪ T := fun _ h=>Finset.mem_union_left _ h
  have inc' : T ⊆ S ∪ T := fun _ h=>Finset.mem_union_right _ h
  obtain ⟨lev,force⟩ := F g (cp.restrict inc)
  have gt := G.2 g (cp.restrict inc')
  have bg : b ≤ g b := by
    by_cases sm : g b < epsilonIntersectionMin
    · exact L.2 ⟨lev sm,(gt a ta).trans_lt (cp.mono (inc' ta) (inc sb) L.1.2)⟩
    · exact bm.le.trans (le_of_not_gt sm)
  intro z hz
  exact (Finset.mem_union.mp hz).elim (force bg z) (gt z)

theorem ii6_level_minimum (k : ℕ) :
    ∃ a ∈ canonicalCore 2 true, IsLeast (level (canon (· ≤ 1) true) k) a ∧
      a < epsilonIntersectionMin := by
  have mp := epsilon_pos (μspec.1 0)
  have hR := presents_canon (· ≤ 2) true
  exact ⟨_,anchor_mem_signed_core (nextEpsLevel_anchor hR (by decide) mp (anchor_zero _ _) k),
    ⟨(nextEpsLevel_isLeast hQ 0 k).1.1,fun x hx=>(nextEpsLevel_isLeast hQ 0 k).2
      ⟨hx,epsilon_pos (level_epsilon k hx)⟩⟩,level_next_small mp k⟩

theorem ii6_tower_sup_core : (⨆ k : ℕ, towerMinimum k) ∈ canonicalCore 2 true := by
  obtain ⟨a,mem,least,_⟩ := ii6_level_minimum 1
  rwa [towerMinimum_sup_least.unique least]

end LogicUnity.CrossRepo
