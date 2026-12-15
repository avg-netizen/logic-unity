import LogicUnity.CrossRepo.RnNuCopies

/-! Reach past a first second-row target by approximation with finite siblings. -/
namespace LogicUnity.CrossRepo.RnNu

open Ordinal OriginalProblems.Patterns
open LogicUnity.CrossRepo.RnSerialCalibration
open LogicUnity.CrossRepo.RnTopPointUnconditional
open LogicUnity.CrossRepo.RnSharedExact (ConstAbove iso_of_zeroC)
open LogicUnity.CrossRepo.RnKappaIndex (Min1 IsLh rows1_trans laws)
open LogicUnity.CrossRepo.RnAnFamily (rows1_between)
open LogicUnity.CrossRepo.RnLimitIterationCode (iterationSup value_lt_iterationSup)
open LogicUnity.CrossRepo.RnSigmaOmegaBound
open LogicUnity.CrossRepo.RnWilkenLandmarksSibling (value_pair_lh value_le_of_pair)
open scoped Ordinal

variable {rows : Rows}
local notation "S" => iterationSup
local notation "C" => iterationSup * ω
local notation "T" => iterationSup * ω + iterationSup
local notation "B" => RnLimitRowCode.value


theorem sCover {a b x y : Ord} (l : a < b) (m : b < x) (n : x < y)
    (p : rows 2 a b) (h : rows 1 a y) (q : rows 1 x y) :
    RealizesSOmega rows ![a,b,x,y] := by
  refine ⟨?_,p,h,q⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢
  · exact l
  · exact l.trans m
  · exact l.trans (m.trans n)
  · exact m
  · exact m.trans n
  · exact n

structure First (rows : Rows) (x y : Ord) : Prop where
  lt : x < y
  pair : rows 2 x y
  clean : Clean rows x y
  early : ∀ z, x < z → z < y → ¬ rows 2 x z

theorem finalFirst (hR : presents (· ≤ 2) false rows) : First rows C (T) :=
  ⟨lt_add_pos _ (pos hR), last_pair hR,last_clean hR,fun _ h e => noShort hR h e⟩

variable {x y : Ord}

theorem First.stop (hR : presents (· ≤ 2) false rows) (p : First rows x y) :
    ∀ z, x < z → z < y + ω → ∀ w, y ≤ w → z < w → ¬ rows 1 z w := by
  intro z hz lt w hw hzw r
  rcases lt_trichotomy z y with l | rfl | l
  · exact p.early _ hz l (two_between hR hz.le l.le (rows1_between hR l.le hw r) p.pair)
  · have rs := rows1_between hR le_self_add (Order.add_one_le_of_lt hzw) r
    have lub := ((RnWilken313.successor_iff hR z).1 rs).2 x p.lt p.pair
    have le : z ≤ x := lub.2 fun a ha => not_lt.1 fun l => p.early a l ha.1 ha.2
    exact p.lt.not_ge le
  · obtain ⟨d,hd,e⟩ := (RnDepthTwo.lt_add_cases lt).resolve_left l.not_gt
    obtain ⟨n,rfl⟩ := lt_omega0.1 hd
    cases n with
    | zero => simp at e; exact l.ne e.symm
    | succ n =>
      rw [Nat.cast_succ,← add_assoc] at e
      rw [e] at hzw r
      exact not_rows1_succ hR hzw r

theorem First.edge (hR : presents (· ≤ 2) false rows) (p : First rows x y)
    {z : Ord} (hz : y ≤ z) (l : z < y + ω) : rows 2 x z ↔ z = y := by
  refine ⟨fun h => ?_,fun e => e.symm ▸ p.pair⟩
  obtain ⟨d,hd,e⟩ := (RnDepthTwo.lt_add_cases l).resolve_left hz.not_gt
  obtain ⟨n,rfl⟩ := lt_omega0.1 hd
  cases n with
  | zero => simpa using e
  | succ n =>
    rw [Nat.cast_succ,← add_assoc] at e
    rw [e] at h
    exact absurd h (RnAnFamily.not_rows2_succ_target hR
      (notSucc (Proofs.N61.strict_row_source_isLimit hR two_pos le_rfl p.lt p.pair)))

theorem minimumFirst (hR : presents (· ≤ 2) false rows) (n : ℕ)
    (l : x < y) (p : rows 2 x y) (e : B n = y + n) : First rows x y := by
  have early : ∀ z, x < z → z < y → ¬ rows 2 x z := by
    intro z hx hz q
    have sl : z + n < y := by
      clear e
      induction n with
      | zero => simpa
      | succ m ih =>
        rw [Nat.cast_succ, ← add_assoc]
        exact (Order.add_one_le_of_lt ih).lt_of_ne (fun f =>
          RnAnFamily.not_rows2_succ_target hR
            (notSucc (Proofs.N61.strict_row_source_isLimit hR two_pos le_rfl l p)) (f.symm ▸ p))
    exact sl.not_ge (le_self_add.trans (e.ge.trans (pair_min hR n hx q
      (rows1_between hR (hx.le.trans le_self_add) sl.le (rows2_rows1 hR p)))))
  refine ⟨l,p,clean_of hR ?_ (fun z a b => ⟨rows1_between hR a.le b.le (rows2_rows1 hR p),
    early z a b⟩),early⟩
  intro u hu r
  have h1 : x+1 < y := (Order.add_one_le_of_lt l).lt_of_ne fun a =>
    RnAnFamily.not_rows2_succ_target hR
      (notSucc (Proofs.N61.strict_row_source_isLimit hR two_pos le_rfl l p)) (a.symm ▸ p)
  obtain ⟨a,b,ha,hb,hy,q⟩ := exists_rowOne_pair_above_of_rowTwo hR (lt_add_one x) h1
    (rows1_between hR le_self_add h1.le (rows2_rows1 hR p)) p l
  have t := iterationSup_le_sOmegaSource hR (sCover hu ha hb r
    (rows1_trans hR (rows2_rows1 hR r)
      (rows1_between hR (ha.trans hb).le hy.le (rows2_rows1 hR p))) q)
  exact (hu.trans (l.trans_le (le_self_add.trans (e.ge.trans
    (value_lt_iterationSup hR n).le)))).not_ge t

theorem wide (hR : presents (· ≤ 2) false rows) (p : First rows x y) {m n : ℕ}
    (mn : m+1 < n) (r : rows 1 x (y+n)) : x + B (m+1) < y := by
  have ex := RnDepthTwo.Ex.lt.comp (RnSigmaOmegaOmega.Pat.ex (rows := rows) [m+1])
    (fun _ _ g => g.lt.le)
  have l : y + ((m+1 : ℕ) : Ord) < y + n :=
    (add_lt_add_iff_left _).2 (by exact_mod_cast mn)
  have z := RnSigmaOmegaOmega.pat_of_level hR (m := m+1) (by omega) p.lt p.pair
    (rows1_between hR (p.lt.le.trans le_self_add) l.le r)
  obtain ⟨v,hv,u,hu,⟨w,⟨⟨_,⟨_,a,pat⟩,b⟩,pair⟩,endw⟩,reach⟩ :=
    ex.lift hR p.pair (fun _ h => ex.reflect hR r h ⟨_,l,x,h,z⟩) _ p.lt
  have uw := (a.trans pat.lt).trans b
  exact (width hR p.clean (m+1) hu uw pair
    (rows1_between hR (uw.le.trans le_self_add) endw reach)
    (endw.trans hv.le)).trans_lt (endw.trans_lt hv)

/-- The finite siblings have unbounded interior width even after removing the source. -/
theorem samples (hR : presents (· ≤ 2) false rows) {δ : Ord} (hδ : δ < S) (n : ℕ) :
    ∃ x y, First rows x y ∧ x + δ < y ∧ y + n < S ∧ rows 1 x (y+n) := by
  obtain ⟨m,hm⟩ := Ordinal.lt_iSup_iff.1 hδ
  let j := m+n+2
  obtain ⟨_,a,b,_,_,l,p,_,r,e⟩ := value_pair_lh hR j
  have h := minimumFirst hR j l p e
  have nb : b+n ≤ b+j := (add_le_add_iff_left _).2 (by exact_mod_cast (show n ≤ j by unfold j; omega))
  exact ⟨a,b,h,((add_lt_add_iff_left _).2
    (hm.trans (RnLimitRowCode.value_strictMono hR (Nat.lt_succ_self m)))).trans
    (wide hR h (by unfold j; omega) r.1),nb.trans_lt (e ▸ value_lt_iterationSup hR j),
    rows1_between hR (l.le.trans le_self_add) nb r.1⟩

theorem First.across (hR : presents (· ≤ 2) false rows) (p : First rows x y)
    {a b : Ord} (l : x ≤ a) (s : a < b) (t : y ≤ b) (u : b < y+ω) (h : rows 1 x b) :
    (rows 1 a b ↔ a = x) ∧ (rows 2 a b ↔ a = x ∧ b = y) := by
  rcases l.eq_or_lt with rfl | l
  · simpa only [true_and] using
      And.intro (iff_of_true h (rfl : x = x)) (p.edge hR t u)
  have z := p.stop hR a l (s.trans u) b t s
  exact ⟨iff_of_false z l.ne', iff_of_false (fun q => z (rows2_rows1 hR q))
    (fun g => l.ne' g.1)⟩

noncomputable def project (x y z : Ord) := if z < T then x + (z-C) else y + (z-(T))

theorem project_end {z : Ord} (hz : T ≤ z) :
    project x y z = y + (z-(T)) := if_neg hz.not_gt

theorem proj_bounds (positiveS : 0 < S) {δ z : Ord} {n : ℕ} (w : x + δ < y)
    (l : C ≤ z) (s : z < T + (n : Ord)) (d : z < T → z-C ≤ δ) :
    x ≤ project x y z ∧ project x y z < y+n ∧ (project x y z = x ↔ z = C) := by
  by_cases h : z < T
  · have q := ((add_le_add_iff_left x).2 (d h)).trans_lt w
    rw [project,if_pos h]
    refine ⟨le_self_add,q.trans_le le_self_add,?_⟩
    constructor
    · intro e
      have g : z-C = 0 := add_left_cancel (e.trans (add_zero _).symm)
      rw [← Ordinal.add_sub_cancel_of_le l,g,add_zero]
    · rintro rfl
      rw [Ordinal.sub_self,add_zero]
  · have j := not_lt.1 h
    rw [project_end j]
    have r := (le_self_add.trans_lt w : x < y)
    exact ⟨r.le.trans le_self_add,(add_lt_add_iff_left _).2 (sub_lt_of_lt_add' j s),
      iff_of_false (r.trans_le le_self_add).ne'
        (((lt_add_pos _ positiveS).trans_le j).ne')⟩

theorem project_match (hR : presents (· ≤ 2) false rows) (p : First rows x y)
    {δ a b : Ord} {n : ℕ} (w : x + δ < y)
    (l : C ≤ a) (t : a < b) (s : b < T + (n : Ord))
    (d : ∀ z, z = a ∨ z = b → z < T → z-C ≤ δ)
    (r : rows 1 C b) (q : rows 1 x (y+n)) :
    Match rows a b (project x y a) (project x y b) := by
  have u := l.trans t.le
  by_cases be : b < T
  · have lt := RnAnFamily.sub_lt_sub_of_le l t
    have e := Ordinal.add_sub_cancel_of_le u
    have i := base_atoms hR (last_clean hR) lt (e.trans_lt be)
    rw [e,Ordinal.add_sub_cancel_of_le l] at i
    have j := base_atoms hR p.clean lt (((add_le_add_iff_left x).2
      (d _ (.inr rfl) be)).trans_lt w)
    simp only [project,if_pos be,if_pos (t.trans be)]
    exact ⟨(add_lt_add_iff_left _).2 lt,j.1.trans i.1.symm,j.2.trans i.2.symm⟩
  have z := not_lt.1 be
  have eq := Ordinal.add_sub_cancel_of_le z
  have pb := proj_bounds (pos hR) w u s (d b (.inr rfl))
  have pa := proj_bounds (pos hR) w l (t.trans s) (d a (.inl rfl))
  have yy : y ≤ project x y b := by rw [project_end z]; exact le_self_add
  have lt : project x y a < project x y b := by
    by_cases a0 : a < T
    · rw [project,if_pos a0]
      exact (((add_le_add_iff_left x).2 (d a (.inl rfl) a0)).trans_lt w).trans_le yy
    rw [project_end (not_lt.1 a0),project_end z]
    exact (add_lt_add_iff_left _).2 (RnAnFamily.sub_lt_sub_of_le (not_lt.1 a0) t)
  have i := (finalFirst hR).across hR l t z
    (s.trans ((add_lt_add_iff_left _).2 (natCast_lt_omega0 n))) r
  have j := p.across hR pa.1 lt yy
    (pb.2.1.trans ((add_lt_add_iff_left _).2 (natCast_lt_omega0 n)))
    (rows1_between hR pb.1 pb.2.1.le q)
  have byy : project x y b = y ↔ b = T := by
    rw [project_end z]
    constructor
    · intro e
      have g : b-(T) = 0 := add_left_cancel (e.trans (add_zero _).symm)
      rw [← eq,g,add_zero]
    · intro e
      rw [e,Ordinal.sub_self,add_zero]
  rw [pa.2.2,byy] at j
  exact ⟨lt,j.1.trans i.1.symm,j.2.trans i.2.symm⟩

theorem reachFinite (hR : presents (· ≤ 2) false rows) (n : ℕ) : rows 1 C (T + (n:Ord)) := by
  induction n with
  | zero => simpa using reachT hR
  | succ n ih =>
    let m := n+1
    change rows 1 C (T + (m:Ord))
    rw [(RnWilken313.agree hR).1,Alexander313.Wilken.PureRelations.R1_iff_finiteReflection]
    refine ⟨le_self_add.trans le_self_add,?_⟩
    intro F hF
    obtain ⟨k,hk⟩ := choosePt hR F
    let D := F.filter (· < T)
    let δ := D.sup (fun z => z-C)
    have hδ : δ < S := (Finset.sup_lt_iff (pos hR)).2
      (fun z h => Ordinal.sub_lt_of_lt_add (Finset.mem_filter.1 h).2 (pos hR))
    obtain ⟨a,b,p,w,small,q⟩ := samples hR hδ m
    have bound : ∀ z ∈ F, z < T → z-C ≤ δ := fun _ hz l =>
      Finset.le_sup (s := D) (f := fun z => z-C) (Finset.mem_filter.2 ⟨hz,l⟩)
    let f := fun z => pt k + project a b z
    have bounds : ∀ z ∈ F, C ≤ z → f z < C := by
      intro z hz l
      have j := proj_bounds (pos hR) w l (hF z hz) (bound z hz)
      exact ((add_lt_add_iff_left _).2 (j.2.1.trans small)).trans ((step k).trans_lt (ltC hR _))
    have r : ∀ z ∈ F, C ≤ z → rows 1 C z := by
      intro z hz l
      have s := hF z hz
      rw [show m=n+1 from rfl,Nat.cast_succ,← add_assoc] at s
      exact rows1_between hR l (Order.lt_add_one_iff.1 s) ih
    refine ⟨put (C) f,?_,fun _ _ h => if_pos h,combine hR hk ?_ ?_⟩
    · intro z hz
      unfold put
      split_ifs with h
      · exact h
      exact bounds z hz (not_lt.1 h)
    · intro z hz l
      exact ⟨(ltC hR k).le.trans l,rows1_trans hR (pt_reach hR k) (r _ hz l),le_self_add,
        rows1_between hR le_self_add (bounds _ hz l).le (pt_reach hR k)⟩
    intro z hz v hv l t
    have j := project_match hR p w l t (hF _ hv)
      (by rintro u (rfl|rfl); exact bound _ hz; exact bound _ hv) (r _ hv (l.trans t.le)) q
    have a0 := (Proofs.N61.strict_row_source_isLimit hR two_pos le_rfl p.lt p.pair).bot_lt
    have hz0 := a0.trans_le (proj_bounds (pos hR) w l (hF _ hz) (bound _ hz)).1
    exact j.comp ⟨(add_lt_add_iff_left _).2 j.1,
      repeatedly hR k hz0 j.1.le (bounds _ hv (l.trans t.le)).le⟩

end LogicUnity.CrossRepo.RnNu

#print axioms LogicUnity.CrossRepo.RnNu.samples
#print axioms LogicUnity.CrossRepo.RnNu.reachFinite
