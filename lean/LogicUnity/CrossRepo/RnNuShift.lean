import LogicUnity.CrossRepo.RnSigmaOmegaOmega

/-! Positive offsets above a reaching root and the first ω blocks of the sibling supremum. -/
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


theorem pos (hR : presents (· ≤ 2) false rows) : 0 < S :=
  (RnHardWallSigma.iterationSup_isLimitOfHardWalls hR).1

theorem lim (hR : presents (· ≤ 2) false rows) : Order.IsSuccLimit S :=
  RnRootK.isSuccLimit_of_limitOfWalls (R := rows 1)
    (RnHardWallSigma.iterationSup_isLimitOfHardWalls hR)

theorem opens (hR : presents (· ≤ 2) false rows) : OpenWall rows S := by
  intro x hx y hy h
  exact (RnKappaIndex.iterationSup_next_value hR).1 x hx (rows1_between hR hx.le hy h)

theorem sum_lt (hR : presents (· ≤ 2) false rows) {x y : Ord} (hx : x < S) (hy : y < S) :
    x + y < S := ((add_lt_add_iff_left x).2 hy).trans_eq (sigma_add_indecomp hR hx)

theorem offpos {x y : Ord} (h : x < y) : 0 < y - x := by
  rw [← add_lt_add_iff_left x, add_zero, Ordinal.add_sub_cancel_of_le h.le]
  exact h

theorem notSucc {a : Ord} (h : Order.IsSuccLimit a) (z : Ord) : z + 1 ≠ a := by
  intro e
  have hz : z < a := e ▸ lt_add_one z
  exact ((Order.succ_eq_add_one z) ▸ h.succ_lt hz : z + 1 < a).ne e

/-- All atoms from the fixed part are constant on the open interval. -/
def Clean (rows : Rows) (x y : Ord) : Prop :=
  ∀ u ≤ x, ∀ z, x < z → z < y → (rows 1 u z ↔ rows 1 u x) ∧ ¬ rows 2 u z

theorem open_clean (hR : presents (· ≤ 2) false rows) {x y : Ord}
    (ho : OpenWall rows x) (h : rows 1 x y) : Clean rows x (y + 1) := by
  intro u hu z hz hz'
  have h1 := rows1_between hR hz.le (Order.lt_add_one_iff.1 hz') h
  refine ⟨⟨rows1_between hR hu hz.le, fun r => rows1_trans hR r h1⟩, ?_⟩
  rcases hu.lt_or_eq with hu | rfl
  · exact ho.not_rows hR two_pos le_rfl hu hz.le
  have hl := Proofs.N61.strict_row_source_isLimit hR one_pos (by decide) hz h1
  have hn := RnRootK.nr2_of_reach hR ho (notSucc hl) (offpos hz) (fun c hc =>
    rows1_between hR le_self_add (by
      rw [← Ordinal.add_sub_cancel_of_le hz.le] at h1 ⊢
      simpa using (add_le_add_iff_left u).2 hc) h1)
  rwa [Ordinal.add_sub_cancel_of_le hz.le] at hn

theorem shift (hR : presents (· ≤ 2) false rows) {x y a b : Ord} (h : Clean rows x y)
    (ha : 0 < a) (hab : a ≤ b) (hb : x + b ≤ y) :
    (rows 1 (x+a) (x+b) ↔ rows 1 a b) ∧ (rows 2 (x+a) (x+b) ↔ rows 2 a b) := by
  have a1 := Order.one_le_iff_pos.2 ha
  have b1 := a1.trans hab
  have e := Ordinal.add_sub_cancel_of_le b1
  have hC : ConstAbove rows (x+1) (b-1) := by
    intro u hu p q hp hp' hq hq'
    rw [add_assoc, e] at hp' hq'
    have hp0 := h u (Order.lt_add_one_iff.1 hu) p (Order.add_one_le_iff.1 hp) (hp'.trans_le hb)
    have hq0 := h u (Order.lt_add_one_iff.1 hu) q (Order.add_one_le_iff.1 hq) (hq'.trans_le hb)
    exact ⟨hp0.1.trans hq0.1.symm, iff_of_false hp0.2 hq0.2⟩
  have hO : OpenWall rows 1 := by
    intro u hu z hz
    exact hardWall_zero hR u (Order.lt_one_iff.1 hu).le z (zero_lt_one.trans_le hz)
  have hI : IsoBelow rows (x+1) 1 (b-1+1) := by
    apply iso_of_zeroC hR hC (RnSharedExact.OpenWall.constAbove hR hO _)
    intro c _ _
    rcases eq_zero_or_pos c with rfl | hc
    · simp only [add_zero]
      exact ⟨iff_of_true (rows_refl hR one_pos (by decide) _) (rows_refl hR one_pos (by decide) _),
        iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)⟩
    · have n1 := not_rows1_succ hR (lt_add_pos (x+1) hc)
      have n2 : ¬ rows 1 1 (1+c) := by
        simpa using not_rows1_succ hR (lt_add_pos ((0 : Ord)+1) hc)
      exact ⟨iff_of_false n1 n2, iff_of_false (fun r => n1 (rows2_rows1 hR r))
        (fun r => n2 (rows2_rows1 hR r))⟩
  have ea := Ordinal.add_sub_cancel_of_le a1
  have hh := hI (a-1) (b-1) (by rw [← add_le_add_iff_left (1:Ord), ea,e]; exact hab)
    (lt_add_one _)
  rwa [add_assoc, add_assoc, ea,e] at hh

theorem pair_min (hR : presents (· ≤ 2) false rows) {c b : Ord} (n : ℕ)
    (hc : c < b) (hp : rows 2 c b) (hr : rows 1 c (b+n)) : B n ≤ b+n := by
  have hc0 := (Proofs.N61.strict_row_source_isLimit hR two_pos le_rfl hc hp).bot_lt
  obtain ⟨r,hrc,_,h1⟩ := Proofs.N61.strict_higher_incoming_rowOne hR (by decide) le_rfl
    le_rfl hc hp 0 hc0
  exact value_le_of_pair hR hrc hc n (rows1_trans hR h1 hr) hr hp

/-- A level-n pair strictly above a clean cut occupies at least B(n) in offsets. -/
theorem width (hR : presents (· ≤ 2) false rows) {x y c b : Ord} (h : Clean rows x y)
    (n : ℕ) (hx : x < c) (hc : c < b) (hp : rows 2 c b) (hr : rows 1 c (b+n))
    (hy : b + (n : Ord) ≤ y) : x + B n ≤ b + n := by
  have hcb := RnAnFamily.sub_lt_sub_of_le hx.le hc
  have eb := Ordinal.add_sub_cancel_of_le (hx.trans hc).le
  have ec := Ordinal.add_sub_cancel_of_le hx.le
  have et : x + (b - x + n) = b + n := by rw [← add_assoc, eb]
  have p := (shift hR h (offpos hx) hcb.le (eb.le.trans (le_self_add.trans hy))).2
  have q := (shift hR h (offpos hx) (hcb.le.trans le_self_add) (et.le.trans hy)).1
  rw [eb, ec] at p
  rw [et, ec] at q
  exact ((add_le_add_iff_left x).2 (pair_min hR n hcb (p.1 hp) (q.1 hr))).trans et.le

theorem root_open (hR : presents (· ≤ 2) false rows) {x : Ord} (m : Min1 (rows 1) x) :
    OpenWall rows x :=
  fun _ hu _ hz r => m _ hu (rows1_between hR hu.le hz r)

theorem iso_roots (hR : presents (· ≤ 2) false rows) {x y d : Ord}
    (ox : OpenWall rows x) (oy : OpenWall rows y)
    (rx : rows 1 x (x+d)) (ry : rows 1 y (y+d)) : IsoBelow rows x y (d+1) := by
  have hx := open_clean hR ox rx
  have hy := open_clean hR oy ry
  intro a b hab hb
  have xb := (add_le_add_iff_left x).2 (Order.lt_add_one_iff.1 hb)
  have yb := (add_le_add_iff_left y).2 (Order.lt_add_one_iff.1 hb)
  rcases eq_zero_or_pos a with rfl | ha
  · simp only [add_zero]
    refine ⟨iff_of_true (rows1_between hR le_self_add xb rx) (rows1_between hR le_self_add yb ry), ?_⟩
    rcases eq_zero_or_pos b with rfl | h
    · simp only [add_zero]
      exact iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)
    exact iff_of_false (hx _ le_rfl _ (lt_add_pos _ h) (Order.lt_add_one_iff.2 xb)).2
      (hy _ le_rfl _ (lt_add_pos _ h) (Order.lt_add_one_iff.2 yb)).2
  · have l := shift hR hx ha hab (xb.trans le_self_add)
    have r := shift hR hy ha hab (yb.trans le_self_add)
    exact ⟨l.1.trans r.1.symm, l.2.trans r.2.symm⟩

/-- Each minimum sibling root reaches a full copy of its own sibling value. -/
theorem sample (hR : presents (· ≤ 2) false rows) (n : ℕ) :
    ∃ x < S, 0 < x ∧ OpenWall rows x ∧ rows 1 x (x+B n) := by
  obtain ⟨x,c,b,m,hx,hc,p,l,k,e⟩ := value_pair_lh hR n
  have ox := root_open hR m
  have h : rows 1 x (b+n) := l.1
  have w := width hR (open_clean hR ox h) n hx hc p k.1 le_self_add
  have x0 := (Proofs.N61.strict_row_source_isLimit hR one_pos (by decide)
    ((hx.trans hc).trans_le le_self_add) h).bot_lt
  exact ⟨x, (hx.trans hc).trans_le le_self_add |>.trans (e ▸ value_lt_iterationSup hR n),
    x0, ox, rows1_between hR le_self_add w h⟩

theorem double (hR : presents (· ≤ 2) false rows) : rows 1 S (S+S) := by
  suffices ∀ d < S, rows 1 S (S+d) by
    apply RnKappaIndex.rows1_closed hR le_self_add
    intro a ha
    obtain ⟨d,hd,had⟩ := (lt_add_iff_of_isSuccLimit (lim hR)).1 ha
    exact ⟨_,had,(add_lt_add_iff_left _).2 hd,this d hd⟩
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro hd
    obtain ⟨n,hn⟩ := Ordinal.lt_iSup_iff.1 hd
    obtain ⟨x,hx,x0,ox,rx⟩ := sample hR n
    apply rows1_of_limit_walls hR x0 (pos hR)
    · intro u hu
      obtain ⟨H,hH,hHS,w⟩ := (RnHardWallSigma.iterationSup_isLimitOfHardWalls hR).2 u hu
      exact ⟨H,hH,w,(sum_lt hR (sum_lt hR hHS hx) hd).le⟩
    · intro a c hac hc
      exact iso_roots hR (opens hR) ox (ih c hc (hc.trans hd))
        (rows1_between hR le_self_add ((add_le_add_iff_left x).2 (hc.trans hn).le) rx)
        a c hac (lt_add_one _)

/-- A hard endpoint of σ must absorb σ on the left. -/
theorem absorb (hR : presents (· ≤ 2) false rows) {H : Ord} (h : IsLh (rows 1) S H) :
    S + H = H := by
  have d := double hR
  have le := h.2 d
  apply le_antisymm _ le_add_self
  by_contra! bad
  have se : S + (H+1-S) = H+1 := Ordinal.add_sub_cancel_of_le
    (le_self_add.trans (le.trans le_self_add))
  have sl : S ≤ H+1-S := by rw [← add_le_add_iff_left S, se]; exact le.trans le_self_add
  have su : H+1-S ≤ H := Ordinal.sub_le.2 (Order.add_one_le_of_lt bad)
  have sh := (shift hR (open_clean hR (opens hR) h.1) (pos hR) sl se.le).1
  rw [se] at sh
  exact (lt_add_one H).not_ge (h.2 (rows1_trans hR d
    (sh.2 (rows1_between hR sl su h.1))))

noncomputable def pt (k : ℕ) : Ord := S * ((k+1 : ℕ) : Ord)

theorem step (k : ℕ) : pt k + S = pt (k+1) := by
  unfold pt
  rw [Nat.cast_succ (k+1), mul_add_one]

theorem step' (k : ℕ) : S + pt k = pt (k+1) := by
  rw [← step]
  unfold pt
  conv_lhs => lhs; rw [← mul_one S]
  rw [← mul_add, ← mul_add_one, ← Nat.cast_one (R := Ord), ← Nat.cast_add, ← Nat.cast_add,
    Nat.add_comm 1]

theorem ltC (hR : presents (· ≤ 2) false rows) (k : ℕ) : pt k < C :=
  RnAnFamily.mul_nat_lt_mul_omega (pos hR) _

theorem pt_above {x : Ord} (h : x < C) : ∃ k, x < pt k := by
  obtain ⟨k,hk⟩ := RnAnFamily.exists_mul_above h
  exact ⟨k,hk.trans_le (mul_le_mul_right (by exact_mod_cast Nat.le_succ k) S)⟩

theorem pt_le (hR : presents (· ≤ 2) false rows) {H : Ord} (h : IsLh (rows 1) S H) :
    ∀ k, pt k ≤ H
  | 0 => by simpa [pt] using (laws hR).le h.1
  | k+1 => by rw [← step']; exact (add_le_add le_rfl (pt_le hR h k)).trans (absorb hR h).le

theorem toC (hR : presents (· ≤ 2) false rows) : rows 1 S C := by
  obtain ⟨_,H,h,_⟩ := RnKappaIndex.iterationSup_next_value hR
  apply rows1_between hR (by simpa [pt] using (ltC hR 0).le) _ h.1
  by_contra! bad
  obtain ⟨k,hk⟩ := pt_above bad
  exact hk.not_ge (pt_le hR h k)

theorem repeatedly (hR : presents (· ≤ 2) false rows) (k : ℕ) {a b : Ord}
    (ha : 0 < a) (hab : a ≤ b) (hb : pt k + b ≤ C) :
    (rows 1 (pt k+a) (pt k+b) ↔ rows 1 a b) ∧ (rows 2 (pt k+a) (pt k+b) ↔ rows 2 a b) := by
  have h := open_clean hR (opens hR) (toC hR)
  induction k with
  | zero =>
    simpa [pt] using shift hR h ha hab
      (show S+b ≤ C+1 from (by simpa [pt] using hb : S+b ≤ C).trans le_self_add)
  | succ k ih =>
    rw [← step',add_assoc] at hb
    rw [← step',add_assoc,add_assoc]
    have hh := shift hR h (ha.trans_le le_add_self) ((add_le_add_iff_left _).2 hab)
      (hb.trans le_self_add)
    have r := ih (le_add_self.trans hb)
    exact ⟨hh.1.trans r.1,hh.2.trans r.2⟩

theorem pt_reach (hR : presents (· ≤ 2) false rows) (k : ℕ) : rows 1 (pt k) C := by
  induction k with
  | zero => simpa [pt] using toC hR
  | succ k ih =>
    have sc : S+C = C := by
      conv_lhs => lhs; rw [← mul_one S]
      rw [← mul_add,one_add_omega0]
    have a : 0 < pt k := mul_pos (pos hR) (by positivity)
    have h := shift hR (open_clean hR (opens hR) (toC hR)) a (ltC hR k).le
      (sc.le.trans le_self_add)
    rw [sc,step'] at h
    exact h.1.2 ih

theorem two_between (hR : presents (· ≤ 2) false rows) {u x y : Ord}
    (hu : u ≤ x) (hx : x ≤ y) (h1 : rows 1 x y) (h2 : rows 2 u y) : rows 2 u x :=
  RnAllRowCore313.rowTwo_between_of_rowOne hR (by decide) le_rfl h2 h1 hu hx

theorem pt_noIn (hR : presents (· ≤ 2) false rows) (k : ℕ) {u : Ord}
    (hu : u < pt k) : ¬ rows 2 u (pt k) := by
  induction k generalizing u with
  | zero =>
    simp [pt] at hu ⊢
    exact (opens hR).not_rows hR two_pos le_rfl hu le_rfl
  | succ k ih =>
    have hp := ltC hR (k+1)
    have l : S < pt (k+1) := by
      rw [← step']
      exact lt_add_pos _ (mul_pos (pos hR) (by positivity))
    rcases lt_trichotomy u S with h | rfl | h
    · exact (opens hR).not_rows hR two_pos le_rfl h l.le
    · exact (open_clean hR (opens hR) (toC hR) _ le_rfl _ l (hp.trans_le le_self_add)).2
    · rw [← step'] at hu hp ⊢
      have r : u - S < pt k := sub_lt_of_lt_add' h.le hu
      have hh := (shift hR (open_clean hR (opens hR) (toC hR)) (offpos h) r.le
        (hp.le.trans le_self_add)).2
      rw [Ordinal.add_sub_cancel_of_le h.le] at hh
      exact fun p => ih r (hh.1 p)

theorem C_noIn (hR : presents (· ≤ 2) false rows) {u : Ord} (hu : u < C) : ¬ rows 2 u C := by
  obtain ⟨k,hk⟩ := pt_above hu
  exact fun h => pt_noIn hR k hk (two_between hR hk.le (ltC hR k).le (pt_reach hR k) h)

theorem clean_of (hR : presents (· ≤ 2) false rows) {x y : Ord}
    (hi : ∀ u < x, ¬ rows 2 u x) (hr : ∀ z, x < z → z < y → rows 1 x z ∧ ¬ rows 2 x z) :
    Clean rows x y := by
  intro u hu z hz hz'
  obtain ⟨r,n⟩ := hr z hz hz'
  refine ⟨⟨rows1_between hR hu hz.le,fun a => rows1_trans hR a r⟩,?_⟩
  rcases hu.lt_or_eq with l | rfl
  · exact fun a => hi u l (two_between hR hu hz.le r a)
  exact n

theorem pt_noOut (hR : presents (· ≤ 2) false rows) (k : ℕ) {y : Ord}
    (h : pt k < y) (hy : y ≤ C) : ¬ rows 2 (pt k) y := by
  induction k generalizing y with
  | zero =>
    simp [pt] at h ⊢
    exact (open_clean hR (opens hR) (toC hR) _ le_rfl _ h (Order.lt_add_one_iff.2 hy)).2
  | succ k ih =>
    rw [← step'] at h ⊢
    have a : 0 < pt k := mul_pos (pos hR) (by positivity)
    have e := Ordinal.add_sub_cancel_of_le (le_self_add.trans h.le : S ≤ y)
    have b : pt k < y - S := by rw [← add_lt_add_iff_left S,e]; exact h
    have r := (shift hR (open_clean hR (opens hR) (toC hR)) a b.le
      (e.le.trans (hy.trans le_self_add))).2
    rw [e] at r
    exact fun p => ih b (le_add_self.trans (e.le.trans hy)) (r.1 p)

/-- All finite sibling levels occur arbitrarily high below σ·ω. -/
theorem cof (hR : presents (· ≤ 2) false rows) (n : ℕ) (u : Ord) (hu : u < C) :
    ∃ y < C, ∃ x, u < x ∧ RnSigmaOmegaOmega.Pat rows [n+1] x y := by
  obtain ⟨k,hk⟩ := pt_above hu
  obtain ⟨_,a,b,_,_,hab,p,_,r,e⟩ := value_pair_lh hR (n+1)
  have a0 := (Proofs.N61.strict_row_source_isLimit hR two_pos le_rfl hab p).bot_lt
  have l : pt k + (b+((n+1:ℕ):Ord)) < C := by
    rw [← e]
    exact ((add_lt_add_iff_left _).2 (value_lt_iterationSup hR _)).trans
      ((step k).trans_lt (ltC hR _))
  refine ⟨_,l,pt k+a,hk.trans_le le_self_add,?_⟩
  have q := (repeatedly hR k a0 hab.le ((add_le_add_iff_left _).2 le_self_add |>.trans l.le)).2.2 p
  have t := (repeatedly hR k a0 (hab.le.trans le_self_add) l.le).1.2 r.1
  rw [← add_assoc] at t ⊢
  exact RnSigmaOmegaOmega.pat_of_level hR (by omega) ((add_lt_add_iff_left _).2 hab) q t

/-- A first proper target above σ·ω must leave room for every finite sibling. -/
theorem noShort (hR : presents (· ≤ 2) false rows) {b : Ord}
    (hb : C < b) (ht : b < T) (p : rows 2 C b) : False := by
  let D : Set Ord := {d | C < d ∧ rows 2 C d}
  have ne : D.Nonempty := ⟨b,hb,p⟩
  let d := sInf D
  have hd : C < d ∧ rows 2 C d := csInf_mem ne
  have near : d < T := (csInf_le' (s := D) ⟨hb,p⟩).trans_lt ht
  have clean : Clean rows C d := clean_of hR (fun _ hu => C_noIn hR hu) fun z hz hz' =>
    ⟨rows1_between hR hz.le hz'.le (rows2_rows1 hR hd.2),
      fun q => hz'.not_ge (csInf_le' (s := D) ⟨hz,q⟩)⟩
  suffices S ≤ d - C by
    exact near.not_ge (((add_le_add_iff_left _).2 this).trans
      (Ordinal.add_sub_cancel_of_le hd.1.le).le)
  apply Ordinal.iSup_le
  intro n
  have ex := RnDepthTwo.Ex.lt.comp (RnSigmaOmegaOmega.Pat.ex (rows := rows) [n+1])
    (fun _ _ g => g.lt.le)
  obtain ⟨y,hy,x,hx,⟨z,⟨⟨_,⟨_,l,hpat⟩,l'⟩,pair⟩,endz⟩,reach⟩ :=
    ex.lift hR hd.2 (cof hR n) _ hd.1
  have xz := (l.trans hpat.lt).trans l'
  have t := width hR clean (n+1) hx xz pair
    (rows1_between hR (xz.le.trans le_self_add) endz reach) (endz.trans hy.le)
  rw [← add_le_add_iff_left (C), Ordinal.add_sub_cancel_of_le hd.1.le]
  exact ((add_le_add_iff_left _).2 ((RnLimitRowCode.value_strictMono hR).monotone
    (Nat.le_succ n))).trans (t.trans (endz.trans hy.le))

end LogicUnity.CrossRepo.RnNu

#print axioms LogicUnity.CrossRepo.RnNu.double
#print axioms LogicUnity.CrossRepo.RnNu.toC
#print axioms LogicUnity.CrossRepo.RnNu.noShort
