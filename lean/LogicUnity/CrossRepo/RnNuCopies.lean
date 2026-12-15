import LogicUnity.CrossRepo.RnNuShift

/-! Signed finite copies across the last block. The inverse extension uses σ ≤₁ σ·ω. -/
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


open Alexander313.Wilken.PureRelations (R1 R2 R1_iff_finiteReflection PreservesPattern
  R2_of_finiteExtensionReflection)

/-- Two increasing pairs have the same atomic diagram. -/
def Match (rows : Rows) (a b x y : Ord) : Prop :=
  x < y ∧ (rows 1 x y ↔ rows 1 a b) ∧ (rows 2 x y ↔ rows 2 a b)

theorem Match.comp {a b x y z w : Ord}
    (h : Match rows a b x y) (g : Match rows x y z w) : Match rows a b z w :=
  ⟨g.1, g.2.1.trans h.2.1, g.2.2.trans h.2.2⟩

theorem preserve (hR : presents (· ≤ 2) false rows) {F : Finset Ord} {f : Ord → Ord}
    (h : ∀ a ∈ F, ∀ b ∈ F, a < b → Match rows a b (f a) (f b)) : PreservesPattern F f := by
  have mono : ∀ a ∈ F, ∀ b ∈ F, f a < f b ↔ a < b := by
    intro a ha b hb
    refine ⟨fun l => ?_,fun l => (h a ha b hb l).1⟩
    rcases lt_trichotomy a b with t | rfl | t
    · exact t
    · exact absurd l (lt_irrefl _)
    · exact absurd l (h b hb a ha t).1.not_gt
  have eq : ∀ a ∈ F, ∀ b ∈ F, f a = f b ↔ a = b := by
    intro a ha b hb
    rw [le_antisymm_iff, le_antisymm_iff (a := a)]
    simp only [← not_lt,mono a ha b hb,mono b hb a ha]
  have row : ∀ a ∈ F, ∀ b ∈ F, (rows 1 (f a) (f b) ↔ rows 1 a b) ∧
      (rows 2 (f a) (f b) ↔ rows 2 a b) := by
    intro a ha b hb
    rcases lt_trichotomy a b with t | rfl | t
    · exact (h a ha b hb t).2
    · exact ⟨iff_of_true (rows_refl hR one_pos (by decide) _) (rows_refl hR one_pos (by decide) _),
        iff_of_true (rows_refl hR two_pos le_rfl _) (rows_refl hR two_pos le_rfl _)⟩
    · have l := (mono b hb a ha).2 t
      exact ⟨iff_of_false (fun r => l.not_ge (rows_le hR (by decide) r))
          (fun r => t.not_ge (rows_le hR (by decide) r)),
        iff_of_false (fun r => l.not_ge (rows_le hR le_rfl r))
          (fun r => t.not_ge (rows_le hR le_rfl r))⟩
  rw [(RnWilken313.agree hR).1,(RnWilken313.agree hR).2] at row
  exact ⟨eq,mono,fun a ha b hb => (row a ha b hb).1,fun a ha b hb => (row a ha b hb).2⟩

theorem cross (hR : presents (· ≤ 2) false rows) {k : ℕ} {u z : Ord}
    (hu : u < pt k) (l : pt k ≤ z) (r : rows 1 (pt k) z) :
    (rows 1 u z ↔ rows 1 u (pt k)) ∧ ¬ rows 2 u z :=
  ⟨⟨rows1_between hR hu.le l,fun q => rows1_trans hR q r⟩,
    fun p => pt_noIn hR k hu (two_between hR hu.le l r p)⟩

noncomputable def put (a : Ord) (f : Ord → Ord) (u : Ord) := if u < a then u else f u

theorem combine (hR : presents (· ≤ 2) false rows) {F : Finset Ord} {a : Ord}
    {f : Ord → Ord} {k : ℕ}
    (low : ∀ x ∈ F, x < a → x < pt k)
    (hi : ∀ x ∈ F, a ≤ x → pt k ≤ x ∧ rows 1 (pt k) x ∧ pt k ≤ f x ∧ rows 1 (pt k) (f x))
    (tail : ∀ x ∈ F, ∀ y ∈ F, a ≤ x → x < y → Match rows x y (f x) (f y)) :
    PreservesPattern F (put a f) := by
  apply preserve hR
  intro x hx y hy hxy
  by_cases l : x < a
  · rw [put,if_pos l,put]
    split_ifs with z
    · exact ⟨hxy,Iff.rfl,Iff.rfl⟩
    obtain ⟨p,q,p',q'⟩ := hi y hy (not_lt.1 z)
    have b := low x hx l
    have u := cross hR b p q
    have v := cross hR b p' q'
    exact ⟨b.trans_le p',v.1.trans u.1.symm,iff_of_false v.2 u.2⟩
  · have b := not_lt.1 l
    rw [put,if_neg l,put,if_neg (b.trans hxy.le).not_gt]
    exact tail x hx y hy b hxy

theorem choosePt (hR : presents (· ≤ 2) false rows) (F : Finset Ord) :
    ∃ k, ∀ x ∈ F, x < C → x < pt k := by
  let G := F.filter (· < C)
  have hc : G.sup id < C :=
    (Finset.sup_lt_iff (mul_pos (pos hR) omega0_pos : (⊥ : Ord) < C)).2
      (fun _ h => (Finset.mem_filter.1 h).2)
  obtain ⟨k,hk⟩ := pt_above hc
  exact ⟨k,fun x hx h => (Finset.le_sup (s := G) (f := id)
    (Finset.mem_filter.2 ⟨hx,h⟩)).trans_lt hk⟩

theorem cleanPt (hR : presents (· ≤ 2) false rows) (k : ℕ) : Clean rows (pt k) (C+1) :=
  clean_of hR (fun _ l => pt_noIn hR k l) fun _ l e =>
    ⟨rows1_between hR l.le (Order.lt_add_one_iff.1 e) (pt_reach hR k),
      pt_noOut hR k l (Order.lt_add_one_iff.1 e)⟩

theorem cleanC (hR : presents (· ≤ 2) false rows) {d : Ord} (hd : d ≤ T)
    (r : ∀ z, C < z → z < d → rows 1 C z) : Clean rows C d :=
  clean_of hR (fun _ l => C_noIn hR l) fun z l e =>
    ⟨r z l e, noShort hR l (e.trans_le hd)⟩

theorem base_atoms (hR : presents (· ≤ 2) false rows) {x d a b : Ord}
    (h : Clean rows x d) (l : a < b) (r : x+b < d) :
    (rows 1 (x+a) (x+b) ↔ a = 0 ∨ rows 1 a b) ∧
    (rows 2 (x+a) (x+b) ↔ rows 2 a b) := by
  rcases eq_zero_or_pos a with rfl | ha
  · have q := h _ le_rfl _ (lt_add_pos x l) r
    rw [add_zero]
    exact ⟨iff_of_true (q.1.2 (rows_refl hR one_pos (by decide) _)) (.inl rfl),
      iff_of_false q.2 ((hardWall_zero hR).not_rows hR two_pos le_rfl le_rfl l)⟩
  · simpa only [ha.ne',false_or] using shift hR h ha l.le r.le

theorem fold_lt (hR : presents (· ≤ 2) false rows) (k : ℕ) {x : Ord} (l : C ≤ x) (e : x < T) :
    pt k + (x-C) < C :=
  ((add_lt_add_iff_left _).2 (sub_lt_of_lt_add' l e)).trans ((step k).trans_lt (ltC hR _))

/-- Copy a finite set out of the last block by preserving offsets. -/
theorem fold (hR : presents (· ≤ 2) false rows) {d : Ord} (hd : d ≤ T)
    (r : ∀ z, C < z → z < d → rows 1 C z)
    {F : Finset Ord} (hF : ∀ x ∈ F, x < d) {k : ℕ} (hk : ∀ x ∈ F, x < C → x < pt k) :
    PreservesPattern F (put (C) (fun x => pt k + (x-C))) := by
  apply combine hR hk
  · intro x hx l
    have e := hF x hx
    have q : rows 1 C x := l.eq_or_lt.elim (fun eq => eq ▸ rows_refl hR one_pos (by decide) _)
      (fun t => r _ t e)
    exact ⟨(ltC hR k).le.trans l,rows1_trans hR (pt_reach hR k) q,le_self_add,
      rows1_between hR le_self_add (fold_lt hR k l (e.trans_le hd)).le (pt_reach hR k)⟩
  intro x hx y hy l t
  have s := RnAnFamily.sub_lt_sub_of_le l t
  have e := hF y hy
  have a := base_atoms hR (cleanC hR hd r) s
    ((Ordinal.add_sub_cancel_of_le (l.trans t.le)).trans_lt e)
  rw [Ordinal.add_sub_cancel_of_le l,Ordinal.add_sub_cancel_of_le (l.trans t.le)] at a
  have b := base_atoms hR (cleanPt hR k) s
    ((fold_lt hR k (l.trans t.le) (e.trans_le hd)).trans_le le_self_add)
  exact ⟨(add_lt_add_iff_left _).2 s,b.1.trans a.1.symm,b.2.trans a.2.symm⟩

theorem fold_bound (hR : presents (· ≤ 2) false rows) (k : ℕ) {x : Ord} (e : x < T) :
    put (C) (fun z => pt k + (z-C)) x < C := by
  unfold put
  split_ifs with h
  · exact h
  exact fold_lt hR k (not_lt.1 h) e

theorem reachT (hR : presents (· ≤ 2) false rows) : rows 1 C (T) := by
  suffices ∀ d, C ≤ d → d ≤ T → rows 1 C d from this _ le_self_add le_rfl
  intro d
  induction d using WellFoundedLT.induction with
  | ind d ih =>
    intro l e
    rw [(RnWilken313.agree hR).1,R1_iff_finiteReflection]
    refine ⟨l,?_⟩
    intro F hF
    obtain ⟨k,hk⟩ := choosePt hR F
    exact ⟨_,fun x hx => fold_bound hR k ((hF x hx).trans_le e),
      fun _ _ q => if_pos q, fold hR e (fun _ q p => ih _ p q.le (p.le.trans e)) hF hk⟩

theorem last_clean (hR : presents (· ≤ 2) false rows) : Clean rows C (T) :=
  cleanC hR le_rfl fun _ hz he => rows1_between hR hz.le he.le (reachT hR)

/-- Extend the inverse of a fold. Reflect the extra offsets below σ, fixing the
original offsets. This preserves both signs of both relations. -/
theorem unfold_copy (hR : presents (· ≤ 2) false rows) (k : ℕ)
    {F : Finset Ord} (hF : ∀ x ∈ F, x < T) (hk : ∀ x ∈ F, x < C → x < pt k)
    (G : Finset Ord) (g : ∀ x ∈ G, x < C)
    (inc : ∀ x ∈ F, put (C) (fun u => pt k + (u-C)) x ∈ G) :
    ∃ f, (∀ x ∈ G, f x < T) ∧
      (∀ x ∈ F, f (put (C) (fun u => pt k + (u-C)) x) = x) ∧ PreservesPattern G f := by
  let D := insert 0 (G.image (fun x => x - pt k))
  have dz : (0:Ord) ∈ D := Finset.mem_insert_self _ _
  have dm : ∀ x ∈ G, x - pt k ∈ D :=
    fun x hx => Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ hx)
  have hD : ∀ x ∈ D, x < C := by
    intro x hx
    rcases Finset.mem_insert.1 hx with rfl | l
    · exact mul_pos (pos hR) omega0_pos
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.1 l
    exact (Ordinal.sub_le.2 le_add_self).trans_lt (g z hz)
  have r := toC hR
  rw [(RnWilken313.agree hR).1,R1_iff_finiteReflection] at r
  obtain ⟨p,low,fix,q⟩ := r.2 D hD
  have p0 := fix _ dz (pos hR)
  let f := fun x => C + p (x-pt k)
  have fl : ∀ x ∈ G, f x < T := fun x hx =>
    (add_lt_add_iff_left _).2 (low _ (dm x hx))
  refine ⟨put (pt k) f,?_,?_,?_⟩
  · intro x hx
    unfold put
    split_ifs
    · exact (g x hx).trans_le le_self_add
    exact fl _ hx
  · intro x hx
    by_cases h : x < C
    · simp only [put, if_pos h, if_pos (hk _ hx h)]
    have xl := not_lt.1 h
    have a := inc x hx
    simp only [put,if_neg h] at a ⊢
    have m := dm _ a
    rw [Ordinal.add_sub_cancel] at m
    rw [if_neg (not_lt.2 le_self_add)]
    unfold f
    rw [Ordinal.add_sub_cancel,fix _ m (sub_lt_of_lt_add' xl (hF _ hx)),
      Ordinal.add_sub_cancel_of_le xl]
  apply combine hR (k := k) (fun _ _ h => h)
  · intro x hx l
    exact ⟨l,rows1_between hR l (g x hx).le (pt_reach hR k), (ltC hR k).le.trans le_self_add,
      rows1_trans hR (pt_reach hR k) (rows1_between hR le_self_add (fl _ hx).le (reachT hR))⟩
  intro x hx y hy l t
  have s := RnAnFamily.sub_lt_sub_of_le l t
  have m := dm _ hx
  have n := dm _ hy
  have sl := (q.2.1 _ m _ n).2 s
  have a := base_atoms hR (cleanPt hR k) s
    (((Ordinal.add_sub_cancel_of_le (l.trans t.le)).trans_lt (g y hy)).trans_le le_self_add)
  rw [Ordinal.add_sub_cancel_of_le l, Ordinal.add_sub_cancel_of_le (l.trans t.le)] at a
  have b := base_atoms hR (last_clean hR) sl (fl y hy)
  have z : p (x-pt k) = 0 ↔ x-pt k = 0 := by
    simpa only [p0] using q.1 _ m _ dz
  rw [z, (RnWilken313.agree hR).1, (RnWilken313.agree hR).2,
      q.2.2.1 _ m _ n, q.2.2.2 _ m _ n] at b
  rw [(RnWilken313.agree hR).1, (RnWilken313.agree hR).2] at a
  unfold Match
  rw [(RnWilken313.agree hR).1, (RnWilken313.agree hR).2]
  exact ⟨(add_lt_add_iff_left _).2 sl,b.1.trans a.1.symm,b.2.trans a.2.symm⟩

theorem last_pair (hR : presents (· ≤ 2) false rows) : rows 2 C (T) := by
  rw [(RnWilken313.agree hR).2]
  apply R2_of_finiteExtensionReflection _ _ le_self_add
  intro F hF
  obtain ⟨k,hk⟩ := choosePt hR F
  exact ⟨_,fun x hx => fold_bound hR k (hF x hx),fun _ _ h => if_pos h,
    fold hR le_rfl (fun _ l e => rows1_between hR l.le e.le (reachT hR)) hF hk,
    unfold_copy hR k hF hk⟩

end LogicUnity.CrossRepo.RnNu

#print axioms LogicUnity.CrossRepo.RnNu.reachT
#print axioms LogicUnity.CrossRepo.RnNu.last_pair
