import LogicUnity.CrossRepo.LimitExtension

/-! In an ordinary two-block test we may restrict the first witnesses
to additive generators. The second tuple can enforce sums. -/
namespace LogicUnity.CrossRepo
open Ordinal Order OriginalProblems.Patterns Proofs.N27 Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
private abbrev Q := canon (· ≤ 1) true
private theorem hQ : presents (· ≤ 1) true Q := presents_canon _ _
variable {x y a b : O} {A : Set O}

def ExtensionOn (x : O) (A : Set O) : Prop :=
  ∀ (n m l : ℕ) (v : ℕ → O) (w : Fin m → O), (∀ i<n,v i<x) → (∀ j,w j∈A) →
    ∃ f : Fin m → O, (∀ j,f j<x) ∧
      ∀ u : Fin l → O, ∃ g : Fin l → O,
        AgreeMatrices Q 1 true (l+(m+n)) (push l u (push m f v)) (push l g (push m w v))

theorem project_agreement {R : Rows} {k n : ℕ} {v w r s : ℕ→O}
    (G : AgreeMatrices R 1 true k r s)
    (P : ∀ i<n, ∃ j<k, r j=v i ∧ s j=w i) : AgreeMatrices R 1 true n v w := by
  intro p hp
  induction p with
  | eqn i j =>
    obtain ⟨a,ha,A,B⟩ := P i hp.1
    obtain ⟨b,hb,C,D⟩ := P j hp.2
    simpa only [Matrix.eval,A,B,C,D] using G (.eqn a b) ⟨ha,hb⟩
  | le i j =>
    obtain ⟨a,ha,A,B⟩ := P i hp.1
    obtain ⟨b,hb,C,D⟩ := P j hp.2
    simpa only [Matrix.eval,A,B,C,D] using G (.le a b) ⟨ha,hb⟩
  | row t i j =>
    obtain ⟨a,ha,A,B⟩ := P i hp.1
    obtain ⟨b,hb,C,D⟩ := P j hp.2
    simpa only [Matrix.eval,A,B,C,D] using G (.row t a b) ⟨ha,hb⟩
  | add i j l =>
    obtain ⟨a,ha,A,B⟩ := P i hp.1
    obtain ⟨b,hb,C,D⟩ := P j hp.2.1
    obtain ⟨c,hc,E,F⟩ := P l hp.2.2
    simpa only [Matrix.eval,A,B,C,D,E,F] using G (.add a b c) ⟨ha,hb,hc⟩
  | neg _ ih => exact not_congr (ih hp)
  | conj _ _ h g => exact and_congr (h hp.1) (g hp.2)

private theorem ExtensionOn.mono {B : Set O} (H : ExtensionOn x A) (sub : B ⊆ A) :
    ExtensionOn x B := fun n m l v w hv hw=>H n m l v w hv (fun i=>sub (hw i))

theorem ExtensionOn.insert_add (H : ExtensionOn x A) (X : IsPrincipal (·+·) x)
    (ha : a∈A) (hb : b∈A) : ExtensionOn x (insert (a+b) A) := by
  intro n m l v w hv hw
  let w' : Fin (m+2)→O := Fin.cons a (Fin.cons b (fun i=>if w i=a+b then a else w i))
  have small (j : Fin (m+2)) : w' j∈A := by
    refine Fin.cases (by simpa [w'] using ha) (fun j=>?_) j
    refine Fin.cases (by simpa [w'] using hb) (fun j=>?_) j
    simp only [w',Fin.cons_succ]
    split
    · exact ha
    · exact (hw j).resolve_left (by assumption)
  obtain ⟨f',hf,F⟩ := H n (m+2) (l+1) v w' hv small
  let t := f' 0 + f' 1
  let f (j : Fin m) := if w j=a+b then t else f' j.succ.succ
  refine ⟨f,fun j=>?_,fun u=>?_⟩
  · unfold f
    split
    · exact X (hf _) (hf _)
    · exact hf _
  let u' : Fin (l+1)→O := Fin.cons t u
  obtain ⟨g,G⟩ := F u'
  let r := push (l+1) u' (push (m+2) f' v)
  let s := push (l+1) g (push (m+2) w' v)
  have first : r (l+1) = f' 0 := by simp [r,push]
  have second : r (l+1+1) = f' 1 := by simp [r,push]
  have eq : r 0=t := by simp [r,push,u']
  have sum : s (l+1) + s (l+1+1) = s 0 :=
    ((G (.add (l+1) (l+1+1) 0) ⟨by omega,by omega,by omega⟩).mp
      ⟨rfl,show r (l+1) + r (l+1+1) = r 0 by rw [first,second,eq]⟩).2
  have sa : s (l+1) = a := by simp [s,w',push]
  have sb : s (l+1+1) = b := by
    have e : w' 1=b := Fin.cons_succ _ _ 0
    simpa [s,push] using e
  rw [sa,sb] at sum
  refine ⟨fun j=>g j.succ,project_agreement G ?_⟩
  intro i hi
  change ∃ j<_, r j=push l u (push m f v) i ∧ s j=push l (fun j=>g j.succ) (push m w v) i
  by_cases il : i<l
  · refine ⟨i+1,by omega,?_⟩
    have inc : i+1<l+1 := by omega
    simp only [push,dif_pos il]
    simp only [r,s,push,dif_pos inc]
    exact ⟨Fin.cons_succ _ _ ⟨i,il⟩,rfl⟩
  simp only [push,dif_neg il]
  by_cases im : i-l<m
  · simp only [dif_pos im]
    let j : Fin m := ⟨i-l,im⟩
    by_cases h : w j=a+b
    · exact ⟨0,by omega,eq.trans (if_pos h).symm,sum.symm.trans h.symm⟩
    refine ⟨l+1+j.succ.succ.val,by simp [j]; omega,?_⟩
    have e : w' j.succ.succ=w j := by simp [w',h]
    have e' : f' j.succ.succ=f j := (if_neg h).symm
    have hl : ¬ l+1+j.succ.succ.val < l+1 := by omega
    simp only [r,s,push,dif_neg hl,Nat.add_sub_cancel_left,dif_pos j.succ.succ.isLt]
    exact ⟨e',e⟩
  simp only [dif_neg im]
  refine ⟨l+1+(m+2)+(i-l-m),by omega,?_⟩
  rw [Nat.add_assoc (l+1)]
  have hl : ¬ l+1+(m+2+(i-l-m)) < l+1 := by omega
  have hm : ¬ m+2+(i-l-m) < m+2 := by omega
  simp only [r,s,push,dif_neg hl,Nat.add_sub_cancel_left,dif_neg hm,and_self]

/-- Every point below y is built from additive principals by finite sums.
Adjoining a point may require enlarging the second tuple several times. -/
theorem global_extension_iff_principal (X : IsPrincipal (·+·) x) :
    GlobalExtensionTest x y ↔ ExtensionOn x {z | z<y ∧ IsPrincipal (·+·) z} := by
  let P : Set O := {z | z<y ∧ IsPrincipal (·+·) z}
  refine ⟨fun H n m l v w hv hw=>H n m l v w hv (fun j=>(hw j).1),?_⟩
  intro H
  have add (z : O) (zy : z<y) (A : Set O) (PA : P⊆A) (T : ExtensionOn x A) :
      ExtensionOn x (insert z A) := by
    induction z using WellFoundedLT.induction generalizing A with
    | ind z ih =>
      by_cases p : IsPrincipal (·+·) z
      · exact T.mono (Set.insert_subset (PA ⟨zy,p⟩) Set.Subset.rfl)
      obtain ⟨a,az,b,bz,e⟩ := exists_lt_add_of_not_isPrincipal_add p
      have L := ih a az (az.trans zy) A PA T
      have M := ih b bz (bz.trans zy) (insert a A) (PA.trans (Set.subset_insert _ _)) L
      have K := M.insert_add X (a:=a) (b:=b) (by simp) (by simp)
      rw [e] at K
      exact K.mono (Set.insert_subset_insert (Set.Subset.trans (Set.subset_insert _ _)
        (Set.subset_insert _ _)))
  have finite (S : Finset O) (small : ∀ z∈S,z<y) : ExtensionOn x (↑S ∪ P) := by
    induction S using Finset.induction_on with
    | empty => simpa using H
    | @insert z S _ ih =>
      rw [Finset.coe_insert,Set.insert_union]
      exact add z (small z (Finset.mem_insert_self _ _)) _ Set.subset_union_right
        (ih (fun i hi=>small i (Finset.mem_insert_of_mem hi)))
  intro n m l v w hv hw
  have B (z : O) (hz : z∈Finset.univ.image w) : z<y := by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hz
    exact hw i
  exact finite _ B n m l v w hv (fun j=>Or.inl (Finset.mem_image_of_mem _ (Finset.mem_univ j)))

/-- First witnesses are principal and at least one uses a new bounded
epsilon atom. There is no restriction on the second block. -/
def CriticalExtensionTest (x y : O) : Prop :=
  ∀ (n m l : ℕ) (v : ℕ → O) (w : Fin m → O), (∀ i<n,v i<x) →
    (∀ j,w j<y ∧ IsPrincipal (·+·) (w j)) →
    (∃ j, ∃ i ∈ (EpsTerm.code (w j)).support, x < i.val ∧ i.val∉unboundedRowOne Q) →
    ∃ f : Fin m → O, (∀ j,f j<x) ∧
      ∀ u : Fin l → O, ∃ g : Fin l → O,
        AgreeMatrices Q 1 true (l+(m+n)) (push l u (push m f v)) (push l g (push m w v))

theorem critical_extension_iff (X : x∈incomingLimits)
    (Y : IsLeast (allEpsLevels (canon (· ≤ 1) true) ∩ Set.Ioi x) y) :
    GlobalExtensionTest x y ↔ CriticalExtensionTest x y := by
  have xp : IsPrincipal (·+·) x := X.1 ▸ isPrincipal_add_omega0_opow _
  rw [global_extension_iff_principal xp]
  refine ⟨fun H n m l v w hv hw _=>H n m l v w hv hw,?_⟩
  intro H n m l v w hv hw
  by_cases B : ∀ j, w j < nextEpsLevel hQ x 0
  · exact (uniform_extension_next_epsilon X).globalTest n m l v w hv B
  apply H n m l v w hv hw
  obtain ⟨j,hj⟩ := not_forall.mp B
  have neg := (epsilon_support_le_iff_below_next hQ).not.mpr hj
  push Not at neg
  obtain ⟨i,hi,lt⟩ := neg
  refine ⟨j,i,hi,lt,?_⟩
  intro unb
  have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hi
  rw [EpsTerm.val_code] at le
  exact (le.trans_lt (hw j).1).not_ge (Y.2 ⟨(iv6_all_levels_eq_unbounded hQ).symm ▸ unb,lt⟩)

theorem limit_witness_iff_critical {R : Rows} {a b : O} (hR : presents (· ≤ 2) true R)
    (P : FirstStrictPair R 2 a b) :
    firstIncomingLimit ∈ witnessedBelow R b ↔ CriticalExtensionTest firstIncomingLimit
      (enumOrd (allEpsLevels (canon (· ≤ 1) true)) (succ ω)) := by
  have ub : ¬ BddAbove (allEpsLevels Q) := by
    rintro ⟨x,hx⟩
    obtain ⟨y,xy,hy⟩ := iv6_intersection_unbounded hQ le_rfl x
    exact xy.not_ge (hx hy)
  rw [limit_witness_iff_first_source hR P,first_source_eq_limit_iff hR P]
  apply critical_extension_iff firstIncomingLimit_least.1
  rw [firstIncomingLimit_eq_enumOrd]
  exact ⟨⟨enumOrd_mem ub _,enumOrd_strictMono ub (lt_succ _)⟩,
    fun _ h=>enumOrd_succ_le ub h.1 h.2⟩

private theorem all_smaller (pos : 0 < y)
    (H : ∀ z < y, GlobalExtensionTest x (succ z)) : GlobalExtensionTest x y := by
  intro n m l v w hv hw
  have low : Finset.univ.sup w < y :=
    (Finset.sup_lt_iff pos).mpr (fun j _=>hw j)
  exact H _ low n m l v w hv (fun j=>lt_succ_of_le (Finset.le_sup (f:=w) (Finset.mem_univ j)))

/-- A least obstructing first-block maximum, if any, cannot be a sum.
It must already contain a bounded epsilon atom strictly above the source. -/
theorem first_extension_obstruction (X : x∈incomingLimits)
    (Y : IsLeast (allEpsLevels (canon (· ≤ 1) true) ∩ Set.Ioi x) y)
    (bad : ¬GlobalExtensionTest x y) :
    ∃ z < y, GlobalExtensionTest x z ∧ ¬GlobalExtensionTest x (succ z) ∧
      IsPrincipal (·+·) z ∧ nextEpsLevel (presents_canon (· ≤ 1) true) x 0 ≤ z ∧
      ∃ i ∈ (EpsTerm.code z).support, x < i.val ∧ i.val∉unboundedRowOne (canon (· ≤ 1) true) := by
  have pos := epsilon_pos (Y.1.1 0)
  have neg := mt (all_smaller (x:=x) pos) bad
  push Not at neg
  obtain ⟨z,⟨zy,fail⟩,first⟩ := wellFounded_lt.has_min
    {z : O | z<y ∧ ¬GlobalExtensionTest x (succ z)} neg
  have high : nextEpsLevel hQ x 0 ≤ z := by
    by_contra! lo
    exact fail (fun n m l v w hv hw=>(uniform_extension_next_epsilon X).globalTest
      n m l v w hv (fun j=>(lt_succ_iff.mp (hw j)).trans_lt lo))
  have zx := (nextEpsLevel_isLeast hQ x 0).1.2.trans_le high
  have good : GlobalExtensionTest x z := all_smaller (zero_le.trans_lt zx)
    (fun t tz=>by_contra (fun e=>first t ⟨tz.trans zy,e⟩ tz))
  have xp : IsPrincipal (·+·) x := X.1 ▸ isPrincipal_add_omega0_opow _
  refine ⟨z,zy,good,fail,?_,high,?_⟩
  · by_contra notP
    apply fail
    apply (global_extension_iff_principal xp).mpr
    intro n m l v w hv hw
    exact good n m l v w hv (fun j=>(lt_succ_iff.mp (hw j).1).lt_of_ne
      (fun e=>notP (e ▸ (hw j).2)))
  have miss := (epsilon_support_le_iff_below_next hQ).not.mpr high.not_gt
  push Not at miss
  obtain ⟨i,hi,lt⟩ := miss
  refine ⟨i,hi,lt,?_⟩
  intro U
  have le := EpsTerm.atom_le_val _ (EpsTerm.code_valid _) hi
  rw [EpsTerm.val_code] at le
  exact (le.trans_lt zy).not_ge (Y.2 ⟨(iv6_all_levels_eq_unbounded hQ).symm ▸ U,lt⟩)

end LogicUnity.CrossRepo
