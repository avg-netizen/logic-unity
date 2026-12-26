-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3EpsilonRoofMultiCompress; 139 of 162 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofMultiFrame
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSecondAnchor

/-! # DotWalls3EpsilonRoofMultiCompress

8 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof.MultiFrame:
`compressOff`, `compressOff_bound`, `compressOff_fix`, `carry_multi_pair`.
-/

namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw

open Walls3IsoCoreDownwardCofinal

open LogicUnity.CrossRepo.RnKappaIndex (Min1)

open scoped Ordinal

namespace MultiFrame

noncomputable def compress (m:ℕ) (g:O→O) (u:Code):Code:=(u.1,if u.1=m then g u.2 else u.2)

noncomputable def compressOff (L:O) (m:ℕ) (g:O→O) (a:O):O:=
  if a < L*(m:O) then a else L*(m:O)+g (a-L*(m:O))

variable {R:Rows} {n m:ℕ} {L A A' d d':O} {g:O→O} {U:Finset O}

theorem compress_off {u:Code} (hu:fits L m d u):
    off L (compress m g u)=compressOff L m g (off L u) := by
  rcases hu.1.lt_or_eq with low|eq
  · have h:off L u < L*(m:O):=by
      have h':off L u < L*((u.1+1:ℕ):O):=by rw [mul_succ_right];exact (add_lt_add_iff_left _).2 (hu.2.1 low)
      exact h'.trans_le (mul_le_mul_right (by exact_mod_cast (show u.1+1≤m by omega)) L)
    rw [compressOff,if_pos h]
    simp only [compress,off,if_neg low.ne]
  · have h:L*(m:O)≤off L u:=by change _≤L*(u.1:O)+u.2;rw [eq];exact le_self_add
    rw [compressOff,if_neg h.not_gt]
    simp only [compress,off,eq,if_true,Ordinal.add_sub_cancel]

theorem compress_fits {u:Code} (hu:fits L m d u) (gc:∀ a∈U,g a < d')
    (h:u.1=m→u.2∈U):fits L m d' (compress m g u) := by
  refine ⟨hu.1,?_,?_⟩
  · intro lt
    change u.1 < m at lt
    simp only [compress,if_neg lt.ne]
    exact hu.2.1 lt
  · intro eq
    change u.1=m at eq
    simp only [compress,if_pos eq]
    exact gc _ (h eq)

theorem compressOff_bound {a:O} (ha:a < L*(m:O)+d)
    (rule:∀ b,a=L*(m:O)+b→g b < d'):
    compressOff L m g a < L*(m:O)+d' := by
  rcases lt_or_ge a (L*(m:O)) with low|high
  · rw [compressOff,if_pos low];exact low.trans_le le_self_add
  obtain ⟨b,rfl⟩:=exists_add_of_le high
  rw [compressOff,if_neg (not_lt.2 le_self_add),Ordinal.add_sub_cancel]
  exact (add_lt_add_iff_left _).2 (rule b rfl)

theorem compressOff_fix {a:O} (rule:∀ b,a=L*(m:O)+b→g b=b):
    compressOff L m g a=a := by
  rcases lt_or_ge a (L*(m:O)) with low|high
  · exact if_pos low
  obtain ⟨b,rfl⟩:=exists_add_of_le high
  rw [compressOff,if_neg (not_lt.2 le_self_add),Ordinal.add_sub_cancel,rule _ rfl]

theorem compress_compare (hR:presents (·≤n) false R) (hn:2≤n) (hL:0 < L) (min:Min1 (R 1) L)
    (B:MultiFrame R n L A m d) (D:MultiFrame R n L A' m d')
    (S0:0∈U) (g0:g 0=0) (gc:∀ a∈U,g a < d') (gi:IsIsoOnN R n U g)
    {u v:Code} (hu:fits L m d u) (hv:fits L m d v)
    (uU:u.1=m→u.2∈U) (vU:v.1=m→v.2∈U) (before:Earlier u v):
    Earlier (compress m g u) (compress m g v)∧∀ j,1≤j→j≤n→
      (R j (point A' L (compress m g u)) (point A' L (compress m g v))↔R j (point A L u) (point A L v)) := by
  classical
  have hu':=compress_fits hu gc uU
  have hv':=compress_fits hv gc vU
  have still:Earlier (compress m g u) (compress m g v):=by
    rcases before with lt|⟨eq,ab⟩
    · exact Or.inl lt
    · refine Or.inr ⟨eq,?_⟩
      by_cases h:u.1=m
      · have h':v.1=m:=eq.symm.trans h
        simp only [compress,if_pos h,if_pos h']
        exact gi.1 (uU h) (vU h') ab
      · have h':v.1≠m:=fun he=>h (eq.trans he)
        simp only [compress,if_neg h,if_neg h'];exact ab
  have zero_iff:∀ (a:Code),fits L m d a→(a.1=m→a.2∈U)→((compress m g a).2=0↔a.2=0):=by
    intro a fit aU
    by_cases h:a.1=m
    · simp only [compress,if_pos h]
      constructor
      · intro z
        by_contra! no
        have lt:=gi.1 S0 (aU h) (pos_of_ne_zero no)
        rw [g0,z] at lt;exact (lt_irrefl _ lt)
      · intro eq;rw [eq,g0]
    · simp [compress,h]
  have u0:FirstRoot (compress m g u)↔FirstRoot u:=by
    unfold FirstRoot
    exact and_congr Iff.rfl (zero_iff u hu uU)
  refine ⟨still,fun j j1 jn=>?_⟩
  rw [frame_edge hR hn hL min D hu' hv' still j1 jn,frame_edge hR hn hL min B hu hv before j1 jn]
  unfold Edge
  by_cases first:FirstRoot u
  · have first':FirstRoot (compress m g u):=u0.mpr first
    rw [if_pos first,if_pos first',zero_iff v hv vU]
    rfl
  have first':¬FirstRoot (compress m g u):=fun h=>first (u0.mp h)
  rw [if_neg first,if_neg first']
  by_cases e:u.1=v.1
  · have ee:(compress m g u).1=(compress m g v).1:=e
    rw [if_pos e,if_pos ee]
    by_cases h:u.1=m
    · have h':v.1=m:=e.symm.trans h
      simp only [compress,if_pos h,if_pos h']
      exact gi.2 _ (uU h) _ (vU h') j j1 jn
    · have h':v.1≠m:=fun he=>h (e.trans he)
      simp only [compress,if_neg h,if_neg h']
  · have ee:(compress m g u).1≠(compress m g v).1:=e
    rw [if_neg e,if_neg ee]

theorem carry_multi_pair (hR:presents (·≤n) false R) (hn:2≤n) (hL:0 < L) (min:Min1 (R 1) L)
    {H:O} (P1:CrossProfile R n A H) (P2:CrossProfile R n A' H)
    (B:MultiFrame R n L A m d) (D:MultiFrame R n L A' m d')
    (S0:0∈U) (g0:g 0=0) (gc:∀ a∈U,g a < d') (gi:IsIsoOnN R n U g)
    {x y:O} (xy:x < y) (low:x < A→x < A')
    (hx:A+L*(m:O)≤x→x-(A+L*(m:O))∈U)
    (hy:A+L*(m:O)≤y→y-(A+L*(m:O))∈U)
    (yd:y < A+L*(m:O)+d) (yh:y≤H) (fh:carry A A' (compressOff L m g) y≤H):
    carry A A' (compressOff L m g) x < carry A A' (compressOff L m g) y∧∀ j,1≤j→j≤n→
      (R j (carry A A' (compressOff L m g) x) (carry A A' (compressOff L m g) y)↔R j x y):=by
  rcases lt_or_ge y A with yl|yh'
  · rw [carry_low (xy.trans yl),carry_low yl];exact ⟨xy,fun _ _ _=>Iff.rfl⟩
  obtain ⟨b,rfl⟩:=exists_add_of_le yh'
  rcases lt_or_ge x A with xl|xh
  · rw [carry_low xl,carry_high]
    refine ⟨(low xl).trans_le le_self_add,fun j j1 jn=>?_⟩
    exact CrossProfile.all hR hn (H':=H) P2 P1 (low xl) xl le_self_add le_self_add
      (by simpa only [carry_high] using fh) yh j1 jn
  obtain ⟨a,rfl⟩:=exists_add_of_le xh
  rw [carry_high,carry_high]
  have ab:a < b:=(add_lt_add_iff_left _).1 xy
  have bd:b < L*(m:O)+d:=(add_lt_add_iff_left A).1 (by rw [←add_assoc];exact yd)
  obtain ⟨u,uf,ua⟩:=code_of_offset hL (ab.trans bd)
  obtain ⟨v,vf,vb⟩:=code_of_offset hL bd
  have before:Earlier u v:=(off_lt_iff hL uf vf).mp (by rwa [ua,vb])
  have uU:u.1=m→u.2∈U:=by
    intro h
    have eq:a=L*(m:O)+u.2:=by rw [←ua];simp [off,h]
    have ax:A+L*(m:O)≤A+a:=by rw [eq,←add_assoc];exact le_self_add
    have hq:=hx ax
    rwa [eq,←add_assoc,Ordinal.add_sub_cancel] at hq
  have vU:v.1=m→v.2∈U:=by
    intro h
    have eq:b=L*(m:O)+v.2:=by rw [←vb];simp [off,h]
    have by':A+L*(m:O)≤A+b:=by rw [eq,←add_assoc];exact le_self_add
    have hq:=hy by'
    rwa [eq,←add_assoc,Ordinal.add_sub_cancel] at hq
  obtain ⟨ear,cmp⟩:=compress_compare hR hn hL min B D S0 g0 gc gi uf vf uU vU before
  have uf':=compress_fits uf gc uU
  have vf':=compress_fits vf gc vU
  have lt:off L (compress m g u) < off L (compress m g v):=(off_lt_iff hL uf' vf').mpr ear
  rw [compress_off uf,compress_off vf,ua,vb] at lt
  refine ⟨(add_lt_add_iff_left _).2 lt,fun j j1 jn=>?_⟩
  have rel:=cmp j j1 jn
  rw [point_eq,point_eq,point_eq,point_eq,compress_off uf,compress_off vf,ua,vb] at rel
  exact rel

end MultiFrame

end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
