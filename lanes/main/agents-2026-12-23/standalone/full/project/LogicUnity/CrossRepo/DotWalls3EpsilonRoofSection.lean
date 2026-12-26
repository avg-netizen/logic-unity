-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3EpsilonRoofSection; 107 of 133 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofSecondAnchor
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofTwoBandCompress

/-! # DotWalls3EpsilonRoofSection

8 of the 8 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof:
`Section`, `SectionEq`, `FullSection`, `OpenSection`, `FullSection.open_section`, `Section.closed_cut`,
`OpenSection.carry_pair`.
-/

namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw

open Walls3IsoCoreDownwardCofinal

open RnCarlsonRecurrence (NoRow2Across)

open scoped Ordinal

variable {R:Rows} {n:ℕ} {L A A' W H d d':O}

/-- An arbitrary closed signed prefix with a single root
that can continue beyond its cap. This may contain any
finite or infinite number of internal P3 peaks. -/
structure Section (R:Rows) (n:ℕ) (A W H:O):Prop where
  Apos:0 < A
  Wpos:0 < W
  profile:CrossProfile R n A H
  reach:R 1 A H
  capReach:R 1 A (A+W)
  no3:∀ b>0,∀ j,3≤j→j≤n→¬R j A (A+b)
  outside:∀ x,A < x→x≤A+W→∀ y,A+W < y→¬R 1 x y

def SectionEq (R:Rows) (n:ℕ) (A A' W:O):Prop:=
  ∀ a b,a≤b→b≤W→∀ j,1≤j→j≤n→(R j (A+a) (A+b)↔R j (A'+a) (A'+b))

structure FullSection (R:Rows) (n:ℕ) (A W H:O):Prop where
  stem:Section R n A W H
  noafter:∀ b>W,¬R 2 A (A+b)
  shift:∀ a b,a≤b→∀ j,1≤j→j≤n→(R j (A+W+a) (A+W+b)↔R j a b)

structure OpenSection (R:Rows) (n:ℕ) (A W H d:O):Prop where
  stem:Section R n A W H
  reaches:∀ b < W+d,R 1 A (A+b)
  noafter:∀ b,W < b→b < W+d→¬R 2 A (A+b)
  shift:∀ a b,a≤b→b < d→∀ j,1≤j→j≤n→(R j (A+W+a) (A+W+b)↔R j a b)

namespace FullSection

theorem open_section (hR:presents (·≤n) false R) (hn:2≤n) (F:FullSection R n A W H)
    (fit:∀ b < W+d,A+b≤H):OpenSection R n A W H d:=
  ⟨F.stem,fun b hb=>(rowsN_laws1 hR (by omega)).between F.stem.reach le_self_add (fit b hb),
    fun b bp _=>F.noafter b bp,fun a b ab _ j j1 jn=>F.shift a b ab j j1 jn⟩

end FullSection

namespace Section

theorem closed_cut (hR:presents (·≤n) false R) (hn:2≤n) (F:Section R n A W H)
    {x y:O} (xa:x≠A) (xc:x≤A+W) (cy:A+W < y):¬R 2 x y:=by
  intro T
  rcases lt_trichotomy x A with low|eq|high
  · exact F.profile.two x low y (le_self_add.trans cy.le) T
  · exact xa eq
  · exact F.outside x high xc y cy (rowsN_mono hR le_rfl (by decide) hn T)

end Section

namespace OpenSection

/-- Tail compression across an arbitrary fixed prefix. Only
the prefix-pair data and signed tail offsets matter. -/
theorem compare (hR:presents (·≤n) false R) (hn:2≤n)
    (F:OpenSection R n A W H d) (G:OpenSection R n A' W H d') (eq:SectionEq R n A A' W)
    {U:Finset O} {g:O→O} (gi:IsIsoOnN R n U g) (zero:0∈U) (g0:g 0=0)
    (gc:∀ a∈U,g a < d') {a b:O} (ab:a < b) (bd:b < W+d)
    (au:W≤a→a-W∈U) (bu:W≤b→b-W∈U):
    mapTail W g a < mapTail W g b∧∀ j,1≤j→j≤n→
      (R j (A'+mapTail W g a) (A'+mapTail W g b)↔R j (A+a) (A+b)):=by
  rcases lt_or_ge b W with bl|bh
  · simp only [mapTail,if_pos bl,if_pos (ab.trans bl)]
    exact ⟨ab,fun j j1 jn=>(eq a b ab.le bl.le j j1 jn).symm⟩
  obtain ⟨t,rfl⟩:=exists_add_of_le bh
  have tU:t∈U:=by simpa using bu bh
  have td:t < d:=(add_lt_add_iff_left _).1 bd
  have bt:mapTail W g (W+t)=W+g t:=by simp [mapTail,not_lt.2 le_self_add,Ordinal.add_sub_cancel]
  rw [bt]
  rcases lt_or_ge a W with al|ah
  · rw [mapTail,if_pos al]
    refine ⟨al.trans_le le_self_add,fun j j1 jn=>?_⟩
    rcases eq_zero_or_pos t with rfl|tp
    · simp only [g0,add_zero];exact (eq a W al.le le_rfl j j1 jn).symm
    · have gp:0 < g t:=by rw [←g0];exact gi.1 zero tU tp
      rcases eq_zero_or_pos a with rfl|ap
      · simp only [add_zero]
        rcases j1.eq_or_lt with rfl|jr
        · exact iff_of_true (G.reaches _ ((add_lt_add_iff_left _).2 (gc _ tU))) (F.reaches _ bd)
        · exact iff_of_false (fun T=>G.noafter _ (lt_add_of_pos_right _ gp) ((add_lt_add_iff_left _).2 (gc _ tU)) (rowsN_mono hR (by decide) (by omega) jn T))
            (fun T=>F.noafter _ (lt_add_of_pos_right _ tp) bd (rowsN_mono hR (by decide) (by omega) jn T))
      · exact iff_of_false (fun T=>G.stem.outside _ (lt_add_of_pos_right _ ap)
            ((add_le_add_iff_left _).2 al.le) _ (by rw [←add_assoc];exact lt_add_of_pos_right _ gp)
            (rowsN_mono hR le_rfl j1 jn T))
          (fun T=>F.stem.outside _ (lt_add_of_pos_right _ ap) ((add_le_add_iff_left _).2 al.le)
            _ (by rw [←add_assoc];exact lt_add_of_pos_right _ tp) (rowsN_mono hR le_rfl j1 jn T))
  · obtain ⟨u,rfl⟩:=exists_add_of_le ah
    have uU:u∈U:=by simpa using au ah
    have ut:u < t:=(add_lt_add_iff_left _).1 ab
    have lt:=gi.1 uU tU ut
    rw [show mapTail W g (W+u)=W+g u by simp [mapTail,not_lt.2 le_self_add,Ordinal.add_sub_cancel]]
    refine ⟨(add_lt_add_iff_left _).2 lt,fun j j1 jn=>?_⟩
    rw [←add_assoc,←add_assoc,←add_assoc,←add_assoc]
    exact (G.shift _ _ lt.le (gc _ tU) j j1 jn).trans ((gi.2 _ uU _ tU j j1 jn).trans (F.shift _ _ ut.le td j j1 jn).symm)

theorem carry_pair (hR:presents (·≤n) false R) (hn:2≤n)
    (F:OpenSection R n A W H d) (G:OpenSection R n A' W H d') (eq:SectionEq R n A A' W)
    {U:Finset O} {g:O→O} (gi:IsIsoOnN R n U g) (zero:0∈U) (g0:g 0=0)
    (gc:∀ a∈U,g a < d') {x y:O} (xy:x < y)
    (low:x < A→x < A') (xu:A+W≤x→x-(A+W)∈U) (yu:A+W≤y→y-(A+W)∈U)
    (yd:y < A+W+d) (yh:y≤H) (fh:carry A A' (mapTail W g) y≤H):
    carry A A' (mapTail W g) x < carry A A' (mapTail W g) y∧∀ j,1≤j→j≤n→
      (R j (carry A A' (mapTail W g) x) (carry A A' (mapTail W g) y)↔R j x y):=by
  rcases lt_or_ge y A with yl|yh'
  · rw [carry_low (xy.trans yl),carry_low yl];exact ⟨xy,fun _ _ _=>Iff.rfl⟩
  obtain ⟨b,rfl⟩:=exists_add_of_le yh'
  rcases lt_or_ge x A with xl|xh
  · rw [carry_low xl,carry_high]
    refine ⟨(low xl).trans_le le_self_add,fun j j1 jn=>?_⟩
    exact CrossProfile.all (H':=H) hR hn G.stem.profile F.stem.profile (low xl) xl le_self_add le_self_add
      (by simpa only [carry_high] using fh) yh j1 jn
  obtain ⟨a,rfl⟩:=exists_add_of_le xh
  rw [carry_high,carry_high]
  have ab:a < b:=(add_lt_add_iff_left _).1 xy
  have bd:b < W+d:=(add_lt_add_iff_left A).1 (by rw [←add_assoc];exact yd)
  have au:W≤a→a-W∈U:=by
    intro h
    have e:A+a=A+W+(a-W):=by rw [add_assoc,Ordinal.add_sub_cancel_of_le h]
    have mem:=xu (e.symm ▸ le_self_add)
    rwa [e,Ordinal.add_sub_cancel] at mem
  have bu:W≤b→b-W∈U:=by
    intro h
    have e:A+b=A+W+(b-W):=by rw [add_assoc,Ordinal.add_sub_cancel_of_le h]
    have mem:=yu (e.symm ▸ le_self_add)
    rwa [e,Ordinal.add_sub_cancel] at mem
  obtain ⟨lt,cmp⟩:=compare hR hn F G eq gi zero g0 gc ab bd au bu
  exact ⟨(add_lt_add_iff_left _).2 lt,cmp⟩

end OpenSection

end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
