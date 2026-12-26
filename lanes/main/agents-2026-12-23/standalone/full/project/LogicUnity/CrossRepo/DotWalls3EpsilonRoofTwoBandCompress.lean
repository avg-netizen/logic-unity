-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWalls3EpsilonRoofTwoBandCompress; 16 of 121 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Opus 5.6.
import LogicUnity.CrossRepo.DotWalls3EpsilonRoofBase

/-! # DotWalls3EpsilonRoofTwoBandCompress

5 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof:
`mapTail`, `mapTail_fix`, `mapTail_bound`.
-/

namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof

open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61

open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw

open Walls3IsoCoreDownwardCofinal

open LogicUnity.CrossRepo.RnKappaIndex (Min1)

open scoped Ordinal

variable {R:Rows} {n:ℕ} {L H:O}

noncomputable def mapTail (L:O) (g:O→O) (a:O):O:=if a < L then a else L+g (a-L)

theorem mapTail_low {g:O→O} {a:O} (h:a < L):mapTail L g a=a:=if_pos h

theorem mapTail_high (g:O→O) (a:O):mapTail L g (L+a)=L+g a:=by
  rw [mapTail,if_neg (not_lt.2 le_self_add),Ordinal.add_sub_cancel]

theorem mapTail_fix {g:O→O} {a:O}
    (h:∀ t,a=L+t→g t=t):mapTail L g a=a:=by
  rcases lt_or_ge a L with low|high
  · exact mapTail_low low
  obtain ⟨t,rfl⟩:=exists_add_of_le high
  rw [mapTail_high,h t rfl]

theorem mapTail_bound {g:O→O} {a d:O} (h:∀ t,a=L+t→g t < d):
    mapTail L g a < L+d:=by
  rcases lt_or_ge a L with low|high
  · rw [mapTail_low low];exact low.trans_le le_self_add
  obtain ⟨t,rfl⟩:=exists_add_of_le high
  rw [mapTail_high];exact (add_lt_add_iff_left _).2 (h t rfl)

end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
