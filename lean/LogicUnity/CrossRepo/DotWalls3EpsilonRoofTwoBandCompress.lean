import LogicUnity.CrossRepo.DotWalls3EpsilonRoofTwoBandReach
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa RoadWalls3EpsLaw
open Walls3LocalizedIsoReflection Walls3IsoCoreDownwardCofinal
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

theorem TwoBand.mapped_compare (hR:presents (·≤n) false R) (hn:2≤n) (min:Min1 (R 1) L)
    {A A' d d':O} (B:TwoBand R n L A d) (C:TwoBand R n L A' d')
    {g:O→O} {U:Finset O} (S0:0∈U) (g0:g 0=0) (gc:∀ a∈U,g a < d')
    (gi:IsIsoOnN R n U g) {a b:O} (ab:a < b) (bd:b < L+d)
    (ha:L≤a→a-L∈U) (hb:L≤b→b-L∈U):
    mapTail L g a < mapTail L g b∧∀ j,1≤j→j≤n→
      (R j (A'+mapTail L g a) (A'+mapTail L g b)↔R j (A+a) (A+b)) := by
  rcases lt_or_ge b L with bl|lb
  · have al:=ab.trans bl
    rw [mapTail_low al,mapTail_low bl]
    exact ⟨ab,fun j j1 jn=>(B.compare hR hn min C ab bd (bl.trans_le le_self_add) j1 jn).symm⟩
  obtain ⟨t,rfl⟩:=exists_add_of_le lb
  have tU:t∈U:=by simpa using hb le_self_add
  have td:t < d:=(add_lt_add_iff_left _).1 bd
  have gt:=gc _ tU
  rw [mapTail_high]
  rcases lt_or_ge a L with al|la
  · rw [mapTail_low al]
    refine ⟨al.trans_le le_self_add,fun j j1 jn=>?_⟩
    rcases eq_zero_or_pos a with rfl|ap
    · simp only [add_zero]
      have tpos:0 < L+t:= (al:0 < L).trans_le le_self_add
      have gtpos:0 < L+g t:=al.trans_le le_self_add
      have iff:(L+g t=L)↔L+t=L:=by
        constructor
        · intro e
          have gz:g t=0:=add_left_cancel (show L+g t=L+0 by simpa using e)
          have tz:t=0:=by
            by_contra! no
            have lt:=gi.1 S0 tU (pos_of_ne_zero no)
            exact (show ¬g 0 < g t from by rw [g0,gz];exact lt_irrefl _) lt
          simp [tz]
        · intro e
          have tz:t=0:=add_left_cancel (show L+t=L+0 by simpa using e)
          simp [tz,g0]
      exact (C.root_type hR hn gtpos ((add_lt_add_iff_left _).2 gt) j1 jn).trans
        ((by rw [iff]):(j=1∨(j=2∧L+g t=L))↔(j=1∨(j=2∧L+t=L))) |>.trans (B.root_type hR hn tpos bd j1 jn).symm
    · have no (Z b' s:O) (F:TwoBand R n L Z s):¬R j (Z+a) (Z+L+b'):=by
        intro T
        have v:R 1 (Z+a) (Z+L):=(rowsN_laws1 hR (by omega)).between (rowsN_mono hR le_rfl j1 jn T)
          ((add_lt_add_iff_left _).2 al).le le_self_add
        exact min a al ((F.inner a L ap al.le le_rfl 1 le_rfl (by omega)).1 v)
      rw [←add_assoc,←add_assoc]
      exact iff_of_false (no A' (g t) d' C) (no A t d B)
  obtain ⟨r,rfl⟩:=exists_add_of_le la
  have rU:r∈U:=by simpa using ha le_self_add
  have rt:r < t:=(add_lt_add_iff_left _).1 ab
  have grt:=gi.1 rU tU rt
  rw [mapTail_high]
  refine ⟨(add_lt_add_iff_left _).2 grt,fun j j1 jn=>?_⟩
  rw [←add_assoc,←add_assoc,←add_assoc,←add_assoc]
  exact (C.after _ _ grt.le gt j j1 jn).trans ((gi.2 _ rU _ tU j j1 jn).trans (B.after _ _ rt.le td j j1 jn).symm)

theorem carry_two_pair (hR:presents (·≤n) false R) (hn:2≤n) (min:Min1 (R 1) L)
    {A A' d d':O} (P1:CrossProfile R n A H) (P2:CrossProfile R n A' H)
    (B:TwoBand R n L A d) (C:TwoBand R n L A' d')
    {g:O→O} {U:Finset O} (S0:0∈U) (g0:g 0=0) (gc:∀ a∈U,g a < d')
    (gi:IsIsoOnN R n U g) {x y:O} (xy:x < y)
    (low:x < A→x < A')
    (hx:A+L≤x→x-(A+L)∈U)
    (hy:A+L≤y→y-(A+L)∈U)
    (yd:y < A+L+d) (yh:y≤H) (fh:carry A A' (mapTail L g) y≤H):
    carry A A' (mapTail L g) x < carry A A' (mapTail L g) y∧∀ j,1≤j→j≤n→
      (R j (carry A A' (mapTail L g) x) (carry A A' (mapTail L g) y)↔R j x y) := by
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
  have bd:b < L+d:=(add_lt_add_iff_left A).1 (by rw [←add_assoc];exact yd)
  have aU:L≤a→a-L∈U:=by
    intro al
    obtain ⟨r,rfl⟩:=exists_add_of_le al
    have ee:A+L≤A+(L+r):=by rw [←add_assoc];exact le_self_add
    have h:=hx ee
    simpa [←add_assoc,Ordinal.add_sub_cancel] using h
  have bU:L≤b→b-L∈U:=by
    intro bl
    obtain ⟨r,rfl⟩:=exists_add_of_le bl
    have ee:A+L≤A+(L+r):=by rw [←add_assoc];exact le_self_add
    have h:=hy ee
    simpa [←add_assoc,Ordinal.add_sub_cancel] using h
  obtain ⟨lt,comp⟩:=B.mapped_compare hR hn min C S0 g0 gc gi ab bd aU bU
  exact ⟨(add_lt_add_iff_left _).2 lt,comp⟩

#print axioms TwoBand.mapped_compare
#print axioms carry_two_pair
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
