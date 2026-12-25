import LogicUnity.CrossRepo.DotRankWidthFiveReplaySeamSync

namespace LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed
open LogicUnity.TrackA.Raw
open LogicUnity.CrossRepo.RawBLPWellFormed
open LogicUnity.CrossRepo.DotRankWidthFiveSeam

/-- Induction on the actual rank derivation, rather than ordinal
induction alone (neutral M edges need not lower the ordinal). -/
theorem sync_rank {R : Pat→Pat→Prop}
    (sync : ∀ P Q,R P Q → Valid P → Sync R P Q)
    {P Q:Pat} {α:Ordinal.{0}} (hq:HasRankRaw Q α) (a:R P Q) (v:Valid P) :
    HasRankRaw P α := by
  induction hq generalizing P with
  | @zero Q ca =>
    rcases sync P Q a v with rfl|⟨U,eq,same,_,_,_⟩
    · exact .zero ca
    · exact (eq _).mpr (.zero (same.trans ca))
  | @del Q α ca r ih =>
    rcases sync P Q a v with rfl|⟨U,eq,same,⟨al,valid⟩,_,_⟩
    · exact .del ca r
    · exact (eq _).mpr (.del (same.trans ca) (ih al valid))
  | @succ Q α ca r ih =>
    rcases sync P Q a v with rfl|⟨U,eq,same,⟨al,valid⟩,_,_⟩
    · exact .succ ca r
    · exact (eq _).mpr (.succ (same.trans ca) (ih al valid))
  | @lim Q f qs ca calls rs ih =>
    rcases sync P Q a v with rfl|⟨U,eq,same,_,_,step⟩
    · exact .lim f qs ca calls rs
    · have ex : ∀ m, ∃ Z,E U (m+1)=some Z ∧ HasRankRaw Z (f m) := by
        intro m
        obtain ⟨Z,run,al,valid⟩:=step (m+1) (qs m) ca (calls m)
        exact ⟨Z,run,ih m al valid⟩
      choose ps hp hr using ex
      exact (eq _).mpr (.lim f ps (same.trans ca) hp hr)
  | @trans Q Z α ca run r ih =>
    rcases sync P Q a v with rfl|⟨U,eq,same,_,step,_⟩
    · exact .trans ca run r
    · obtain ⟨W,call,al,valid⟩:=step Z ca run
      exact (eq _).mpr (.trans (same.trans ca) call (ih al valid))

#print axioms sync_rank
end LogicUnity.CrossRepo.DotRankWidthFiveSeam.Typed
