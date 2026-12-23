import LogicUnity.CrossRepo.RoadCrossRootPureMin

/-!
# CROSS-ROOT: which trees have a pure form

`pure_iff_fit`: a row list of a described tree has a pure tree if and only if it has a tree that is `Fit`.
`fit_not_necessary`: the tree must be chosen; `longT` is not `Fit`, but the same rows cut at another place are.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)

/-! ## `Fit` is exact up to the choice of the tree -/

theorem Wd.soft_of_plain : ∀ e : Wd, e.Plain → e.Soft
  | .one _, _ => trivial
  | .put _ _, _ => trivial
  | .sm _ _ _, _ => trivial
  | .cat a b, h => ⟨a.soft_of_plain h.1,b.soft_of_plain h.2⟩
  | .cap _ a, h => a.soft_of_plain h
  | .inn _ a, h => a.soft_of_plain h
  | .ovr _ a _ _, h => a.soft_of_plain h
  | .mk _ w _ _, h => w.soft_of_plain h
  | .ptr _ _ _, h => absurd h id
  | .nst _ _ _ _, h => absurd h id
  | .hi _ _ _, h => absurd h id

mutual
theorem Tr.fit_of_pure : ∀ t : Tr, t.Pure → t.Fit
  | .leaf _ _, _ => by rw [Tr.Fit]; trivial
  | .src _, _ => by rw [Tr.Fit]; trivial
  | .stub U, h => by rw [Tr.Pure] at h; rw [Tr.Fit]; exact U.fit_of_pure h
  | .row _ U s w, h => by
    rw [Tr.Pure] at h; rw [Tr.Fit]
    exact ⟨⟨U.fit_of_pure h.1,s.fit_of_pure h.2.1,w.fit_of_pure h.2.2⟩,fun _ =>
      .inr (.inl (w.soft_of_plain (w.plain_of_pure h.2.2)))⟩
  | .big _ U X s w, h => by
    rw [Tr.Pure] at h; rw [Tr.Fit]
    exact ⟨U.fit_of_pure h.1,X.fit_of_pure h.2.1,s.fit_of_pure h.2.2.1,w.fit_of_pure h.2.2.2⟩
theorem Sp.fit_of_pure : ∀ s : Sp, s.Pure → s.Fit
  | .eps, _ => by rw [Sp.Fit]; trivial
  | .ins _ p q, h => by rw [Sp.Pure] at h; rw [Sp.Fit]; exact ⟨p.fit_of_pure h.1,q.fit_of_pure h.2⟩
theorem Wd.fit_of_pure : ∀ e : Wd, e.Pure → e.Fit
  | .one s, h => by rw [Wd.Pure] at h; rw [Wd.Fit]; exact s.fit_of_pure h
  | .put s X, h => by rw [Wd.Pure] at h; rw [Wd.Fit]; exact ⟨s.fit_of_pure h.1,X.fit_of_pure h.2⟩
  | .sm s _ _, h => by rw [Wd.Pure] at h; rw [Wd.Fit]; exact s.fit_of_pure h
  | .cat a b, h => by rw [Wd.Pure] at h; rw [Wd.Fit]; exact ⟨a.fit_of_pure h.1,b.fit_of_pure h.2⟩
  | .cap s a, h => by rw [Wd.Pure] at h; rw [Wd.Fit]; exact ⟨s.fit_of_pure h.1,a.fit_of_pure h.2⟩
  | .inn s a, h => by rw [Wd.Pure] at h; rw [Wd.Fit]; exact ⟨s.fit_of_pure h.1,a.fit_of_pure h.2⟩
  | .ovr s a _ _, h => by rw [Wd.Pure] at h; rw [Wd.Fit]; exact ⟨s.fit_of_pure h.1,a.fit_of_pure h.2⟩
  | .mk s w _ _, h => by rw [Wd.Pure] at h; rw [Wd.Fit]; exact ⟨s.fit_of_pure h.1,w.fit_of_pure h.2⟩
  | .ptr _ _ _, h => by rw [Wd.Pure] at h; exact absurd h id
  | .nst _ _ _ _, h => by rw [Wd.Pure] at h; exact absurd h id
  | .hi _ _ _, h => by rw [Wd.Pure] at h; exact absurd h id
end

/-- **The trees with a pure form**: some described tree with the same rows is pure if and only if some described tree with the
same rows is `Fit`. -/
theorem pure_iff_fit (t : Tr) : (∃ t' : Tr, t'.rows = t.rows ∧ t'.desc.isSome = true ∧ t'.Pure) ↔
    ∃ t' : Tr, t'.rows = t.rows ∧ t'.desc.isSome = true ∧ t'.Fit := by
  constructor
  · rintro ⟨t',r,d,p⟩
    exact ⟨t',r,d,t'.fit_of_pure p⟩
  · rintro ⟨u,r,d,f⟩
    obtain ⟨t',r',d',p⟩ := redundant_fit u d f
    exact ⟨t',r'.trans r,by rw [d']; exact d,p⟩

/-! ## `Fit` is not necessary for the tree itself -/

/-- A closed piece whose rank is above `par1`. -/
def liftW : Wd := .inn topS (.one topS)
def nstW : Wd := .nst topS (.one topS) (.one lowS1) (.one ins1)
/-- Both pieces in one word over the seed. -/
def longT : Tr := .row .opn sd topS (.cat liftW nstW)
/-- The first piece in the base. -/
def cutT : Tr := .row .opn (.row .opn sd topS liftW) topS nstW

theorem longT_desc : longT.desc.isSome = true := by decide +kernel
theorem cutT_desc : cutT.desc.isSome = true := by decide +kernel
theorem cutT_rows : cutT.rows = longT.rows := by decide +kernel
/-- The part `par1` is above the seed. -/
theorem par1_above : ¬ ∀ w, par1.desc.bind asExpr = some w → LeB (pureD .seed) w := fun h => by
  obtain ⟨w,hw⟩ := Option.isSome_iff_exists.mp par1_pure
  have a : (par1.desc.bind asExpr).map (fun w => cmpG (pureD w) (pureD .seed)) = some .gt := by decide +kernel
  have b := h w hw
  rw [hw,Option.map_some] at a
  unfold LeB at b
  rw [Option.some.inj a] at b
  simp at b

theorem longT_not_fit : ¬ longT.Fit := fun h => by
  rw [longT,Tr.Fit] at h
  rcases h.2 rfl with q|q|q
  · cases q
  · exact q.2
  · refine par1_above (q _ sd_desc par1 ?_)
    simp [liftW,nstW,Wd.trees,Sp.trees,lowS1]

theorem cutT_fit : cutT.Fit := by
  simp [cutT,Tr.Fit,Sp.Fit,Wd.Fit,liftW,nstW,topS,lowS1,ins1,sd,par1,par2,Wd.shut]

/-- **`Fit` of a tree is not necessary for a pure form**: `longT` is not `Fit` and has one. -/
theorem fit_not_necessary : ¬ longT.Fit ∧
    ∃ t' : Tr, t'.rows = longT.rows ∧ t'.desc.isSome = true ∧ t'.Pure :=
  ⟨longT_not_fit,(pure_iff_fit _).mpr ⟨cutT,cutT_rows,cutT_desc,cutT_fit⟩⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
