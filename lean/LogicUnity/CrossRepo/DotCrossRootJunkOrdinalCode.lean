import LogicUnity.CrossRepo.DotCrossRootJunkColorRank
import LogicUnity.CrossRepo.PointerCoverCompare
import LogicUnity.CrossRepo.RnLowChains
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace LogicUnity.CrossRepo.DotCrossRootJunkWord
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open _root_.LogicUnity.CrossRepo.PointerCover.Stack hiding code weight note below
open _root_.LogicUnity.CrossRepo.PointerCover.Stack.Flow
open scoped Ordinal

local notation "SC" => _root_.LogicUnity.CrossRepo.PointerCover.Stack.code
local notation "Out" => _root_.LogicUnity.CrossRepo.PointerCover.Stack.Script.out

/-- Only the exterior deletion marker has weight zero. Loop exponents
count internal cut visits, not the exterior marker weights. -/
noncomputable def ρ (p : ℕ) : O := if p=1 then 0 else 1

theorem rho_flat : Flat ρ 3 := by
  intro p H
  simp [ρ,show p≠1 by omega]

/-- Lift the already existing pure Script compiler to the colored
pointer calculus by using its general exterior-environment law. -/
theorem script_rank {w : Word} {a : O} (R : RankW w a) : Allowed w→Out ρ 3 w=a := by
  induction R with
  | empty => exact fun _=>rfl
  | @junk w a R IH =>
    intro A
    rw [old ρ w (p:=1) (by decide)]
    change Out ρ 3 w+ρ 1=a
    rw [IH (allowed_prefix A)];simp [ρ]
  | @root w a R IH =>
    intro A
    rw [old ρ w (p:=0) (by decide)]
    change Out ρ 3 w+ρ 0=a+1
    rw [IH (allowed_prefix A)];simp [ρ]
  | @lim w p P Q f R IH =>
    intro A
    let H := w.take (p-3)
    let B := w.drop (p-3)
    have E : H++B=w := List.take_append_drop ..
    have L : H.length+3=p := by simp [H,List.length_take,Nat.min_eq_left (by omega : p-3≤w.length)];omega
    have Bpos : 0<B.length := by simp [B];omega
    have see : Sees (id : O→O) := ⟨monotone_id,fun l f b=>lim_le l f b⟩
    have op := opened see rho_flat H (t:=B) Bpos
    change Out ρ 3 ((H++B)++[H.length+3])=⨆ m:ℕ,Out ρ 3 (H++blocks (H.length+3) B (2^(m+1))) at op
    rw [E,L] at op
    rw [op]
    congr 1;funext m
    change Out ρ 3 (openAt w p m)=f m
    exact IH m (move_valid A (by rw [step_snoc,if_neg (by omega)]))

/-- Computable exact Cantor normal form: the exponent side is the
original UNWEIGHTED script compiler. Weighting the exponent as well
would be incorrect (external junk and internal jump counts differ). -/
def coloredCNF : Script→NONote
  | .nil => 0
  | .say p => if p=1 then 0 else NONote.ofNat 1
  | .seq s t => coloredCNF s+coloredCNF t
  | .loop s a => coloredCNF s * pow (cnf a)

theorem coloredCNF_exact (s : Script) : (coloredCNF s).repr=Script.eval ρ s := by
  induction s with
  | nil => rfl
  | say p =>
    unfold coloredCNF ρ Script.eval
    split
    · rfl
    · change ONote.repr (ONote.ofNat 1)=1
      simp
  | seq s t H J => rw [coloredCNF,NONote.repr_add,H,J];rfl
  | loop s a H J => rw [coloredCNF,NONote.repr_mul,repr_pow,H,cnf_exact,Script.eval,up,rep_ord]

def wordNote (w : Word) : NONote := coloredCNF (SC w)

theorem wordNote_exact {w : Word} (A : Allowed w) : HasRankRaw (tape w) (wordNote w).repr := by
  obtain ⟨a,R⟩:=rank_exists w A
  have E : (wordNote w).repr=a := (coloredCNF_exact _).trans (script_rank R A)
  exact E.symm ▸ rank_sound R A

theorem wordNote_lt_epsilon (w : Word) : (wordNote w).repr<ε₀ :=
  LogicUnity.CrossRepo.RnLowChains.note_repr_lt_epsilon (wordNote w).val

/-- The exact ordinal syntax and comparator on all colored words. -/
theorem wordNote_cmp {w z : Word} (A : Allowed w) (B : Allowed z) {a b : O}
    (R : HasRankRaw (tape w) a) (S : HasRankRaw (tape z) b) :
    (NONote.cmp (wordNote w) (wordNote z)).Compares a b := by
  rw [←hasRankRaw_unique (wordNote_exact A) R,←hasRankRaw_unique (wordNote_exact B) S]
  have H:=NONote.cmp_compares (wordNote w) (wordNote z)
  cases E : NONote.cmp (wordNote w) (wordNote z) <;> rw [E] at H
  · exact H
  · exact congrArg NONote.repr H
  · exact H

def rawNote (P : Pat) : NONote := wordNote (colorWord P)

theorem rawNote_exact {P : Pat} (V : LogicUnity.CrossRepo.RawBLPWellFormed.Valid P) (C : Clear P) : HasRankRaw P (rawNote P).repr :=
  (color_rank_iff V C _).mpr ((rank_iff (colorWord_allowed V)).mp (wordNote_exact (colorWord_allowed V)))

theorem rawNote_cmp {P Q : Pat} (V : LogicUnity.CrossRepo.RawBLPWellFormed.Valid P) (W : LogicUnity.CrossRepo.RawBLPWellFormed.Valid Q)
    (C : Clear P) (D : Clear Q) {a b : O} (R : HasRankRaw P a) (S : HasRankRaw Q b) :
    (NONote.cmp (rawNote P) (rawNote Q)).Compares a b := by
  rw [←hasRankRaw_unique (rawNote_exact V C) R,←hasRankRaw_unique (rawNote_exact W D) S]
  have H:=NONote.cmp_compares (rawNote P) (rawNote Q)
  cases E : NONote.cmp (rawNote P) (rawNote Q) <;> rw [E] at H
  · exact H
  · exact congrArg NONote.repr H
  · exact H

theorem clear_below_epsilon {P : Pat} (V : LogicUnity.CrossRepo.RawBLPWellFormed.Valid P) (C : Clear P)
    {a : O} (R : HasRankRaw P a) : a<ε₀ := by
  rw [←hasRankRaw_unique (rawNote_exact V C) R]
  exact wordNote_lt_epsilon _

#print axioms script_rank
#print axioms rawNote_exact
#print axioms rawNote_cmp
#print axioms clear_below_epsilon
end LogicUnity.CrossRepo.DotCrossRootJunkWord
