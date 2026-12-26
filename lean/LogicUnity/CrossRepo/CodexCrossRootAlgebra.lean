import LogicUnity.CrossRepo.CodexCrossRootObstruction

/-!
# CROSS-ROOT. A computable algebra of weak blocks

Here there is no earlier-tape subroutine. Start with a uniform search
that reads names on a seed class and gives only correct weak blocks on
every input. The constructors below preserve this property, including
when the seed has deletion in its cone.
-/
namespace LogicUnity.CrossRepo.CodexCrossRoot

open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawFrozenSuffixCopy RawIsolatedProduct RawReplicaSweep RawStableCopy RawAffineTransient
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure BOLiteralRankAlternatives BOGainSeriesValue
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open RoadCrossRoot.Calc RoadCrossRoot.Walk RoadCrossRoot.Calc.Gen
open RoadCrossRoot.Open RoadCrossRoot.More RoadCrossRoot.Comp
open RoadCrossRoot.NOrdE (ix ix_lt end_ix)
open RoadCrossRoot.Joint (Prime)
open RoadCrossRoot.Compose (advance_step)
open RoadCrossRoot.Plain.PlainArith (sum_program ord3 ord3_computable)
open StandIns
open RawMacroLeaves (Ranked)
open BOGainMultiplication (stub)
open Nat.Partrec (Code)
open scoped Ordinal

set_option synthInstance.maxSize 2000
set_option maxRecDepth 4000
set_option maxHeartbeats 900000
private abbrev O := Ordinal.{0}
local notation "εF" => (fun a : O => ε_ a)
local notation "Nm" => denotesE epsStep
variable {P Q U V W D Z : Pat} {x y z a b d : O} {k m n p : ℕ} {T : ℕ → Pat}
    {F : O → O} {i j : CutAddr} {c : Code}

namespace WeakWords

open RoadCrossRoot.NOrdE (SC Tools SL OS OkL Ob hd hd_computable nmL nmL_computable
  ok_none ok_one ok_two mk putR appH capR capR_computable lapR lapR_computable one_mem two_mem)
open RoadCrossRoot.CtoA (eq_of eq_self beq_comp low)
open RoadCrossRoot.NOrdE (clN clN_computable clN_spec nx lx nx_computable lx_computable
  evN evN_spec evN_computable SN ok_cl lim_congr Lim_congr cap_law lap_law omega_run)
variable {b : Tools} {l m' : List SC}

variable {K : Pat → Prop} {R S : Pat} {o : Ob} {ps : List Ob}

/-- A verified weak block and its name. -/
def Named (U : Pat) (i : CutAddr) : Prop := ∃ x, Weak U x ∧ Nm i x

theorem re_blkG : REPred Tail.BlkG := by
  obtain ⟨p,c,s,t⟩ := Tail.stand_in
  refine (run_partrec c).dom_re.of_eq fun P => ?_
  constructor
  · intro d
    obtain ⟨V,m⟩ := Part.dom_iff_mem.mp d
    obtain ⟨k,e⟩ := Nat.rfindOpt_spec m
    exact ⟨V,s k P V e⟩
  intro b
  obtain ⟨V,m,_⟩ := run_spec (p:=p) (a:=P) (t P b)
  exact Part.dom_iff_mem.mpr ⟨_,m⟩

theorem right_G : Right Named Tail.BlkG := by
  obtain ⟨f,c,n⟩ := namesG
  have s : Computable fun U : Pat => stem++U := by comp
  refine right_of_re re_blkG (c.comp s) ?_
  intro U h
  obtain ⟨x,b,l⟩ := h.low
  obtain ⟨i,m,d⟩ := n (stem++U) x h.ordG b.valid b.rank l
  exact ⟨i,m,x,b,d⟩

def WordN (R : Pat) (l : List SC) : Prop :=
  ∃ T F v, Tail.WL 5 T F ∧ T 5 = R ∧ SL l v ∧ OkL v ∧
    ∀ x, ω ≤ x → F x = RoadCrossRoot.NOrdE.run v x

def Sound (a : Ob) (l : List SC) : Prop :=
  (a.1 = true ∧ Named a.2 (hd l)) ∨ (a.1 = false ∧ WordN a.2 l)

theorem Sound.bl (h : Sound (true,U) l) : Named U (hd l) :=
  h.elim (fun h => h.2) fun h => by cases h.1
theorem Sound.wo (h : Sound (false,U) l) : WordN U l :=
  h.elim (fun h => by cases h.1) fun h => h.2

theorem right_seed (h : Right Named K) :
    Right Sound fun a : Ob => a.1 = true ∧ K a.2 := by
  obtain ⟨p,cp,s,t⟩ := h
  refine ⟨fun k a => cond a.1 ((p k a.2).map nmL) none,Computable.cond (Computable.fst.comp .snd)
    (Computable.option_map (cp.comp .fst (Computable.snd.comp .snd)) (nmL_computable.comp .snd).to₂)
    (Computable.const none),fun k a l e => ?_,fun a k => ?_⟩
  · obtain ⟨a,U⟩ := a
    cases a with
    | false => cases e
    | true =>
      obtain ⟨i,e',rfl⟩ := Option.map_eq_some_iff.mp (show (p k U).map nmL = some l from e)
      exact .inl ⟨rfl,s _ _ _ e'⟩
  obtain ⟨a,U⟩ := a
  obtain ⟨rfl,k⟩ := k
  obtain ⟨n,e⟩ := t U k
  exact ⟨n,by simpa using e⟩

theorem empty_test (w : Weak V y) (d : Nm i y) (h : Nm j 1) :
    (ord3 (i,j) == 1) = decide (V = []) := by
  by_cases e : V = []
  · subst V
    have q := hasRankRaw_unique w.rank StandIns.stem_rank
    subst y; simp [eq_self d h]
  have r : ord3 (i,j) ≠ 1 := fun a =>
    (one_lt_omega0.trans_le (weak_omega w (List.length_pos_iff.mpr e))).ne (eq_of a d h).symm
  simp [e,r]

def Join (k : ℕ) (o : Ob) (ps : List Ob) : Prop :=
  ∃ p p', ps = [p,p'] ∧ (p.1 && p'.1 && decide (fits k p.2 p'.2)) = true ∧
    o = (true,assembly k p.2 p'.2)

theorem op_join (k : ℕ) : OpOk Sound (Join k) := by
  obtain ⟨f,c,d⟩ := result_program
  obtain ⟨b,t⟩ := RoadCrossRoot.NOrdE.tools namesC jumpP
  have a : Computable fun p : Ob × Ob =>
      p.1.1 && p.2.1 && decide (fits k p.1.2 p.2.2) := by comp
  have h : Computable fun p : Ob × Ob => (true,assembly k p.1.2 p.2.2) := by comp
  have z : Computable fun p : List SC × List SC =>
      (ord3 (hd p.2,b.one) == 1) :=
    beq_comp (ord3_computable.comp ((hd_computable.comp .snd).pair (.const _))) 1
  have m : Computable fun p : List SC × List SC =>
      (k,(ord3 (hd p.2,b.one) == 1),hd p.1,hd p.2) :=
    (Computable.const k).pair (z.pair ((hd_computable.comp .fst).pair (hd_computable.comp .snd)))
  refine ok_two (b0:=[]) (g:=fun p => nmL (f (k,(ord3 (hd p.2,b.one) == 1),hd p.1,hd p.2)))
    a h (nmL_computable.comp (c.comp m)) ?_
  rintro ⟨p,U⟩ ⟨q,V⟩ l r s u v
  simp only [Bool.and_eq_true,decide_eq_true_eq] at s
  obtain ⟨⟨rfl,rfl⟩,s⟩ := s
  obtain ⟨x,w,e⟩ := u.bl
  obtain ⟨y,w',e'⟩ := v.bl
  refine .inl ⟨rfl,_,assembly_rank w s.2.1 s.1 w',?_⟩
  change Nm (f (k,ord3 (hd r,b.one) == 1,hd l,hd r)) _
  rw [empty_test w' e' t.hone]
  exact d _ _ _ _ _ _ _ s w w' e e'

end WeakWords
end LogicUnity.CrossRepo.CodexCrossRoot
