import LogicUnity.CrossRepo.CodexCrossRootWordCode

/-!
# CROSS-ROOT. Reading arbitrary coefficients in the earlier-tape order

An entire nested word can be read at any nonempty prefix. Its coefficient
names are supplied by a single program on earlier tapes. The rank of a
coefficient may agree with the final rank.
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

namespace Words
open RoadCrossRoot.Compose.Tm (unlayer lay_parts)
open Back (Pre)
open RoadCrossRoot.NOrdE (SC Tools SL OS OkL)
open OutsideFour (cat cap lap lim Lim sp)
variable {A B J X Y : Pat} {r s t : List (ℕ × Pat)} {g h : ℕ}

open RoadCrossRoot.NOrdE (clN clN_computable clN_spec nx lx nx_computable lx_computable
  evN evN_spec evN_computable SN ok_cl lim_congr Lim_congr cap_law lap_law omega_run)
variable {b : Tools} {l m' : List SC}

def Brief (b : Tools) (c : Code) (g : ℕ) (V : Pat) (s : Script) : Prop :=
  ∃ T F l v, Tail.WL 5 T F ∧ T g = V ∧ Says b c s l ∧ SL l v ∧ OkL v ∧
    ∀ x, ω ≤ x → F x = RoadCrossRoot.NOrdE.run v x

theorem Brief.self (g : ℕ) : Brief b c g [stub g] [(0,[])] :=
  ⟨_,_,_,[.self],Tail.WL.stub,rfl,Says.self b c,.cons rfl .nil,
    fun s m => by rw [List.mem_singleton.mp m]; trivial,fun _ _ => rfl⟩

theorem Brief.coef (g : ℕ) (h : p ≤ 1) (v : Weak V y) (l : V ≠ [])
    (e : i ∈ runCode c (stem++V)) (n : Nm i y) :
    Brief b c g (relabel p (g-4) V) [(p+1,V)] := by
  have pos := List.length_pos_iff.mpr l
  have o := one_lt_omega0.trans_le (weak_omega v pos)
  rcases (show p=0 ∨ p=1 by omega) with rfl|rfl
  · exact ⟨_,_,_,[.mul y],Tail.WL.mul v pos,rfl,Says.coef h e,.cons ⟨rfl,n⟩ .nil,
      fun s m => by rw [List.mem_singleton.mp m]; exact o.le,fun _ _ => rfl⟩
  exact ⟨_,_,_,[.pow y],Tail.WL.pow v pos,rfl,Says.coef h e,.cons ⟨rfl,n⟩ .nil,
    fun s m => by rw [List.mem_singleton.mp m]; exact o,fun _ _ => rfl⟩

theorem Brief.cat (a : Brief b c g U r) (d : Brief b c (g+U.length) V s) :
    Brief b c g (U++V) (merge r s) := by
  obtain ⟨T,F,l,v,t,rfl,o,k,u,e⟩ := a
  obtain ⟨S,G,m,w,t',rfl,o',k',u',e'⟩ := d
  refine ⟨_,_,_,v++w,t.cat t',rfl,o.merge o',List.rel_append k k',
    fun s a => (List.mem_append.mp a).elim (u s) (u' s),fun x h => ?_⟩
  change G (F x) = _
  rw [e x h,e' _ (omega_run u h)]
  unfold RoadCrossRoot.NOrdE.run; rw [List.foldl_append]

theorem Brief.cap (a : Brief b c g V r) (t : b.Good) :
    Brief b c g (capAt g V) (shut 4 r) := by
  obtain ⟨T,F,l,v,w,rfl,o,k,u,e⟩ := a
  exact ⟨_,_,_,_,w.cap,rfl,o.cap,clN_spec t t.hom nx k,ok_cl u omega0_ne_zero _,
    fun x h => (lim_congr e (fun _ l => omega_run u l) h).trans (cap_law u h)⟩

theorem Brief.lap (a : Brief b c g V r) (t : b.Good) :
    Brief b c g (lapAt g V) (shut 5 r) := by
  obtain ⟨T,F,l,v,w,rfl,o,k,u,e⟩ := a
  exact ⟨_,_,_,_,w.lap,rfl,o.lap,clN_spec t t.hoo lx k,ok_cl u (opow_pos _ omega0_pos).ne' _,
    fun x h => (Lim_congr e (fun _ l => omega_run u l) h).trans (lap_law u h)⟩

theorem earlier_trans (a : Before P x Q y) (b : Before Q y Z z) : Before P x Z z := by
  rcases a with l|⟨rfl,l⟩
  · exact .inl (b.le.trans_lt l)
  rcases b with r|⟨rfl,r⟩
  · exact .inl r
  refine .inr ⟨rfl,?_⟩
  rcases l with l|⟨e,l⟩ <;> rcases r with r|⟨f,r⟩
  · exact .inl (r.trans l)
  · exact .inl (f.trans_lt l)
  · exact .inl (r.trans_eq e)
  exact .inr ⟨f.trans e,r.trans l⟩

theorem earlier_pre (u : Weak (U++V) x) (d : Earlier c (stem++(U++V)) x) (l : V ≠ []) :
    ∃ y, Weak U y ∧ Earlier c (stem++U) y ∧ ∃ i ∈ runCode c (stem++U), Nm i y := by
  obtain ⟨y,w,_⟩ := weak_prefix u
  have b := before_below u.rank (pre_prefix (weak_pre u) ⟨_,u.rank⟩ l) w.rank
  exact ⟨y,w,fun Q z v r t => d _ _ v r (earlier_trans b t),d _ _ w.valid w.rank b⟩

theorem ReadsW.brief (t : b.Good) (h : ReadsW g V r) (a : A ≠ []) (q : g = slot A)
    (u : Weak (A++V) x) (d : Earlier c (stem++(A++V)) x) : Brief b c g V r := by
  induction h generalizing A x with
  | self => exact .self _
  | @coef g p hp V v l =>
    subst g
    have e : A++relabel p (slot A-4) V = assembly p A V := by
      simp only [assembly,pivot,front,if_neg (show p≠2 by omega),if_neg (show p≠3 by omega),
        layer,slot_eq]
      congr 2; omega
    rw [e] at u d
    have s : SplitAt (stem++assembly p A V) p A V :=
      ⟨rfl,⟨by omega,a,.inl l⟩,weak_pre u,v⟩
    obtain ⟨_,y,_,w,_,_,b⟩ := split_parts s u.rank
    obtain ⟨i,h,n⟩ := d _ _ w.valid w.rank b
    exact .coef _ hp w l h n
  | @cat g V W r s v w j k =>
    rw [←List.append_assoc A] at u d
    obtain ⟨y,b,e,_⟩ := earlier_pre u d (List.length_pos_iff.mp w.pos)
    have f : A++V ≠ [] := by simp [a]
    exact (j a q b e).cat (k f (by rw [slot_add,q]) u d)
  | @cap g V r v ih =>
    rw [capAt,←List.append_assoc A] at u d
    obtain ⟨y,b,e,_⟩ := earlier_pre u d (by simp)
    exact (ih a q b e).cap t
  | @lap g V r v ih =>
    rw [lapAt,←List.append_assoc A] at u d
    obtain ⟨y,b,e,_⟩ := earlier_pre u d (by simp)
    rw [capAt,←List.append_assoc A] at b e
    obtain ⟨z,f,j,_⟩ := earlier_pre b e (by simp)
    exact (ih a q f j).lap t

end Words
end LogicUnity.CrossRepo.CodexCrossRoot
