import LogicUnity.CrossRepo.RoadCrossRootGenExact

/-!
# CROSS-ROOT: exactly which closings have a described rank

`describable_iff`: a closing or interior row over a described base of rank at least `C`, in the
inscribed step of stage `i` with ANY blocks as position and coefficient and with a word whose
sum is fine at stage `i`, has the rank of a description if and only if the position and the
coefficient have the ranks of expressions that are fine at stage `i`.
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
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
variable {a b s x r : O} {i j k n : ℕ} {u v w : Expr} {c d : Cnf} {f : NONote} {o : Op}
variable {D E : Desc} {U P Q : Pat}

theorem fineSumB_of (h : Digs (Fine i) c) : fineSumB i c = true := by
  refine List.all_eq_true.mpr fun d m => ?_
  rcases d with ⟨_|w,e⟩
  · rfl
  · have f := h _ _ m w rfl
    change fineB i w = true
    cases w with
    | seed => rfl
    | move j u v s => exact decide_eq_true f.1

/-- **Expression parts give a described rank**, for any blocks of these ranks. -/
theorem describable_of_parts (rU : Reads U D) (gu : GoodE u) (gv : GoodE v) (fu : Fine i u)
    (fv : Fine i v) (hP : Block P (u.val εF)) (hQ : Block Q (v.val εF)) {e : Wrd}
    (he : e.inc = some c) (fc : Digs (Fine i) c) (ho : o ≠ .opn) :
    ∃ E, Reads (opRows o U (e.den (inscribe (atBlock P) Q (lifted epsStep i)) (slot U))) E := by
  obtain ⟨gc,pc,sp⟩ := Wrd.spec e he
  obtain ⟨d,hd⟩ : ∃ d, opAmt o c = some d := by
    cases o with
    | opn => exact absurd rfl ho
    | cls => exact ⟨_,rfl⟩
    | inn => exact ⟨_,rfl⟩
  obtain ⟨gd,pd,nd,vd⟩ := opAmt_spec hd gc pc
  have fd : Digs (Fine i) d := by
    obtain ⟨t,ht,rfl⟩ := amount_op ho hd
    rcases c with _|⟨⟨q,f⟩,l⟩
    · exact fc
    · rw [show cnfMulPow ((q,f)::l) t = [(q,f+t)] from if_pos ht]
      intro q' f' m w ow
      obtain ⟨rfl,_⟩ := Prod.mk.inj (List.mem_singleton.mp m)
      exact fc _ f List.mem_cons_self w ow
  have j := linked_level hP hQ (support epsilon_jump i)
  obtain ⟨hr,ok⟩ := head_rankS gu gv fu fv rU.ok gd fd pd nd
  refine ⟨_,?_,ok,opRows_len _ _ _ rU.len⟩
  have b := jump_op j rU.block D.rank_eps rU.len o
    (S:=e.den (inscribe (atBlock P) Q (lifted epsStep i))) sp pc (vd ▸ omega_le_sum pd nd)
  rw [← hr,vd]
  exact b

/-- **The exact condition.** -/
theorem describable_iff (rU : Reads U D) (rC : coreBound ≤ D.rank) (hP : Block P a)
    (hQ : Block Q b) {e : Wrd} (he : e.inc = some c) (fc : Digs (Fine i) c) (ho : o ≠ .opn) :
    (∃ E, Reads (opRows o U (e.den (inscribe (atBlock P) Q (lifted epsStep i)) (slot U))) E) ↔
      ∃ u v, GoodE u ∧ GoodE v ∧ Fine i u ∧ Fine i v ∧ u.val εF = a ∧ v.val εF = b := by
  constructor
  · rintro ⟨E,h⟩
    exact parts_of_describable rU rC hP hQ he ho h
  · rintro ⟨u,v,gu,gv,fu,fv,rfl,rfl⟩
    exact describable_of_parts rU gu gv fu fv hP hQ he fc ho

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
