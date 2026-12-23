import LogicUnity.CrossRepo.RoadCrossRootWqoAns
/-!
# CROSS-ROOT: one level of the test for the recursive class

`rowN g D C j`: the description of the row with the canonical word `C` over a base with the description `D`; it reads `C` only and uses
`g` for the parts and the letters. `rowN_tree`, `rowN_of`: it is right for right tests, and finds every described row for exact tests.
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
variable {U V X Y Z T : Pat} {D E : Desc} {i j n m x : ℕ} {c d : Cnf} {u v w : Expr} {k k' : SKey} {f h : NONote}
variable {g : Rdr}

namespace Co

/-- The words that end `C`, with their slots: `C`, and what stands after its first pieces. -/
def sfx : Co → ℕ → List (ℕ × Co)
  | .cat a b, j => (j,.cat a b)::b.sfx (j+(a.den j).length)
  | p, j => [(j,p)]

theorem sfx_head (C : Co) (j : ℕ) : (j,C) ∈ C.sfx j := by cases C <;> exact List.mem_cons_self

theorem sfx_catN : ∀ (A C : Co) {j : ℕ}, (j+(A.den j).length,C) ∈ (catN A C).sfx j
  | .cat a b, C, j => by
    rw [catN,sfx,den,List.length_append,← Nat.add_assoc]
    exact List.mem_cons_of_mem _ (sfx_catN b C)
  | .st _, C, j => List.mem_cons_of_mem _ (sfx_head C _)
  | .ov _ _, C, j => List.mem_cons_of_mem _ (sfx_head C _)
  | .mk _ _ _, C, j => List.mem_cons_of_mem _ (sfx_head C _)

/-- A word in the list has the last rows. -/
theorem sfx_den : ∀ (C : Co) {j q : ℕ} {B : Co}, C.Ok j → (q,B) ∈ C.sfx j → B.Ok q ∧ j ≤ q ∧ (C.den j).drop (q-j) = B.den q
  | .cat a b, j, q, B, o, m => by
    rcases List.mem_cons.mp m with m|m
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj m; exact ⟨o,le_rfl,by rw [Nat.sub_self]; rfl⟩
    · obtain ⟨x,y,z⟩ := sfx_den b o.2 m
      refine ⟨x,by omega,?_⟩
      rw [den,← z,show q-j = (a.den j).length+(q-(j+(a.den j).length)) by omega,← List.drop_drop,List.drop_left]
  | .st _, j, q, B, o, m => by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m); exact ⟨o,le_rfl,by rw [Nat.sub_self]; rfl⟩
  | .ov _ _, j, q, B, o, m => by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m); exact ⟨o,le_rfl,by rw [Nat.sub_self]; rfl⟩
  | .mk _ _ _, j, q, B, o, m => by
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (List.mem_singleton.mp m); exact ⟨o,le_rfl,by rw [Nat.sub_self]; rfl⟩

/-- A good canonical word with the last rows is in the list. -/
theorem sfx_of {C B : Co} {A : Pat} (hj : 4 < j) (o : C.Ok j) (cc : C.canon = C) (o' : B.Ok (j+A.length)) (cb : B.canon = B)
    (e : C.den j = A ++ B.den (j+A.length)) : (j+A.length,B) ∈ C.sfx j := by
  by_cases h : A = []
  · subst h
    have := (den_canon hj o o').mp (by simpa using e)
    rw [cc,cb] at this
    subst this; exact sfx_head C j
  · obtain ⟨u,ou,du,r⟩ := suffix_word hj o h o' e
    have q := r.canon
    rw [cc,canon,cb] at q
    rw [q,← du,← (ok_canon hj ou).2]; exact sfx_catN _ _

theorem last_step (hg : SndR g) : ∀ (C : Co) {j : ℕ} {k : SKey}, 4 < j → lastK (keyG g) C j = some k → ∃ s : Sp, s.key = some k
  | .st T, j, k, hj, h => top_step hg (.st T) hj h
  | .cat a b, j, k, hj, h => last_step hg b (by omega) h
  | .ov a _, j, k, hj, h => top_step hg a hj h
  | .mk a _ _, j, k, hj, h => top_step hg a hj h

/-- The parts and letters are expressions of trees. -/
theorem prt_tree (hg : SndR g) : ∀ (C : Co) {j : ℕ}, 4 < j → ∀ x ∈ prt (keyG g) (letG g) C j, ∃ X : Tr, X.desc.bind asExpr = some x
  | .st T, j, hj, x, m => by
    rw [prt] at m
    cases h : keyG g j T with
    | none => rw [h] at m; exact absurd m List.not_mem_nil
    | some k =>
      rw [h] at m
      obtain ⟨s,sk,_⟩ := keyG_some hg hj h
      obtain ⟨X,_,q⟩ := key_parts sk x m
      exact ⟨X,q⟩
  | .cat a b, j, hj, x, m => by
    rw [prt] at m
    exact (List.mem_append.mp m).elim (a.prt_tree hg hj x) (b.prt_tree hg (by omega) x)
  | .mk a _ _, j, hj, x, m => by rw [prt] at m; exact a.prt_tree hg hj x m
  | .ov a X, j, hj, x, m => by
    rw [prt] at m
    rcases List.mem_append.mp m with m|m
    · exact a.prt_tree hg hj x m
    split at m
    · exact absurd m List.not_mem_nil
    cases h : (letG g).dig X with
    | none => rw [h] at m; exact absurd m List.not_mem_nil
    | some d =>
      rw [h] at m
      rcases letG_some hg h with q|⟨X,w,hw,⟨_,rfl⟩|⟨Y,_,q⟩⟩
      · rw [dx_digit (clM_digit hg.1 q).2.2] at m; exact absurd m List.not_mem_nil
      · rw [List.mem_singleton.mp m]; exact ⟨X,hw⟩
      · rw [dx_digit (clM_digit hg.1 q).2.2] at m; rw [List.mem_singleton.mp m]; exact ⟨X,hw⟩

end Co

/-! ## A row over a described base -/

/-- The test for one word `C` at the slot `j` over a base with the description `D`: the base itself, or a larger letter of `C`. -/
def rowN (g : Rdr) (D : Desc) (C : Co) (j : ℕ) : Option Desc := (Co.lastK (keyG g) C j).bind fun k =>
  ((Co.am (keyG g) (letG g) D C j k).bind (finS .opn k D)).orElse fun _ =>
    if Co.shC (letG g) C j = true then (Co.prt (keyG g) (letG g) C j).findSome? fun x =>
      if (cmpG D (pureD x) != .gt) = true then (Co.am (keyG g) (letG g) (pureD x) C j k).bind (finS .opn k (pureD x)) else none
    else none

theorem findSome_of {α β : Type} {l : List α} {f : α → Option β} {a : α} (m : a ∈ l) (h : (f a).isSome = true) :
    (l.findSome? f).isSome = true := by
  rw [List.findSome?_isSome_iff]; exact ⟨a,m,h⟩

theorem rowN_tree (hg : SndR g) {W : Tr} {C : Co} (hW : W.desc = some D) (h : rowN g D C (slot W.rows) = some E) :
    ∃ s : Tr, s.rows = W.rows ++ C.den (slot W.rows) ∧ s.desc = some E := by
  have r := W.reads hW
  have hj : 4 < slot W.rows := slot_gt r.len
  obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,sk⟩ := Co.last_step hg C hj hk
  rcases orElse_split h with h|h
  · obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨e,P⟩ := Co.am_word hg r.ok C hj ⟨s,sk⟩ hc
    refine ⟨.row .opn W s e,by rw [Tr.rows,opRows,P.den],?_⟩
    rw [Tr.desc,hW,Option.bind_some,sk,Option.bind_some,P.inc,Option.bind_some,if_neg (by rw [P.fin hk]; simp)]
    exact h
  · split at h
    swap
    · cases h
    next sh =>
    obtain ⟨x,hx,h⟩ := List.exists_of_findSome?_eq_some h
    split at h
    swap
    · cases h
    next cm =>
    obtain ⟨c,hc,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨X0,ax⟩ := Co.prt_tree hg C hj x hx
    obtain ⟨F,hF,ax'⟩ := Option.bind_eq_some_iff.mp ax
    obtain rfl := asExpr_some ax'
    obtain ⟨e,P⟩ := Co.am_word hg (X0.reads hF).ok C hj ⟨s,sk⟩ hc
    obtain ⟨X,hX,ax⟩ := P.has x hx
    refine ⟨.big .opn W X s e,by rw [Tr.rows,opRows,P.den],?_⟩
    rw [Tr.desc,hW,Option.bind_some,ax,Option.bind_some,sk,Option.bind_some,P.inc,Option.bind_some,
      if_pos ⟨.inr ⟨P.shut sh,P.fin hk⟩,hX,cm⟩]
    exact h

/-- The amount of a closed or inner row as an open row over a closed word. -/
theorem open_word (g1 : KGoodS k) {s : Sp} (sk : s.key = some k) {o : Op} {a : Wd} (h : a.inc D k = some c) (e : finS o k D c = some E)
    (hf : o = .opn → a.fin k = true) : ∃ (b : Wd) (d : Cnf), b.inc D k = some d ∧ b.fin k = true ∧ finS .opn k D d = some E ∧
      (∀ j, b.den j = (opW o a).den j) ∧ (∀ X, b.has X = a.has X) ∧ (o ≠ .opn ∨ a.shut = true → b.shut = true) := by
  have ne : ¬ c.isEmpty = true := fun q => by unfold finS at e; rw [if_pos q] at e; cases e
  have fn : ∀ {f : NONote}, 0 < f → (cnfMulPow c f).isEmpty ≠ true := fun hf => by
    obtain ⟨_,_,_,_,_,b,_⟩ := mul_shape hf (c:=c) (fun q => ne (by rw [q]; rfl)); rw [b]; simp
  cases o with
  | opn => exact ⟨a,c,h,hf rfl,e,fun _ => rfl,fun _ => rfl,fun q => q.resolve_left (fun q => q rfl)⟩
  | cls =>
    refine ⟨.cap s a,_,by rw [Wd.inc,sk,Option.bind_some,h,Option.bind_some,if_neg ne]; exact absorbS_same g1,
      by rw [Wd.fin,key_fin sk,sameS_refl g1],?_,fun j => by rw [opW,Wd.den,Wd.den],fun X => by rw [Wd.has],fun _ => rfl⟩
    unfold finS at e ⊢; rw [if_neg ne] at e
    rw [if_neg (fn nOne_pos)]
    cases k with
    | none => dsimp only at e ⊢; rw [opAmt_mul nOne_pos]; exact e
    | some k => dsimp only at e ⊢; rw [finish,opAmt_mul nOne_pos]; exact e
  | inn =>
    refine ⟨.inn s a,_,by rw [Wd.inc,sk,Option.bind_some,h,Option.bind_some,if_neg ne]; exact absorbS_same g1,
      by rw [Wd.fin,key_fin sk,sameS_refl g1],?_,fun j => by rw [opW,Wd.den,Wd.den],fun X => by rw [Wd.has],fun _ => rfl⟩
    unfold finS at e ⊢; rw [if_neg ne] at e
    rw [if_neg (fn omega_pos_note)]
    cases k with
    | none => dsimp only at e ⊢; rw [opAmt_mul omega_pos_note]; exact e
    | some k => dsimp only at e ⊢; rw [finish,opAmt_mul omega_pos_note]; exact e

/-- **A described row is found** at the word over its base. -/
theorem rowN_of (hg : ExaR g) {W : Tr} {o : Op} {a : Wd} {s : Sp} {D0 : Desc} (hW : W.desc = some D) (r : Reads V D0) (sk : s.key = some k)
    (h : a.inc D0 k = some c) (e : finS o k D0 c = some E) (hf : o = .opn → a.fin k = true)
    (hD : D0 = D ∨ ∃ (X : Tr) (x : Expr), D0 = pureD x ∧ X.desc.bind asExpr = some x ∧ a.has X.rows = true ∧
      (cmpG D (pureD x) != .gt) = true ∧ (o ≠ .opn ∨ a.shut = true)) :
    ∃ C, C.Ok (slot W.rows) ∧ C.canon = C ∧ C.den (slot W.rows) = (opW o a).den (slot W.rows) ∧
      (rowN g D C (slot W.rows)).isSome = true := by
  have hj : 4 < slot W.rows := slot_gt (W.reads hW).len
  obtain ⟨b,d,hb,fb,eb,db,hs,sh⟩ := open_word (s.jumps sk).1 sk h e hf
  obtain ⟨C,P,dC⟩ := Co.find hg r hj ⟨s,sk⟩ hb
  refine ⟨C,P.ok,P.can,by rw [dC,db],?_⟩
  rw [rowN,P.fin (by rw [red_fin]; exact fb),Option.bind_some]
  rcases hD with rfl|⟨X,x,rfl,hx,hX,cm,q⟩
  · exact isSome_orElse' (by rw [P.am,Option.bind_some,eb]; rfl)
  · refine isSome_orElse ?_
    rw [if_pos (P.shut (red_shut true b (sh q)))]
    refine findSome_of (P.has X.rows x (by rw [red_has,hs]; exact hX) (exp_of hg hx)) ?_
    rw [if_pos cm,P.am,Option.bind_some,eb]; rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
