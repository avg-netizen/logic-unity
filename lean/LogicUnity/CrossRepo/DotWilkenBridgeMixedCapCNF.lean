import Mathlib.SetTheory.Ordinal.CantorNormalForm
import LogicUnity.CrossRepo.DotWilkenBridgeMixedCapExact

namespace LogicUnity.CrossRepo.DotWilkenBridgeMixedCapCNF
open Ordinal Order OriginalProblems.Patterns Wilken2021 Proofs.N27 Proofs.N61
open scoped Ordinal Classical
open DotAnswerCoreWall (O A)
open DotWilkenHeight RnKappaRecursion RnCarlsonRecurrence RnCarlsonRow2Recurrence
open DotWilkenBridgeMixedCapGeometry DotWilkenBridgeMixedCapWord DotWilkenBridgeMixedCapPacket DotWilkenBridgeMixedCapExact
open DotWilkenBridgeRankedCapPressure
open AnswerCoreFirstChainThreshold
open private canonical_positive_seed_rank from LogicUnity.CrossRepo.DotWilkenBridgeRestartResidualSeed
noncomputable section
set_option maxHeartbeats 4500000

def coeffNat (c : O) : ℕ := if h : c<ω then Classical.choose (lt_omega0.1 h) else 0

theorem cast_coeffNat {c : O} (C : c<ω) : (coeffNat c : O)=c := by
  unfold coeffNat
  rw [dif_pos C]
  exact (Classical.choose_spec (lt_omega0.1 C)).symm

def expand : List (O×O)→List O
  | []=>[]
  | (e,c)::w => List.replicate (coeffNat c) e++expand w

def expValue : List O→O
  | [] => 0
  | u::w => (ω:O)^u+expValue w

theorem exp_value_append (l r : List O) : expValue (l++r)=expValue l+expValue r := by
  induction l with
  | nil => exact (zero_add _).symm
  | cons u w IH => simp only [List.cons_append,expValue,IH,add_assoc]

theorem exp_value_replicate (n : ℕ) (e : O) : expValue (List.replicate n e)=(ω:O)^e*n := by
  induction n with
  | zero => simp [expValue]
  | succ n IH =>
    rw [List.replicate_succ,expValue,IH,Nat.cast_succ,←show (1:O)+n=(n:O)+1 by exact_mod_cast Nat.one_add n,mul_add,mul_one]

theorem exp_value_expand (l : List (O×O)) (B : ∀ p∈l,p.2<ω) :
    expValue (expand l)=l.foldr (fun p r=>(ω:O)^p.1*p.2+r) 0 := by
  induction l with
  | nil => rfl
  | cons u l IH =>
    obtain ⟨a,b⟩ := u
    rw [expand,exp_value_append,exp_value_replicate,cast_coeffNat (B _ (List.mem_cons_self)),
      IH (fun p P => B p (List.mem_cons_of_mem _ P))]
    rfl

theorem exp_expand_mem {l : List (O×O)} {e : O} (E : e∈expand l) :
    ∃ p∈l,p.1=e := by
  induction l with
  | nil => cases E
  | cons u l IH =>
    obtain ⟨a,b⟩ := u
    rcases List.mem_append.1 E with L|L
    · exact ⟨(a,b),List.mem_cons_self,(List.eq_of_mem_replicate L).symm⟩
    · obtain ⟨p,P,F⟩ := IH L
      exact ⟨p,List.mem_cons_of_mem _ P,F⟩

theorem expanded_desc (l : List (O×O)) (D : l.Pairwise (fun u v=>v.1≤u.1)) :
    (expand l).Pairwise (fun u v=>v≤u) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons u l IH =>
    obtain ⟨e,c⟩ := u
    obtain ⟨LE,Desc⟩ := List.pairwise_cons.1 D
    rw [expand,List.pairwise_append]
    refine ⟨?_,IH Desc,?_⟩
    · generalize coeffNat c=n
      induction n with
      | zero => exact List.Pairwise.nil
      | succ n IH =>
        rw [List.replicate_succ,List.pairwise_cons]
        exact ⟨fun u U => (List.eq_of_mem_replicate U).le,IH⟩
    · intro u U v V
      obtain ⟨p,P,PE⟩ := exp_expand_mem V
      rw [←PE,List.eq_of_mem_replicate U]
      exact LE p P

theorem canon_expWord (δ : O) :
    ∃ l : List O,l.Pairwise (fun u v=>v≤u) ∧ expValue l=δ := by
  let l := CNF ω δ
  have S : (l.map Prod.fst).Pairwise (·>·) := (CNF.sortedGT ω δ).pairwise
  have D : l.Pairwise (fun u v=>v.1≤u.1) :=
    (List.pairwise_map.1 S).imp (fun H=>H.le)
  exact ⟨expand l,expanded_desc l D,(exp_value_expand l (fun p P=>CNF.snd_lt one_lt_omega0 P)).trans
    (CNF.foldr ω δ)⟩

theorem all_zero_exp_value_lt_omega {l : List O} (Z : ∀ e∈l,e=0) :
    expValue l<ω := by
  induction l with
  | nil => exact omega0_pos
  | cons t l IH =>
    have F := IH (fun e E=>Z e (List.mem_cons_of_mem _ E))
    rw [expValue,Z t List.mem_cons_self,opow_zero]
    exact isPrincipal_add_omega0 one_lt_omega0 F

theorem exp_word_head_positive {e : O} {l : List O} (D : (e::l).Pairwise (fun u v=>v≤u))
    (W : ω≤expValue (e::l)) : 0<e := by
  by_contra! Z
  have Z0 : e=0 := nonpos_iff_eq_zero.1 Z
  have All (t) (T : t∈e::l) : t=0 := by
    rcases List.mem_cons.1 T with rfl|T
    · exact Z0
    · exact nonpos_iff_eq_zero.1 ((List.pairwise_cons.1 D).1 t T |>.trans Z)
  exact W.not_gt (all_zero_exp_value_lt_omega All)

theorem tag_exp_word {R : Rows} (hR : presents (·≤2) false R)
    {l : List O} (D : l.Pairwise (fun u v=>v≤u)) (B : ∀ e∈l,e<A) :
    ∃ w : List Tag,w.map Prod.fst=l ∧ wordValue w=expValue l ∧
      descendingWord w ∧ rankWord R w ∧ SeedsWithin w := by
  induction l with
  | nil => exact ⟨[],rfl,rfl,List.Pairwise.nil,by simp [rankWord],by simp [SeedsWithin]⟩
  | cons e l IH =>
    obtain ⟨W,F,V,DW,RW,SW⟩ := IH (List.pairwise_cons.1 D).2
      (fun q Q=>B q (List.mem_cons_of_mem _ Q))
    obtain ⟨Y,YB,YR⟩ := canonical_positive_seed_rank hR (lhVal_mem (B e List.mem_cons_self))
      (lt_add_one (lhVal e))
    refine ⟨(e,Y)::W,by simp [F],by simp [wordValue,expValue,V],List.pairwise_cons.2 ⟨?_,DW⟩,?_,?_⟩
    · intro t T
      have J : t.1∈l := F ▸ List.mem_map_of_mem T
      exact (List.pairwise_cons.1 D).1 t.1 J
    · intro t T
      rcases List.mem_cons.1 T with rfl|T
      · exact YR
      · exact RW t T
    · intro t T y U
      rcases List.mem_cons.1 T with rfl|T
      · exact ⟨(YB y U).1,lt_add_one_iff.1 (YB y U).2⟩
      · exact SW t T y U

theorem pow_le_exp_value {e : O} {l : List O} (E : e∈l) : (ω:O)^e≤expValue l := by
  induction l with
  | nil => cases E
  | cons t l IH =>
    rcases List.mem_cons.1 E with rfl|E
    · exact le_self_add
    · exact (IH E).trans le_add_self

theorem canonical_marked_word {R : Rows} (hR : presents (·≤2) false R) {δ : O}
    (W : ω≤δ) (B : δ<A) :
    ∃ (u : Tag) (w : List Tag),0<u.1 ∧ wordValue (u::w)=δ ∧
      descendingWord (u::w) ∧ rankWord R (u::w) ∧ SeedsWithin (u::w) := by
  obtain ⟨l,LD,LV⟩ := canon_expWord δ
  have O : ∀ e∈l,e<A := by
    intro e E
    exact ((Ordinal.right_le_opow e one_lt_omega0).trans
      ((pow_le_exp_value E).trans_eq LV)).trans_lt B
  obtain ⟨w,M,V,D,R,S⟩ := tag_exp_word hR LD O
  cases w with
  | nil =>
    rw [wordValue,LV] at V
    exact (omega0_pos.not_ge (V.symm ▸ W)).elim
  | cons u w =>
    rw [←M,List.map_cons] at LD LV V
    exact ⟨u,w,exp_word_head_positive LD (LV.symm ▸ W),V.trans LV,D,R,S⟩

#print axioms canon_expWord
#print axioms canonical_marked_word
end
end LogicUnity.CrossRepo.DotWilkenBridgeMixedCapCNF
