import LogicUnity.CrossRepo.RoadCrossRootWqoTape

/-!
# CROSS-ROOT: what a relation on tapes can keep of the embedding of trees

* `Tr.grow`: a described tree embeds in a described tree of every larger attained description
  whose sum has only positive digits below the seed.
* `only_ranks`: hence a transitive relation on tapes that contains the embedding of trees and
  holds between tapes of equal rank contains the whole order of the ranks at such tapes.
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
variable {D E : Desc} {U V W : Pat} {x y : O}

theorem sum_rank (D : Desc) : D.rank = ε_ (cnfVal εF D.sum) := by
  cases D with
  | low f => rw [Desc.sum,noteC_val f.1 f.2]; rfl
  | idx c => rfl

/-- What a sorted sum lacks to a larger one is a final part of the larger one. -/
theorem sum_rest : ∀ (c d : Cnf), cnfSorted εF c → cnfSorted εF d → cnfVal εF c ≤ cnfVal εF d →
    ∃ e, e <:+ d ∧ cnfVal εF c + cnfVal εF e = cnfVal εF d
  | [], d, _, _, _ => ⟨d,List.suffix_rfl,by rw [cnfVal,zero_add]⟩
  | (o,e)::t, [], _, _, h => absurd h (not_le.mpr (cnfVal_pos_cons _ _ _ _))
  | (o,e)::t, (o',e')::t', hc, hd, h => by
    rcases lt_trichotomy (optExp εF o e) (optExp εF o' e') with l|l|l
    · refine ⟨_,List.suffix_rfl,?_⟩
      rw [cnfVal_cons εF o' e',← add_assoc]
      congr 1
      refine Ordinal.add_of_omega0_opow_le ?_ le_rfl
      refine (cnfVal_lt_opow_succ εF (xs:=(o,e)::t) (α:=optExp εF o e) hc le_rfl).trans_le ?_
      exact opow_le_opow_right omega0_pos (Order.add_one_le_iff.mpr l)
    · rw [cnfVal_cons,cnfVal_cons,l] at h
      obtain ⟨r,s,q⟩ := sum_rest t t' (cnfSorted_tail hc) (cnfSorted_tail hd) (le_of_add_le_add_left h)
      exact ⟨r,s.trans (List.suffix_cons _ _),by rw [cnfVal_cons,cnfVal_cons,add_assoc,q,l]⟩
    · refine absurd h (not_le.mpr ?_)
      refine (cnfVal_lt_opow_succ εF (xs:=(o',e')::t') (α:=optExp εF o' e') hd le_rfl).trans_le ?_
      rw [cnfVal_cons]
      exact (opow_le_opow_right omega0_pos (Order.add_one_le_iff.mpr l)).trans le_self_add

theorem Good.suffix {c d : Cnf} (s : c <:+ d) (h : Good d) : Good c := by
  obtain ⟨p,rfl⟩ := s
  induction p with
  | nil => exact h
  | cons a p ih => exact ih h.rest

theorem HeldS.suffix {c d : Cnf} (s : c <:+ d) (h : HeldS d) : HeldS c := by
  obtain ⟨p,rfl⟩ := s
  induction p with
  | nil => exact h
  | cons a p ih =>
    obtain ⟨_|w,e⟩ := a
    · exact ih h
    · exact ih h.2

theorem sum_held (h : Att D) : HeldS D.sum := by
  cases D with
  | low f => exact noteC_good f
  | idx c => exact h

/-- The condition holds for every description at or above the seed `C`, and for a limit below. -/
theorem sum_pos (ok : D.Ok) (h : ∀ f, D = .low f → Order.IsSuccLimit f.repr) : Pos D.sum := by
  cases D with
  | low f => exact fun e m => limit_digits f.1 f.2 (h f rfl) _ m
  | idx c => exact ok.2.1

/-- **Every described tree embeds in a tree of each larger attained description** (with positive
digits). -/
theorem Tr.grow {s : Tr} (hs : s.desc = some D) (ok : E.Ok) (at' : Att E) (p : Pos E.sum)
    (h : D.rank ≤ E.rank) : ∃ t : Tr, t.desc = some E ∧ s.le t = true := by
  have okD := (s.reads hs).ok
  rw [sum_rank,sum_rank] at h
  have sm := epsilon_jump.normal.strictMono
  obtain ⟨c,sf,e⟩ := sum_rest _ _ (sum_good okD).sorted (sum_good ok).sorted (sm.le_iff_le.mp h)
  rcases c with _|⟨⟨o,f⟩,t⟩
  · rw [cnfVal,add_zero] at e
    obtain rfl := Desc.unique okD ok (by rw [sum_rank,sum_rank,e])
    exact ⟨s,hs,Tr.le_refl _⟩
  have gc := (sum_good ok).suffix sf
  have hc := (sum_held at').suffix sf
  have pc : Pos ((o,f)::t) := fun g m => p g (sf.subset m)
  have hk : Sp.eps.key = some none := by rw [Sp.key]
  have first : (letW .eps (o.map treeE) f).inc D none = some [(o,f)] ∧ Good [(o,f)] ∧ HeldS t := by
    cases o with
    | none => exact ⟨inc_none hk trivial f,Good.one f,hc⟩
    | some w => exact ⟨inc_some hk trivial (treeE_desc w gc.head hc.1) f,gc.head.digit f,hc.2⟩
  obtain ⟨c',hi,gc',vc,pc'⟩ := wordW_inc t .eps _ hk trivial gc.rest first.2.2 first.2.1 first.1
  have one : cnfVal εF [(o,f)] + cnfVal εF t = cnfVal εF ((o,f)::t) := by
    rw [cnfVal_cons,cnfVal_cons,cnfVal,add_zero]
  rw [one] at vc
  have pp : Pos c' := pc' (fun g m => pc g (by rw [List.mem_singleton.mp m]; exact List.mem_cons_self))
    fun g m => pc g (List.mem_cons_of_mem _ m)
  have ne : c' ≠ [] := by
    rintro rfl
    exact absurd (vc : (0:O) = _) (cnfVal_pos_cons _ _ _ _).ne
  let r : Tr := .row .opn s .eps (wordW .eps (letW .eps (o.map treeE) f) t)
  have hd : r.desc = some (D.add c') := by
    have al : (c'.all fun d => d.1.isSome || decide (0 < d.2)) = true := by
      rw [List.all_eq_true]
      rintro ⟨o,g⟩ m
      cases o with
      | none =>
        have : (0:NONote) < g := by
          change (0:NONote).repr < g.repr
          rw [zero_repr]; exact pp g m
        simp [this]
      | some w => rfl
    have oa : opAmt .opn c' = some c' := if_pos al
    rw [Tr.desc,hs,Option.bind_some,hk,Option.bind_some,hi,Option.bind_some,
      if_neg (by rw [fin_word hk trivial _ _ (fin_let hk trivial _ f)]; exact fun q => Bool.noConfusion q.2)]
    unfold finS
    rw [if_neg (by simpa using ne)]
    dsimp only
    rw [oa]; rfl
  obtain ⟨ok',α,ha,hb⟩ := Desc.add_spec okD gc' pp
  rw [sum_rank] at ha
  have : D.add c' = E := Desc.unique ok' ok (by rw [hb,← sm.injective ha,vc,e,sum_rank E])
  refine ⟨r,this ▸ hd,?_⟩
  change s.le (.row .opn s .eps (wordW .eps (letW .eps (o.map treeE) f) t)) = true
  rw [Tr.le.eq_def]
  dsimp only
  rw [Tr.le_refl s]; rfl

/-- **A relation on tapes that keeps the embedding of trees and does not separate tapes of equal rank
is the order of the ranks**, at every tape `V` of a description with positive digits. -/
theorem only_ranks (R : Pat → Pat → Prop) (tr : ∀ {U V W}, R U V → R V W → R U W)
    (emb : ∀ {s t : Tr}, s.desc.isSome = true → t.desc.isSome = true → s.le t = true → R s.rows t.rows)
    (eqv : ∀ {U V : Pat} {x : O}, TreeBase U → TreeBase V → HasRankRaw (stem ++ U) x →
      HasRankRaw (stem ++ V) x → R U V)
    (hU : TreeBase U) (hV : descT V = some E) (p : Pos E.sum)
    (a : HasRankRaw (stem ++ U) x) (b : HasRankRaw (stem ++ V) y) (h : x ≤ y) : R U V := by
  obtain ⟨s,rfl,hs⟩ := hU
  obtain ⟨D,hs⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨v,rfl,hv⟩ := (descT_iff _ _).mp hV
  have rv := v.reads hv
  obtain ⟨t,ht,l⟩ := s.grow hs rv.ok (v.att hv) p (by
    rwa [← hasRankRaw_unique a (s.reads hs).block.rank,← hasRankRaw_unique b rv.block.rank])
  exact tr (emb (by rw [hs]; rfl) (by rw [ht]; rfl) l) (eqv ⟨t,rfl,by rw [ht]; rfl⟩ ⟨v,rfl,by rw [hv]; rfl⟩
    (t.reads ht).block.rank rv.block.rank)

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
