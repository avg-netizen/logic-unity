import LogicUnity.CrossRepo.DotCrossRootWideSeamCompiler
import LogicUnity.CrossRepo.DotCrossRootJunkCertified
set_option maxHeartbeats 2000000
namespace LogicUnity.CrossRepo.DotCrossRootWideSum
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct RawOrderedCopy RawAffineTransient RawReplicaSweep
open RawLinearExpansion
open DotCrossRootJunkWord DotCrossRootWideSeam DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaSimple
open scoped Ordinal
private abbrev O := Ordinal.{0}

theorem copied_none_of_del {P : Pat} (cl : Raw.case P=.del) : copied P=none := by
  have n : P.length≠2 := by intro h;simp [Raw.case,h] at cl
  simp only [Raw.case,if_neg n] at cl
  split at cl
  · assumption
  unfold Raw.kind at cl
  rw [if_neg n] at cl
  split at cl <;> try contradiction
  split at cl <;> try contradiction
  split at cl <;> contradiction

/-- Even a failed low-cut caller remains blocked when an arbitrary
valid prefix is inserted at the seam. The blocked donor may itself
be below the seam; its original bad pin survives. -/
theorem del_context {U D : Pat} {t : Row×ℕ} (u : Valid U)
    (v : Valid (base++D++[t])) (cl : Raw.case (base++D++[t])=.del) :
    Raw.case (inflate U (D++[t]))=.del := by
  have ne : 2<(base++D++[t]).length := by simp [base]
  have b := (blocked_iff v ne).mp (copied_none_of_del cl)
  obtain ⟨A,e⟩ := u.starts
  subst U
  have d : (base++A).length-2=A.length := by simp [base]
  have n := blocked_insert (H:=base) (U:=A) (B:=D++[t]) (by decide) (r:=t)
    (by simpa only [List.append_assoc] using b)
  have i : Valid (inflate (base++A) (D++[t])) := inflate_valid u (by simpa only [List.append_assoc] using v)
  rw [inflate_snoc] at i ⊢
  have p : 2<(inflate (base++A) D++[mapRow (sh 3 ((base++A).length-2)) t]).length := by simp [inflate,base]
  have b' : Blocked (inflate (base++A) D++[mapRow (sh 3 ((base++A).length-2)) t])
      (mapRow (sh 3 ((base++A).length-2)) t) := by
    simpa only [inflate,Lift,d,show base.length+1=3 from rfl,List.map_append,List.map_singleton,List.append_assoc] using n
  have f := (blocked_iff i p).mpr b'
  rw [Raw.case,if_neg (by omega : (inflate (base++A) D++[mapRow (sh 3 ((base++A).length-2)) t]).length≠2),f,if_pos rfl]

/-- Physical E transport needs only validity, not a closed row
grammar. The original copy law at an internal cut computes the
same enlarged suffix on either side. -/
theorem iterate_any {U D : Pat} {a : ℕ} (u : Valid U) (v : Valid (base++D))
    (ha : 3≤a) (fit : a<(base++D).length+1) (m : ℕ) :
    ∃ out : Option Pat,
      Eiter a m (base++D)=out.map (base++·) ∧
      Eiter (a+(U.length-2)) m (inflate U D)=out.map (inflate U) := by
  induction m generalizing D with
  | zero => exact ⟨some D,rfl,rfl⟩
  | succ m ih =>
    let t := DotCrossRootWideSeam.growRow a ((base++D).length+1)
    have e := extend_at_cut u v ha fit
    change Estep a (base++D)=(copiedBody D t).map (base++D++·) ∧
      Estep (a+(U.length-2)) (inflate U D)=(copiedBody D t).map (fun W=>inflate U (D++W)) at e
    simp only [Eiter,e.1,e.2]
    cases h : copiedBody D t with
    | none => exact ⟨none,rfl,rfl⟩
    | some W =>
      have vt := RawBLPWellFormed.valid_snoc v (grow_at fit)
      have caseCopy : copied (base++D++[t])=some (base++(D++W)) := by
        rw [copy_at_base vt (grow_active ha fit).cut,h,Option.map_some,List.append_assoc]
      have valid := copied_valid vt caseCopy
      have k : a<(base++(D++W)).length+1 := by simp only [List.length_append] at fit ⊢;omega
      simpa only [Option.map_some,Option.bind_some,List.append_assoc] using ih valid k

theorem zero_ne {D : Pat} (ne : D≠[]) : Raw.case (base++D)≠.zero := by
  intro c
  have l := zero_len c
  exact ne (List.length_eq_zero_iff.mp (by simpa only [base,List.length_append,List.length_cons,List.length_nil,Nat.add_eq_left] using l))

/-- ANY Clear suffix, with no restriction on its row grammar or on
stability of the prefix, has exact non-M call transport. -/
theorem clear_step_any {U D Q : Pat} (u : Valid U) (v : Valid (base++D))
    (cl : Clear (base++D)) {m : ℕ} (h : rawStep (base++D) m=some Q) :
    ∃ E,Q=base++E ∧ Clear (base++E) ∧
      Raw.case (inflate U D)=Raw.case (base++D) ∧
      rawStep (inflate U D) m=some (inflate U E) := by
  have ne : D≠[] := by rintro rfl;change rawStep base m=some Q at h;simp [rawStep,show Raw.case base=.zero by decide] at h
  obtain ⟨D,t,rfl⟩ := (nil_or_last _).resolve_left ne
  have vv : Valid (base++D++[t]) := by simpa only [List.append_assoc] using v
  have vd := vv.dropLast (by simp [base])
  rw [List.dropLast_concat] at vd
  have drop : (base++(D++[t])).dropLast=base++D := by rw [←List.append_assoc,List.dropLast_concat]
  have eI : inflate U (D++[t])=inflate U D++[mapRow (sh 3 (U.length-2)) t] := inflate_snoc ..
  have dropI : (inflate U (D++[t])).dropLast=inflate U D := by rw [eI,List.dropLast_concat]
  have clr := clear_descends cl ⟨m,h⟩
  cases tag : Raw.case (base++(D++[t])) with
  | zero => exact (zero_ne (by simp) tag).elim
  | M => exact (cl _ (.refl _) tag).elim
  | del =>
    have tag' : Raw.case (inflate U (D++[t]))=.del := del_context u vv (by rwa [List.append_assoc])
    have p : m=0 ∧ (base++(D++[t])).dropLast=Q := by simpa [rawStep,tag] using h
    have qe : Q=base++D := p.2.symm.trans drop
    exact ⟨D,qe,qe ▸ clr,tag',by simp only [rawStep,tag',p.1,if_true,dropI]⟩
  | successor =>
    have form := succ_form v tag
    rw [drop,←List.append_assoc] at form
    have et : t = nodeRow 0 ((base++D).length+1) := by
      simpa only [List.singleton_inj,List.length_append,List.length_singleton] using List.append_cancel_left form
    have tag' : Raw.case (inflate U (D++[t]))=.successor := by
      obtain ⟨A,eq⟩ := u.starts
      have dr : inflate U D=base++(A++Lift (U.length-2) D) := by simp only [inflate,←eq,List.append_assoc]
      rw [eI,et,root_lift _ _ (by simp [base]),dr,case_node,if_pos rfl]
    have p : m=0 ∧ (base++(D++[t])).dropLast=Q := by simpa [rawStep,tag] using h
    have qe : Q=base++D := p.2.symm.trans drop
    exact ⟨D,qe,qe ▸ clr,tag',by simp only [rawStep,tag',p.1,if_true,dropI]⟩
  | limit =>
    obtain ⟨a,lo,fit,form⟩ := limit_row_form v tag
    have et : t = nodeRow a ((base++D).length+1) := by
      rw [drop,←List.append_assoc] at form
      simpa only [List.singleton_inj,List.length_append,List.length_singleton] using List.append_cancel_left form
    have fit' : a≤(base++D).length := by simpa only [drop] using fit
    have fitN : a<(base++D).length+1 := by omega
    have hi : 3≤(base++D).length+1 := by simp [base]
    have tag' : Raw.case (inflate U (D++[t]))=.limit := by
      obtain ⟨A,eq⟩ := u.starts
      have dr : inflate U D=base++(A++Lift (U.length-2) D) := by simp only [inflate,←eq,List.append_assoc]
      rw [eI,et,node_lift a _ _ lo hi,dr,case_node,if_neg (by omega : a+(U.length-2)≠0)]
    obtain ⟨out,c,d⟩ := iterate_any u vd lo fitN (m+1)
    have c' : E (base++(D++[t])) (m+1)=out.map (base++·) := by
      rw [et]
      simpa only [E,←List.append_assoc,List.getLast?_concat,List.dropLast_concat,nodeRow,
        if_neg (by omega : a≠0),fromEnd,List.getD,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some,
        List.length_cons,List.length_nil,show 6-3=3 by decide] using c
    have d' : E (inflate U (D++[t])) (m+1)=out.map (inflate U) := by
      rw [eI,et,node_lift a _ _ lo hi]
      simpa only [E,List.getLast?_concat,List.dropLast_concat,nodeRow,
        if_neg (by omega : a+(U.length-2)≠0),fromEnd,List.getD,List.getElem?_cons_succ,
        List.getElem?_cons_zero,Option.getD_some,List.length_cons,List.length_nil,show 6-3=3 by decide] using d
    rw [rawStep,tag,c'] at h
    obtain ⟨E,p,r⟩ := Option.map_eq_some_iff.mp h
    exact ⟨E,r.symm,r.symm ▸ clr,tag',by rw [rawStep,tag',d',p];rfl⟩

#print axioms del_context
#print axioms iterate_any
#print axioms clear_step_any
end LogicUnity.CrossRepo.DotCrossRootWideSum

namespace LogicUnity.CrossRepo.DotCrossRootWideSum
open Ordinal Relation LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawFrozenSuffixCopy RawStableFrontier RawStableCopy
open RawStableSweep RawNormalizationReduction RawCompletionConfluence RawCallOrder RawLiteralReach
open RawMacroLeaves RawTransientClosure RawIsolatedProduct
open DotCrossRootJunkWord DotCrossRootWideSeam DotCrossRootUnstableOmegaMoves DotCrossRootUnstableOmegaSimple
open scoped Ordinal

/-- The entire Clear suffix has exact additive stopped rank over
an arbitrary valid prefix, and an actual path returning to it.
No isolation condition is needed. -/
theorem clear_suffix_law {P : Pat} {x : O} (h : HasRankRaw P x) :
    ∀ {D U : Pat},P=base++D→Valid P→Clear P→Valid U→
      Reaches (inflate U D) U ∧
      ∀ a,HasRankRaw U a→HasRankRaw (inflate U D) (a+x) := by
  induction h with
  | @zero P cl =>
    intro D U e v c u
    subst P
    have l := zero_len cl
    obtain rfl : D=[] := List.length_eq_zero_iff.mp (by simpa only [base,List.length_append,List.length_cons,List.length_nil,Nat.add_eq_left] using l)
    simpa [inflate,Lift] using (show Reaches U U ∧ ∀ a : O,HasRankRaw U a→HasRankRaw U a from ⟨.refl _,fun _ h=>h⟩)
  | @del P x cl rk ih =>
    intro D U e v c u
    subst P
    have st : rawStep (base++D) 0=some (base++D).dropLast := by simp [rawStep,cl]
    obtain ⟨E,e',cc,k,s⟩ := clear_step_any u v c st
    have ⟨reach,rank⟩ := ih e' (raw_call_valid v st) (e'.symm ▸ cc) u
    refine ⟨reach.tail ⟨0,s⟩,fun a hr=>?_⟩
    rw [rawStep,k,cl] at s
    exact .del (k.trans cl) ((Option.some.inj s).symm ▸ rank a hr)
  | @succ P x cl rk ih =>
    intro D U e v c u
    subst P
    have st : rawStep (base++D) 0=some (base++D).dropLast := by simp [rawStep,cl]
    obtain ⟨E,e',cc,k,s⟩ := clear_step_any u v c st
    have ⟨reach,rank⟩ := ih e' (raw_call_valid v st) (e'.symm ▸ cc) u
    refine ⟨reach.tail ⟨0,s⟩,fun a hr=>?_⟩
    rw [rawStep,k,cl] at s
    rw [←add_assoc]
    exact .succ (k.trans cl) ((Option.some.inj s).symm ▸ rank a hr)
  | @trans P Q x cl mv rk ih =>
    intro D U e v c u
    exact (c _ (.refl _) cl).elim
  | @lim P f q cl mv rk ih =>
    intro D U e v c u
    subst P
    have ex (n : ℕ) : ∃ E,Raw.case (inflate U D)=.limit ∧
        Raw.E (inflate U D) (n+1)=some (inflate U E) ∧ Reaches (inflate U E) U ∧
        ∀ a,HasRankRaw U a→HasRankRaw (inflate U E) (a+f n) := by
      have st : rawStep (base++D) n=some (q n) := by simp [rawStep,cl,mv n]
      obtain ⟨E,e',cc,k,s⟩ := clear_step_any u v c st
      have r := ih n e' (raw_call_valid v st) (e'.symm ▸ cc) u
      refine ⟨E,k.trans cl,?_,r⟩
      rwa [rawStep,k,cl] at s
    choose E k s reach rank using ex
    refine ⟨(reach 0).tail ⟨0,?_⟩,fun a hr=>?_⟩
    · rw [rawStep,k 0,s 0]
    · rw [Ordinal.add_iSup]
      exact .lim _ _ (k 0) s (fun n=>rank n a hr)

theorem clear_context_rank {U D : Pat} (u : Valid U) (v : Valid (base++D)) (cl : Clear (base++D))
    {r x : O} (hr : HasRankRaw U r) (hx : HasRankRaw (base++D) x) :
    HasRankRaw (inflate U D) (r+x) := (clear_suffix_law hx rfl v cl u).2 r hr

theorem clear_context_reach {U D : Pat} (u : Valid U) (v : Valid (base++D)) (cl : Clear (base++D)) :
    Reaches (inflate U D) U := (clear_suffix_law (rawNote_exact v cl) rfl v cl u).1

/-- The union of the two independently proved suffix classes is the
correct extended sum guard. Clear includes arbitrary partial base
headers and even blocked low-cut rows, beyond WideBody. -/
def SumBody (D : Pat) : Prop := Clear (base++D) ∨ WideBody D

theorem sum_rank_new {U D : Pat} (u : Valid U) (v : Valid (base++D)) (w : SumBody D)
    {a b : O} (p : HasRankRaw (prefixFor U D) a) (q : HasRankRaw (base++D) b) :
    HasRankRaw (inflate U D) (a+b) := by
  rcases w with clear|wide
  · have eq : prefixFor U D=U := by simp [prefixFor,(noMOK_iff _ v).mpr clear]
    exact clear_context_rank u v clear (eq ▸ p) q
  · exact rank_context_wide q rfl v wide u p

theorem sum_parts_new {U D : Pat} (u : Valid U) (v : Valid (base++D)) (w : SumBody D)
    {x : O} (h : HasRankRaw (inflate U D) x) :
    ∃ a b,HasRankRaw (prefixFor U D) a ∧ HasRankRaw (base++D) b ∧ x=a+b := by
  by_cases cl : Clear (base++D)
  · obtain ⟨a,p⟩ := (clear_context_reach u v cl).ranked ⟨x,h⟩
    have eq : prefixFor U D=U := by simp [prefixFor,(noMOK_iff _ v).mpr cl]
    exact ⟨a,_,eq.symm ▸ p,rawNote_exact v cl,hasRankRaw_unique h
      (clear_context_rank u v cl p (rawNote_exact v cl))⟩
  · have wide := w.resolve_left cl
    obtain ⟨b,q⟩ := erase_wide u v wide ⟨x,h⟩
    obtain ⟨a,p⟩ := canonical_prefix_ranked_wide q rfl v wide u cl ⟨x,h⟩
    have eq : prefixFor U D=canonical U := by
      have no : noMOK (base++D)=false := Bool.eq_false_iff.mpr fun h=>cl ((noMOK_iff _ v).mp h)
      simp [prefixFor,no]
    exact ⟨a,b,eq.symm ▸ p,q,hasRankRaw_unique h (rank_context_wide q rfl v wide u (eq.symm ▸ p))⟩

theorem sum_ranked_new_iff {U D : Pat} (u : Valid U) (v : Valid (base++D)) (w : SumBody D) :
    Ranked (inflate U D) ↔ Ranked (prefixFor U D) ∧ Ranked (base++D) := by
  constructor
  · rintro ⟨x,h⟩
    obtain ⟨a,b,p,q,e⟩ := sum_parts_new u v w h
    exact ⟨⟨a,p⟩,⟨b,q⟩⟩
  · rintro ⟨⟨a,p⟩,⟨b,q⟩⟩
    exact ⟨_,sum_rank_new u v w p q⟩

#print axioms clear_suffix_law
#print axioms clear_context_rank
#print axioms clear_context_reach
#print axioms sum_rank_new
#print axioms sum_parts_new
#print axioms sum_ranked_new_iff
end LogicUnity.CrossRepo.DotCrossRootWideSum
