-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightWilkenTraceCompile; 61 of 99 lines, cut by cut.py.
-- Author: Codex (note A-R1817, which presents the file).
import LogicUnity.CrossRepo.HeightChainUpperCompile
import LogicUnity.CrossRepo.HeightWilkenTraceBranch
import LogicUnity.CrossRepo.HeightWilkenTraceCompose
import LogicUnity.CrossRepo.HeightWilkenTraceLastPath

/-! # HeightWilkenTraceCompile

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightWilkenTrace:
`CompiledMark`, `compile_mark`.
-/

namespace LogicUnity.CrossRepo.HeightWilkenTrace

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace width width_pos single install install_same install_before Links Ordered)

open scoped Ordinal

open HeightChainUpper (Stack Replay FreeSplit Pieces pieces compile)

open RnChainVeblenCube (chainValue)

open RnSerialCalibration (rows2_rows1)

open RnAnFamily (rows1_between)

open RnAllRowCore313 (rowTwo_between_of_rowOne)

open scoped Classical

variable {S U V : Finset O} {f g : O → O} {w z : O}

variable {N i j k l n m : ℕ} {x y u v b c d e : O}

variable {t s r a : Trace}

variable {R : Rows} {A B : ℕ → O}

def CompiledMark (R : Rows) (N : ℕ) (A : ℕ → O) (i : ℕ) (S : Finset O) (u y x : O) :=
  ∃ p, GoodMark N i p ∧ Marked R A i p u y x ∧
    ∀ B v z w, Marked R B i p v z w → ∃ f, Replay R A B i S v z f ∧ f x = w

theorem compile_mark (hR : presents (· ≤ 2) false R)
    (s : Stack R A i) (active : ∀ k < i, A k ≤ u)
    (range : ∀ x ∈ S, u < x ∧ x ≤ y) (low : y < chainValue (n+2)) (mem : x ∈ S) :
    CompiledMark R (n+1) A i S u y x := by
  induction S using Finset.strongInductionOn generalizing A i u y with
  | _ S ih =>
    obtain ⟨U,V,c,d,q⟩ := pieces hR (show S.Nonempty from ⟨x,mem⟩)
    have uc := (range _ q.head).1
    have dy := (range _ q.last).2
    have old (k) (ki : k < i) := (active k ki).trans_lt uc
    obtain ⟨j,ji,jn,l,cut⟩ := s.enter hR old ((range _ q.head).2.trans_lt low)
    have act (m) (mj : m < j+1) : install A j c m ≤ c := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ mj) with rfl|e
      · exact (install_same ..).le
      rw [install_before e]
      exact (old m (e.trans_le ji)).le
    have act' (k) (ki : k < i) := (active k ki).trans (uc.le.trans q.cd)
    have left (x) (hx : x ∈ U) : c < x ∧ x ≤ d :=
      ⟨(q.interval x hx).1,(q.interval x hx).2.1⟩
    have right (x) (hx : x ∈ V) : d < x ∧ x ≤ y :=
      ⟨q.rest x hx,(range x (q.right.1 hx)).2⟩
    rw [← q.eq] at mem
    rcases Finset.mem_union.mp mem with first|last
    · obtain ⟨r,lr,pr,kr⟩ := compile hR s act' dy right low
      obtain ⟨r',vr,_,hr⟩ := terminal R lr
      have tr := (hr _ _ _).mp pr
      rcases Finset.mem_insert.mp first with eq|mid
      · subst x
        obtain ⟨a,la,pa,ka⟩ := compile hR (s.push ji l) act q.cd left (dy.trans_lt low)
        obtain ⟨a',va,_,ha⟩ := terminal R la
        have ta := (ha _ _ _).mp pa
        refine ⟨_,good_root ji jn va vr,marked_branch.mpr
          ⟨_,_,0,ji,uc,l,marked_vacant.mpr ⟨ta,rfl⟩,q.edge,tr,(max_eq_left zero_le).symm⟩,?_⟩
        intro B v z w run
        obtain ⟨b,e,m,_,vb,p,t,row,o,rfl⟩ := marked_branch.mp run
        obtain ⟨tailU,rfl⟩ := marked_vacant.mp t
        obtain ⟨f,pf⟩ := ka _ _ _ ((ha _ _ _).mpr tailU)
        obtain ⟨g,pg⟩ := kr _ _ _ ((hr _ _ _).mpr o)
        obtain ⟨h,P,hc,_⟩ := combine_mark hR q pf pg old cut vb t.le row p le_rfl o.le
        exact ⟨h,P,hc.trans (max_eq_left zero_le).symm⟩
      · obtain ⟨a,va,pa,ka⟩ := ih U q.left (s.push ji l) act left (dy.trans_lt low) mid
        refine ⟨_,va.branch ji jn vr,marked_branch.mpr
          ⟨_,_,x,ji,uc,l,pa,q.edge,tr,(max_eq_right (left x mid).1.le).symm⟩,?_⟩
        intro B v z w run
        obtain ⟨b,e,m,_,vb,p,t,row,o,rfl⟩ := marked_branch.mp run
        obtain ⟨f,pf,hf⟩ := ka _ _ _ _ t
        obtain ⟨g,pg⟩ := kr _ _ _ ((hr _ _ _).mpr o)
        obtain ⟨h,P,_,hu,_⟩ := combine_mark hR q pf pg old cut vb t.le row p le_rfl o.le
        exact ⟨h,P,((hu x mid).trans hf).trans (max_eq_right (t.above va.2.2).le).symm⟩
    · obtain ⟨a,la,pa,ka⟩ := compile hR (s.push ji l) act q.cd left (dy.trans_lt low)
      obtain ⟨r,vr,pr,kr⟩ := ih V q.right s act' right low last
      refine ⟨_,vr.sibling ji jn la,marked_sibling.mpr ⟨_,_,ji,uc,l,pa,q.edge,pr⟩,?_⟩
      intro B v z w run
      obtain ⟨b,e,_,vb,p,t,row,o⟩ := marked_sibling.mp run
      obtain ⟨f,pf⟩ := ka _ _ _ t
      obtain ⟨g,pg,hg⟩ := kr _ _ _ _ o
      obtain ⟨h,P,_,_,hv⟩ := combine_mark hR q pf pg old cut vb t.le row p le_rfl o.le
      exact ⟨h,P,(hv x last).trans hg⟩

end LogicUnity.CrossRepo.HeightWilkenTrace
