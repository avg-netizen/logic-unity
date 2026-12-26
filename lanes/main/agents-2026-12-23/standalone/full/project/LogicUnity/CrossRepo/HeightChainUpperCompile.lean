-- Origin: logic-unity, module LogicUnity.CrossRepo.HeightChainUpperCompile; 38 of 71 lines, cut by cut.py.
-- Author: Codex (note A-R1815, which presents the file).
import LogicUnity.CrossRepo.HeightChainUpperPieces
import LogicUnity.CrossRepo.HeightChainUpperStack
import LogicUnity.CrossRepo.HeightWilkenTracePlay

/-! # HeightChainUpperCompile

2 of the 2 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.HeightChainUpper:
`Compiled`, `compile`.
-/

namespace LogicUnity.CrossRepo.HeightChainUpper

open Ordinal OriginalProblems.Patterns

open HeightWilkenPattern (O Trace install install_same install_before Links)

open HeightWilkenTrace (Legal Play)

open RnChainVeblenCube (chainValue)

open DotWilkenHeight (StrictTwoChain chainValue_le_of_nativeChain nativeChainLast)

open scoped Ordinal Classical

variable {R : Rows} {A B : ℕ → O} {S U V : Finset O}

variable {N n i j k : ℕ} {a b c d x y u v z : O} {f g : O → O} {t r : Trace}

open RnSerialCalibration (rows_refl rows_le rows2_rows1)

open RnAnFamily (rows1_between)

open RnKappaIndex (rows1_trans)

open RnAllRowCore313 (rowTwo_between_of_rowOne)

open RnBeyondCore (rows2_trans)

def Compiled (R : Rows) (N : ℕ) (A : ℕ → O) (i : ℕ) (S : Finset O) (u y : O) : Prop :=
  ∃ t, Legal N i t ∧ Play R A i t u y ∧
    ∀ B v z, Play R B i t v z → ∃ f, Replay R A B i S v z f

theorem compile (hR : presents (· ≤ 2) false R)
    (s : Stack R A i) (active : ∀ k < i, A k ≤ u) (uy : u ≤ y)
    (range : ∀ x ∈ S, u < x ∧ x ≤ y) (low : y < chainValue (n+2)) :
    Compiled R (n+1) A i S u y := by
  induction S using Finset.strongInductionOn generalizing A i u y with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl|h
    · refine ⟨.nil,trivial,.nil uy,?_⟩
      intro B v z _
      exact ⟨id,by simp,by simp,by simp⟩
    obtain ⟨U,V,c,d,q⟩ := pieces hR h
    have uc := (range _ q.head).1
    have dy := (range _ q.last).2
    have old (k) (ki : k < i) := (active k ki).trans_lt uc
    obtain ⟨j,ji,jn,l,cut⟩ := s.enter hR old ((range _ q.head).2.trans_lt low)
    have act (m) (mj : m < j+1) : install A j c m ≤ c := by
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ mj) with rfl|e
      · exact (install_same ..).le
      rw [install_before e]
      exact (old m (e.trans_le ji)).le
    obtain ⟨t,legal,play,copy⟩ := ih U q.left (s.push ji l) act q.cd
      (fun x hx => ⟨(q.interval x hx).1,(q.interval x hx).2.1⟩) (dy.trans_lt low)
    obtain ⟨r,legal',play',copy'⟩ := ih V q.right s
      (fun k h => (active k h).trans (uc.le.trans q.cd)) dy
      (fun x hx => ⟨q.rest x hx,(range x (q.right.1 hx)).2⟩) low
    refine ⟨.cons j t r,⟨ji,jn,legal,legal'⟩,.cons ji uc l play q.edge play',?_⟩
    intro B v z w
    cases w with
    | cons _ vb links body edge rest =>
      obtain ⟨f,p⟩ := copy _ _ _ body
      obtain ⟨g,a⟩ := copy' _ _ _ rest
      obtain ⟨e,b⟩ := p.wrap hR old cut
        (fun x hx => ⟨(q.interval x hx).1,(q.interval x hx).2.2⟩) vb body.le edge links
      rw [←q.eq]
      exact b.join hR a q.split (vb.le.trans body.le) rest.le

end LogicUnity.CrossRepo.HeightChainUpper
