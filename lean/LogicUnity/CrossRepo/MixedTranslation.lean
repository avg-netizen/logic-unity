import LogicUnity.CrossRepo.TerminalTranslation
import LogicUnity.CrossRepo.DepthCore

/-! One mixed-row translation and simultaneous forcing for any finite
set of requested fundamental indices, including zero. -/
namespace LogicUnity.CrossRepo
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA3
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}
variable {R : Rows} {n : ℕ}

structure MixedTranslation where
  rows : Pat
  value : O
  target : O → O

def MixedTranslation.Valid (R : Rows) (n : ℕ) (t : MixedTranslation) : Prop :=
  HasRankRaw t.rows t.value ∧ ForcedMinimum R n t.target t.value

noncomputable def translateOpen (d : ℕ) (es : List ℕ) : MixedTranslation :=
  ⟨openRowsD d es,mixedOpenValue d (shapeOrd es),mixedTarget d (shapeOrd es)⟩

def readyRows (d : ℕ) (es : List ℕ) : ℕ → Pat
  | 0 => (atUnit .nil .nil (.mark (highMarkersD d es .nil) (.node (bare d) .nil))).rows
  | e+1 => openRowsD d (es ++ [e+1])

noncomputable def translateChild (d : ℕ) (es : List ℕ) (e m : ℕ) : MixedTranslation :=
  let k := 2^m
  match e with
  | e+1 => translateOpen d (es ++ List.replicate k e)
  | 0 =>
    let rows := (atUnit .nil .nil (markerSeq d k (highMarkersD d es .nil))).rows
    match d with
    | 0 => ⟨rows,terminalValue 0 (shapeOrd es) (k-1),terminalTarget 0 (shapeOrd es) (k-1)⟩
    | j+1 => ⟨rows,depthChildValue j es k,depthChildTarget j es (k-1)⟩

/-- Normalize the last marker when necessary. One translation covers
the root, the normalized state and every literal child. -/
theorem translate_open_step (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    (d : ℕ) (es : List ℕ) (e : ℕ) :
    let p := translateOpen d (es ++ [e])
    let q := readyRows d es e
    let t := translateChild d es e
    p.Valid R n ∧ (if e=0 then Raw.M p.rows = some q else p.rows=q) ∧
      Raw.case q = .limit ∧ HasRankRaw q p.value ∧
      (∀ m, Raw.E q m = some (t m).rows ∧ (t m).Valid R n) ∧
      (⨆ m : ℕ, (t (m+1)).value) = p.value := by
  have P : (translateOpen d (es ++ [e])).Valid R n := mixed_open_forced hR hn d _ (by simp)
  suffices ∀ q : Pat, q=readyRows d es e →
      (if e=0 then Raw.M (openRowsD d (es ++ [e])) = some q else openRowsD d (es ++ [e])=q) ∧
      Raw.case q = .limit ∧ HasRankRaw q (translateOpen d (es ++ [e])).value ∧
      ∀ m, Raw.E q m = some (translateChild d es e m).rows ∧
        (translateChild d es e m).Valid R n by
    obtain ⟨norm,lim,rank,H⟩ := this _ rfl
    exact ⟨P,norm,lim,rank,H,hasRankRaw_unique (.lim _ _ lim
      (fun m=>(H (m+1)).1) (fun m=>(H (m+1)).2.1)) rank⟩
  rintro _ rfl
  cases e with
  | succ e =>
    obtain ⟨lim,step⟩ := mixed_fundamental_rows d es e
    rw [if_neg (Nat.succ_ne_zero _)]
    exact ⟨rfl,lim,P.1,fun m=>⟨step m,mixed_open_forced hR hn d
      (es ++ List.replicate (2^m) e) (by simp)⟩⟩
  | zero =>
    obtain ⟨c,mv,lim,step,_,rank,_⟩ := mixed_transient_forced hR hn d es
    rw [if_pos rfl]
    refine ⟨mv,lim,?_,fun m=>⟨?_,?_⟩⟩
    · exact (hasRankRaw_unique (.trans c mv rank) P.1) ▸ rank
    · cases d <;> exact step m
    · cases d with
      | zero =>
        have H := (mixed_terminal_fundamental_forced hR hn es m).2.2
        exact ⟨H.1,H.2.2.2⟩
      | succ j => exact (mixed_depth_fundamental_forced hR hn j es m).2.2

/-- One finite signed forcing sample holds the parent and both
coordinates of every requested child, with no restriction on indices. -/
theorem translate_open_sample (hR : presents (· ≤ n) true R) (hn : 1 ≤ n)
    (d : ℕ) (es : List ℕ) (e : ℕ) (I : Finset ℕ) :
    let p := translateOpen d (es ++ [e])
    let t := translateChild d es e
    ∃ S : Finset O, Forces R n S ∧ p.value ∈ S ∧ p.target p.value ∈ S ∧
      ∀ m ∈ I, (t m).value ∈ S ∧ (t m).target (t m).value ∈ S := by
  dsimp only
  obtain ⟨P,_,_,_,H,_⟩ := translate_open_step hR hn d es e
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨S,a,b,F⟩ := P.2.2
    exact ⟨S,F,a,b,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨S,F,a,b,T⟩ := ih
    obtain ⟨U,c,f,G⟩ := (H i).2.2.2
    refine ⟨S∪U,forces_union F G,Finset.mem_union_left _ a,Finset.mem_union_left _ b,?_⟩
    intro m hm
    rcases Finset.mem_insert.mp hm with rfl|h
    · exact ⟨Finset.mem_union_right _ c,Finset.mem_union_right _ f⟩
    · exact ⟨Finset.mem_union_left _ (T m h).1,Finset.mem_union_left _ (T m h).2⟩
end LogicUnity.CrossRepo
