import LogicUnity.CrossRepo.WideLastXArchive
import LogicUnity.CrossRepo.WideLastWarmClone
import LogicUnity.CrossRepo.WideBandOrigin

/-! Carry the full finite run of earlier singleton clones,
rather than just the most recent one. Its first older cell
is the real one-X archive left by the cold entry. -/
namespace LogicUnity.CrossRepo.WideWarmArchiveRun

open LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA6 LogicUnity.Lanes.AstraA6.BlockAmplification
open LogicUnity.CrossRepo.WideBareExit WideBareRibbon WideLastWarmClone WideLastXArchive WideBandOrigin
open LogicUnity.CrossRepo.WidePackedWord WidePackedX WidePackedChildStep WideXDrain
open LogicUnity.CrossRepo.WideBareBandBuild WideMixedLimit

inductive WarmStack (u v k d : ℕ) : Pat → ℕ → ℕ → Bool → Type
  | collar {P : Pat} {p : ℕ} (B : Band P u v p) (A : EndX P u v p k d)
      (single : A.packing.word=[0]) : WarmStack u v k d P p 0 true
  | seed {P : Pat} {p : ℕ} (B : Band P u v p) (single : B.rows.length=1) :
      WarmStack u v k d P p 0 false
  | snoc {P : Pat} {p n : ℕ} {hasX : Bool} (T : WarmTail P u v p k d)
      (rest : WarmStack u v k d T.prefixRows T.owner n hasX) : WarmStack u v k d P p (n+1) hasX

abbrev WarmRun (u v k d : ℕ) (P : Pat) (p n : ℕ) := WarmStack u v k d P p n true
abbrev SeedRun (u v k d : ℕ) (P : Pat) (p n : ℕ) := WarmStack u v k d P p n false

def WarmRun.last {u v k d : ℕ} {P : Pat} {p n : ℕ} :
    WarmRun u v k d P p (n+1) → WarmTail P u v p k d
  | .snoc T _ => T

structure ArchiveHead (P : Pat) (k : ℕ) where
  head : HeadExit P
  origin : Origin head.band
  depth : ℕ
  count : ℕ
  run : WarmRun head.u head.v k depth head.earlier head.parent (count+1)

def ArchiveHead.oneWarm {P : Pat} {k : ℕ} (H : ArchiveHead P k) : WarmHeadExit P k :=
  ⟨H.head,H.depth,H.run.last⟩

def nthClone {Q : Pat} {k d : ℕ} (V : ColdWord Q k d) (B : Band V.older V.u V.v V.owner)
    (word : V.packed.word=[0]) (q : ℕ) :
    WarmTail (V.older++(ColdWord.frame V).layout.blocks V.owner (q+1))
      V.u V.v (V.owner+(ColdWord.frame V).layout.width*(q+1)) k d := by
  let F := ColdWord.frame V
  let D := V.older++F.layout.blocks V.owner q
  let a := V.owner+F.layout.width*q
  have nD : D.length+1=a := by
    have ln := F.layout.blocks_len (a:=V.owner) le_rfl q
    have h := V.owner_at
    simp only [D,List.length_append,ln,a]
    omega
  have less : a<V.owner+F.layout.width*(q+1) := by
    rw [Nat.mul_succ]
    have h := F.layout.pos
    dsimp [a]
    omega
  let K := V.packed.shift (Q:=D) (List.prefix_append ..) (F.layout.width*q)
  let C := append_layout F B V.packed (Or.inr ⟨rfl,rfl⟩) q
  refine ⟨D,_,a,nD,V.base_in_older.trans (List.prefix_append ..),less,F.stableBlocks q,C,K,word,?_⟩
  change V.older++F.layout.blocks V.owner (q+1)=_
  rw [Layout.blocks,←List.append_assoc]
  congr 1
  change ((V.window++xRows V.u V.v V.owner V.start 0).map
    (mapRow (sh V.owner (a-V.owner))))=_
  rw [xRows,List.append_nil,show a-V.owner=F.layout.width*q by simp [a]]

def cloneStack {Q : Pat} {k d : ℕ} {hasX : Bool}
    (V : ColdWord Q k d) (B : Band V.older V.u V.v V.owner) (word : V.packed.word=[0])
    (root : WarmStack V.u V.v k d V.older V.owner 0 hasX) :
    ∀ q : ℕ, WarmStack V.u V.v k d (V.older++(ColdWord.frame V).layout.blocks V.owner q)
      (V.owner+(ColdWord.frame V).layout.width*q) q hasX
  | 0 => by simpa [Layout.blocks] using root
  | q+1 => .snoc (nthClone V B word q) (cloneStack V B word root q)

def cloneRun {Q : Pat} {k d : ℕ} (V : ColdWord Q k d) (B : Band V.older V.u V.v V.owner)
    (X : EndX V.older V.u V.v V.owner k d) (wX : X.packing.word=[0]) (word : V.packed.word=[0]) :
    ∀ q : ℕ, WarmRun V.u V.v k d (V.older++(ColdWord.frame V).layout.blocks V.owner q)
      (V.owner+(ColdWord.frame V).layout.width*q) q :=
  cloneStack V B word (.collar B X wX)

theorem outer_archive_run {Q : Pat} {k d : ℕ} {V : ColdWord Q k d} {S : Opened V}
    (m : ℕ) (B : Band V.older V.u V.v V.owner) (X : EndX V.older V.u V.v V.owner k d)
    (word : V.packed.word=[0]) (oldWord : X.packing.word=V.packed.word)
    (shape : S.older=V.older++(ColdWord.frame V).layout.blocks V.owner (2^(m+1)-1))
    (endAt : S.owner=V.owner+(ColdWord.frame V).layout.width*(2^(m+1)-1)) :
    ∃ n : ℕ, n+1=2^(m+1)-1 ∧ Nonempty (WarmRun V.u V.v k d S.older S.owner (n+1)) := by
  have h : 1<2^(m+1) := by rw [pow_succ]; have := Nat.two_pow_pos m; omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show 2^(m+1)-1≠0 by omega)
  refine ⟨n,hn.symm,?_⟩
  rw [shape,endAt,hn]
  exact ⟨cloneRun V B X (oldWord.trans word) word (n+1)⟩

theorem outer_seed_run {Q : Pat} {k d : ℕ} {V : ColdWord Q k d} {S : Opened V}
    (m : ℕ) (B : Band V.older V.u V.v V.owner) (one : B.rows.length=1)
    (word : V.packed.word=[0])
    (shape : S.older=V.older++(ColdWord.frame V).layout.blocks V.owner (2^(m+1)-1))
    (endAt : S.owner=V.owner+(ColdWord.frame V).layout.width*(2^(m+1)-1)) :
    ∃ n : ℕ, n+1=2^(m+1)-1 ∧ Nonempty (SeedRun V.u V.v k d S.older S.owner (n+1)) := by
  have h : 1<2^(m+1) := by rw [pow_succ]; have := Nat.two_pow_pos m; omega
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero (show 2^(m+1)-1≠0 by omega)
  refine ⟨n,hn.symm,?_⟩
  rw [shape,endAt,hn]
  exact ⟨cloneStack V B word (.seed B one) (n+1)⟩

end LogicUnity.CrossRepo.WideWarmArchiveRun

#print axioms LogicUnity.CrossRepo.WideWarmArchiveRun.outer_archive_run
