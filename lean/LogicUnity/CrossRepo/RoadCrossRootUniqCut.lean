import LogicUnity.CrossRepo.RoadCrossRootWriteTape

/-!
# CROSS-ROOT: small blocks written with pointer rows only

`cutW f` is a body of rank `ω^f` for every `f < ε₀`, a plain recursion on the notation: the digit
`ω^g` of `f` is one row with the forest for `g` above it. All its rows are pointer rows, so it is a
piece of a literal tape (`cutW_word`), and the reader of small letters reads it (`smallG_cutW`). It also
reads the blocks `cutOf f` (`smallG_cutOf`).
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
variable {T : ℕ → Pat} {G : O → O} {U V X P : Pat} {a x y : O} {c : Cnf} {w : Expr} {D E : Desc} {n : ℕ}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure (copies)
open Compose.Tm (Ex Sound pathLeaf pathLeaf_sound)

def cutW : ONote → Pat
  | .zero => []
  | .oadd g m r => product (copies 4 (layer 1 atomRows (cutW g)) m) (cutW r)

theorem cutW_block : ∀ f : ONote, f.NF → Block (cutW f) ((ω:O)^f.repr)
  | .zero, _ => by
    rw [cutW]
    change Block [] ((ω:O)^(0:O))
    rw [opow_zero]
    exact Product.unit
  | .oadd g m r, h => by
    have bg := cutW_block g h.fst
    have br := cutW_block r h.snd
    have a : Block atomRows ((ω:O)^(1:O)) := by rw [opow_one]; exact atom_block
    have b := Block.opow a bg (by decide)
    rw [← opow_mul,one_mul] at b
    have q := (copies_block b m).mul br
    rw [← opow_add] at q
    rw [cutW]
    exact q

/-! ## Reading them back -/

theorem toNote_some : ∀ {A : Compose.Tm}, A.Nf → A.val < ε₀ → (toNote A).isSome = true
  | .z, _, _ => rfl
  | .pw e r, h, l => by
    have le : e.val < ε₀ := ((right_le_opow _ one_lt_omega0).trans le_self_add).trans_lt l
    obtain ⟨a,ha⟩ := Option.isSome_iff_exists.mp (toNote_some h.1 le)
    obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp (toNote_some h.2.1 (le_add_self.trans_lt l))
    rw [toNote,ha,hb]; rfl
  | .ep f r, _, l => absurd l (not_lt.mpr
      ((epsilon_jump.normal.strictMono.monotone (zero_le (a:=f.repr))).trans le_self_add))

theorem note_lt (f : NONote) : f.repr < ε₀ := note_small f.1

theorem smallG_ex {f : NONote} (h : Ex (pathLeaf epsStep n) X) (b : Block X ((ω:O)^f.repr)) :
    smallG n X = some f := by
  obtain ⟨A,hA,r⟩ := h.get (pathLeaf_sound epsilon_jump n) (Nat.lt_succ_self _)
  have v := r.unique b
  obtain ⟨g,hg⟩ := Option.isSome_iff_exists.mp (toNote_some r.1 (v ▸ note_lt f))
  have e : smallG n X = some g := by rw [smallG,hA]; exact hg
  rw [e,note_inj ((toNote_repr hg).symm.trans v)]

variable {L : Pat → Option Compose.Tm}

theorem copies_ex (h : Ex L U) : ∀ k, Ex L (copies 4 U k)
  | 0 => .nil
  | k+1 => by rw [copies_step]; exact (copies_ex h k).mul h

theorem cutW_ex : ∀ f : ONote, Ex L (cutW f)
  | .zero => .nil
  | .oadd g m r => by
    rw [cutW]
    exact (copies_ex (Compose.Tm.atom_ex.power (cutW_ex g) (by decide)) m).mul (cutW_ex r)

theorem tower_ex : ∀ k, Ex L (smallTower k)
  | 0 => by rw [smallTower,sequence_zero]; exact Compose.Tm.atom_ex
  | k+1 => by
    rw [smallTower_step]
    exact (tower_ex k).self (List.length_pos_iff.mp (tower_len k))

theorem cutP_ex {S : ONote → Pat} {d : ONote} (hU : Ex L U) (ne : U ≠ []) (hS : ∀ z, Ex L (S z)) :
    ∀ z, Ex L (Calc.cutP S U d z)
  | .zero => .nil
  | .oadd g m r => by
    unfold Calc.cutP
    split
    · exact hS _
    · exact (copies_ex (hU.power (hS _) ne) m).mul (cutP_ex hU ne hS r)

theorem cutT_ex : ∀ k z, Ex L (Calc.cutT k z)
  | 0, _ => .nil
  | k+1, z => cutP_ex (tower_ex k) (List.length_pos_iff.mp (tower_len k)) (cutT_ex k) z

theorem smallG_cutW (f : NONote) (n : ℕ) : smallG n (cutW f.1) = some f :=
  smallG_ex (cutW_ex f.1) (cutW_block f.1 f.2)

theorem smallG_cutOf (f : NONote) (n : ℕ) : smallG n (cutOf f.1) = some f :=
  smallG_ex (cutT_ex _ _) (cutOf_spec f).1

/-! ## They are pointer words -/

/-- Pointers of a word whose first row has the number `n`. -/
def Bdd (n : ℕ) (s : Word) : Prop := ∀ k (h : k < s.length), 3 ≤ s[k] ∧ s[k] < n+k

theorem Bdd.append {s t : Word} (h : Bdd n s) (k : Bdd (n+s.length) t) : Bdd n (s++t) := by
  intro i hi
  by_cases l : i < s.length
  · rw [List.getElem_append_left l]; exact h i l
  · rw [List.getElem_append_right (not_lt.mp l)]
    have q := k (i-s.length) (by rw [List.length_append] at hi; omega)
    exact ⟨q.1,by have := q.2; omega⟩

theorem nodes_map {f : ℕ → ℕ} (h0 : f 0 = 0) (h1 : f 1 = 1) (h2 : f 2 = 2) :
    ∀ (s : Word) {n n' : ℕ}, (∀ k, k ≤ s.length → f (n+k) = n'+k) → (∀ p ∈ s, p ≠ 0 ∧ f p ≠ 0) →
      (nodes n s).map (mapRow f) = nodes n' (s.map f)
  | [], _, _, _, _ => rfl
  | p::s, n, n', h, z => by
    have a := h 0 (Nat.zero_le _)
    have b := h 1 (by simp)
    have q := z p List.mem_cons_self
    rw [nodes,List.map_cons,List.map_cons,nodes,nodes_map h0 h1 h2 s (n:=n+1) (n':=n'+1)
      (fun k l => by
        have := h (k+1) (by simpa using l)
        rw [show n+1+k = n+(k+1) by omega,this]; omega) fun p m => z p (List.mem_cons_of_mem _ m)]
    congr 1
    simp only [Nat.add_zero] at a
    simp [mapRow,nodeRow,q.1,q.2,h0,h1,h2,a,b]

/-- The rows are pointer rows, the first one with the number 4. -/
def Pw (X : Pat) : Prop := ∃ s : Word, X = nodes 4 s ∧ Bdd 4 s

theorem Pw.nil : Pw [] := ⟨[],rfl,fun _ h => absurd h (Nat.not_lt_zero _)⟩

theorem Pw.lay {p : ℕ} (hU : Pw U) (hV : Pw V) (h : p = 0 ∨ p ≤ 1 ∧ 0 < U.length) : Pw (layer p U V) := by
  obtain ⟨s,rfl,bs⟩ := hU
  obtain ⟨t,rfl,bt⟩ := hV
  rw [nodes_len] at h
  refine ⟨s ++ t.map (jump p s.length),?_,bs.append ?_⟩
  · rw [layer,nodes_len,nodes_append,relabel,nodes_map (n':=4+s.length)]
    · simp [jump,sh]
    · simp [jump,sh]
    · simp [jump,sh]
    · intro k _; simp only [jump,sh]; split_ifs <;> omega
    · intro q m
      obtain ⟨i,l,rfl⟩ := List.mem_iff_getElem.mp m
      have := bt i l
      refine ⟨by omega,?_⟩
      simp only [jump,sh]; split_ifs <;> omega
  · intro i l
    rw [List.length_map] at l
    have := bt i l
    rw [List.getElem_map]
    simp only [jump,sh]; split_ifs <;> omega

theorem Pw.mul (hU : Pw U) (hV : Pw V) : Pw (product U V) := by
  rw [← layer_mul]; exact hU.lay hV (.inl rfl)

theorem Pw.copies (h : Pw U) : ∀ k, Pw (copies 4 U k)
  | 0 => .nil
  | k+1 => by rw [copies_step]; exact (Pw.copies h k).mul h

theorem cutW_word : ∀ f : ONote, Pw (cutW f)
  | .zero => .nil
  | .oadd g m r => by
    rw [cutW]
    refine (Pw.copies (Pw.lay ⟨[3],rfl,?_⟩ (cutW_word g) (.inr ⟨le_rfl,by decide⟩)) m).mul (cutW_word r)
    intro k h
    obtain rfl : k = 0 := by simpa using h
    exact ⟨le_rfl,Nat.lt_succ_self 3⟩

theorem cutW_zero : cutW 0 = [] := rfl
theorem cutOf_zero : cutOf 0 = [] := rfl

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
