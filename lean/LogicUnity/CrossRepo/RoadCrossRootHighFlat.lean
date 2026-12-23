import LogicUnity.CrossRepo.RoadCrossRootHighRow

/-!
# CROSS-ROOT: the layout of the row at every depth

`high_flat`: the rows of `highS` written out: the word, the closing rows, the pointer. `stA w i j` is the
slot where `w i` starts if `w 0` starts at `j`; `flA` lists these slots.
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
variable {k N : ℕ} {rs : List ℕ} {i j c : ℕ} {f g h : O → O} {w w' : ℕ → ℕ → Pat} {b : ℕ → Pat}
  {a : ℕ → O → O}

theorem two_assoc (A B C : ℕ → Pat) : Calc.two (Calc.two A B) C = Calc.two A (Calc.two B C) := by
  funext j
  simp only [Calc.two,List.length_append,List.append_assoc,Nat.add_assoc]

theorem wdsS_cons (w : ℕ → ℕ → Pat) : ∀ m, wdsS w (m+1) = Calc.two (w 0) (wdsS (fun j => w (j+1)) m)
  | 0 => rfl
  | m+1 => by rw [wdsS,wdsS_cons w m,two_assoc]; rfl

theorem wds_cons (a : ℕ → O → O) : ∀ m, wds a (m+1) = wds (fun j => a (j+1)) m ∘ a 0
  | 0 => rfl
  | m+1 => by rw [wds,wds_cons a m]; rfl

theorem wds_moves' : ∀ m, (∀ j, j ≤ m → Moves (w j) (a j)) → Moves (wdsS w m) (wds a m)
  | 0, h => h 0 le_rfl
  | m+1, h => (wds_moves' m fun j l => h j (l.trans (Nat.le_succ m))).two (h (m+1) le_rfl)

def stA (w : ℕ → ℕ → Pat) : ℕ → ℕ → ℕ
  | 0, j => j
  | i+1, j => j+(wdsS w i j).length

theorem stA_cons (w : ℕ → ℕ → Pat) (j : ℕ) : ∀ i, stA w (i+1) j =
    stA (fun j => w (j+1)) i (j+(w 0 j).length)
  | 0 => rfl
  | i+1 => by rw [stA,wdsS_cons,stA,Calc.two,List.length_append,Nat.add_assoc]

/-- The slots of `w 0, ..., w m`. -/
def flA : (ℕ → ℕ → Pat) → ℕ → ℕ → List ℕ
  | _, 0, j => [j]
  | w, m+1, j => j :: flA (fun j => w (j+1)) m (j+(w 0 j).length)

theorem flA_snoc : ∀ (m : ℕ) (w : ℕ → ℕ → Pat) (j : ℕ), flA w (m+1) j = flA w m j ++ [stA w (m+1) j]
  | 0, w, j => rfl
  | m+1, w, j => by
    rw [flA,flA_snoc m,flA,stA_cons w j (m+1)]; rfl

theorem flA_length : ∀ (m : ℕ) (w : ℕ → ℕ → Pat) (j : ℕ), (flA w m j).length = m+1
  | 0, _, _ => rfl
  | m+1, w, j => by rw [flA,List.length_cons,flA_length m]

theorem flA_ge : ∀ (m : ℕ) (w : ℕ → ℕ → Pat) (j : ℕ), ∀ s ∈ flA w m j, j ≤ s
  | 0, _, _, _, h => by rw [List.mem_singleton.mp h]
  | m+1, w, j, s, h => by
    rcases List.mem_cons.mp h with rfl|h
    · exact le_rfl
    · exact (Nat.le_add_right _ _).trans (flA_ge m _ _ s h)

theorem dnP_flat (j : ℕ) : ∀ (k : ℕ) (V : Pc), dnP w (k+1) V [] j =
    wdsS w k j ++ V (flA w k j).reverse (stA w (k+1) j)
  | 0, V => rfl
  | k+1, V => by
    rw [dnP,dnP_flat j k,app,flA_snoc,List.reverse_append,wdsS,Calc.two,wordP,stA,stA,wdsS,Calc.two,
      List.length_append,Nat.add_assoc,List.append_assoc]
    rfl

/-- **The rows.** -/
theorem high_flat (w : ℕ → ℕ → Pat) (b : ℕ → Pat) (N j : ℕ) : highS w b N j =
    Calc.two (wdsS w (N+1)) b j ++
      zr (flA w (N+1) j).reverse (j+(Calc.two (wdsS w (N+1)) b j).length) ++
      [nodeRow (stA w (N+2) j) (j+(Calc.two (wdsS w (N+1)) b j).length+(N+2))] := by
  have zl : ∀ (l : List ℕ) (n : ℕ), (zr l n).length = l.length := fun l => by
    induction l with
    | nil => intro n; rfl
    | cons r l ih => intro n; rw [zr,List.length_cons,ih,List.length_cons]
  rw [highS,dnP_flat,flA_snoc]
  simp only [hiP,ncl,tailQ,wordP,List.reverse_append,List.reverse_cons,List.reverse_nil,List.nil_append,
    List.singleton_append,List.length_append,zl,List.length_cons,List.length_reverse,flA_length,
    Calc.two,wdsS,stA,List.append_assoc,Nat.add_assoc]

/-! ## The tower as a note -/

def towO : ℕ → ONote
  | 0 => .oadd (.oadd 1 1 0) 1 0
  | n+1 => .oadd (towO n) 1 0

theorem towO_nf : ∀ n, (towO n).NF
  | 0 => .oadd (inferInstanceAs (ONote.NF (.oadd 1 1 0))) 1 ONote.NFBelow.zero
  | n+1 => .oadd (towO_nf n) 1 ONote.NFBelow.zero

def towN (n : ℕ) : NONote := ⟨towO n,towO_nf n⟩

theorem twr_pow : ∀ (n : ℕ) (y : O), twr n ((ω:O)^y) = (ω:O)^(twr n y)
  | 0, _ => rfl
  | n+1, y => twr_pow n _

theorem towN_repr : ∀ n, (towN n).repr = twr n ((ω:O)^(ω:O))
  | 0 => by
    change ONote.repr (.oadd (.oadd 1 1 0) 1 0) = (ω:O)^(ω:O)
    simp [ONote.repr]
  | n+1 => by
    have h : (towO n).repr = twr n ((ω:O)^(ω:O)) := towN_repr n
    change ONote.repr (.oadd (towO n) 1 0) = twr n ((ω:O)^((ω:O)^(ω:O)))
    rw [twr_pow,← h]
    simp [ONote.repr]

theorem towN_ne (n : ℕ) : towN n ≠ 0 := fun h => by
  have q := congrArg (fun x : NONote => x.1) h
  cases n <;> exact absurd q (by simp [towN,towO])

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
