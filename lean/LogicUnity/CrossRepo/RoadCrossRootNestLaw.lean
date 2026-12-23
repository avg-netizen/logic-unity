import LogicUnity.CrossRepo.RoadCrossRootOverStep

/-!
# CROSS-ROOT: a pointer into a closed row nested in the last closed word

The word `A`, then `B B'` closed, then all closed, then a row that points to the cut between `B` and
`B'`. The copies hold rows that point to the start of `A`, so they act on contents: `OpS` is the class
of such pieces, closed under appending words, closing the outer word, and closing the piece
(`OpS.star`). `Moves.nest`: the rank is that of the word `A B B'` with a letter of rank
`ω^(ω^ω)`.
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
variable {A B B' S T : ℕ → Pat} {V W : ℕ → ℕ → Pat} {f g g' h u : O → O} {Φ Ψ : (O → O) → O → O}
  {P U : Pat} {r x y z e e' : O}

/-- The content `S` followed by a piece that may point to its start. -/
def appS (S : ℕ → Pat) (V : ℕ → ℕ → Pat) (i : ℕ) : Pat := S i ++ V i (i+(S i).length)

/-- A piece that acts on the content before it. -/
structure OpS (V : ℕ → ℕ → Pat) (Φ : (O → O) → O → O) : Prop where
  pos : ∀ {i j}, 4 < i → i < j → 0 < (V i j).length
  shift : ∀ {i j c}, 4 < i → i < j → 4 < c → c ≤ j → ∀ d, liftAt c d (V i j) = V (sh c d i) (j+d)
  run : ∀ {S f}, Moves S f → Moves (appS S V) (Φ f)

theorem appS_seg (s : Segment S) (p : ∀ {i j c}, 4 < i → i < j → 4 < c → c ≤ j → ∀ d,
    liftAt c d (V i j) = V (sh c d i) (j+d)) : Segment (appS S V) := by
  refine ⟨fun j h => ?_,fun j h c hc cj d => ?_⟩
  · obtain ⟨R,e⟩ := s.head j h
    exact ⟨R ++ _,by rw [appS,e]; rfl⟩
  · have q := s.pos h
    rw [appS,lift_append,s.shift j h c hc cj d,p h (by omega) hc (by omega),appS,len_shift s h,sh,
      if_neg (by omega)]
    congr 2
    omega

def wordS (B : ℕ → Pat) : ℕ → ℕ → Pat := fun _ j => B j
def cloS : ℕ → ℕ → Pat := fun i j => [nodeRow i j]
def compS (V W : ℕ → ℕ → Pat) : ℕ → ℕ → Pat := fun i j => V i j ++ W i (j+(V i j).length)
def starS (V : ℕ → ℕ → Pat) : ℕ → ℕ → Pat := fun i j => V i j ++ [nodeRow j (j+(V i j).length)]

/-- The limit of the iterates of an action on contents. -/
noncomputable def starF (Φ : (O → O) → O → O) (f : O → O) (r : O) : O := ⨆ n : ℕ, (Φ^[2^(n+1)] f) r

theorem OpS.word (b : Moves B g) : OpS (wordS B) (fun f => g ∘ f) :=
  ⟨fun h l => b.seg.pos (by omega),fun h l hc cj d => b.seg.shift _ (by omega) _ hc cj d,
    fun a => a.two b⟩

theorem OpS.clo : OpS cloS limF :=
  ⟨fun _ _ => Nat.succ_pos _,fun h l hc cj d => lift_row (by omega) (by omega) cj,fun a => a.cap⟩

theorem appS_comp (S : ℕ → Pat) (V W : ℕ → ℕ → Pat) : appS S (compS V W) = appS (appS S V) W := by
  funext i
  simp only [appS,compS,List.length_append,List.append_assoc,Nat.add_assoc]

theorem OpS.comp (a : OpS V Φ) (b : OpS W Ψ) : OpS (compS V W) (fun f => Ψ (Φ f)) := by
  refine ⟨fun h l => ?_,fun {i j c} h l hc cj d => ?_,fun m => by rw [appS_comp]; exact b.run (a.run m)⟩
  · rw [compS,List.length_append]; exact Nat.add_pos_left (a.pos h l) _
  · have s := a.shift h l hc cj d
    have len : (V (sh c d i) (j+d)).length = (V i j).length := by rw [← s,Above.lift_len]
    rw [compS,compS,lift_append,s,b.shift h (by omega) hc (by omega),len]
    congr 2
    omega

theorem OpS.times (a : OpS V Φ) (m : Moves S f) (l : 0 < P.length) : ∀ n : ℕ,
    ∃ T, Moves T (Φ^[n] f) ∧ Product.sequence (P ++ S (slot P)) (V (slot P) (slot (P ++ S (slot P)))) n =
      P ++ T (slot P)
  | 0 => ⟨S,m,sequence_zero _ _⟩
  | n+1 => by
    obtain ⟨T,mT,e⟩ := a.times m l n
    refine ⟨appS T V,by rw [Function.iterate_succ_apply']; exact a.run mT,?_⟩
    have h4 := slot_gt l
    have p := m.seg.pos h4
    have q := sequence_slot (P ++ S (slot P)) (V (slot P) (slot (P ++ S (slot P)))) n
    rw [e,slot_add,slot_add] at q
    rw [sequence_step,e,slot_add,a.shift h4 (by omega) (by omega) le_rfl,sh,if_pos (by omega),appS,
      List.append_assoc,q]

theorem OpS.star (a : OpS V Φ) : OpS (starS V) (starF Φ) := by
  have shift : ∀ {i j c}, 4 < i → i < j → 4 < c → c ≤ j → ∀ d,
      liftAt c d (starS V i j) = starS V (sh c d i) (j+d) := by
    intro i j c h l hc cj d
    have s := a.shift h l hc cj d
    have len : (V (sh c d i) (j+d)).length = (V i j).length := by rw [← s,Above.lift_len]
    have r := lift_row (s:=c) (d:=d) (i:=j) (j:=j+(V i j).length) (by omega) (by omega) (by omega)
    have sj : sh c d j = j+d := by rw [sh,if_neg (by omega)]
    rw [starS,starS,lift_append,s,r,len,sj,show j+(V i j).length+d = j+d+(V i j).length by omega]
  refine ⟨fun _ _ => by rw [starS,List.length_append]; exact Nat.succ_pos _,shift,fun {S f} m => ?_⟩
  have it : ∀ n : ℕ, ∃ T, Moves T (Φ^[n] f) := fun n => by
    induction n with
    | zero => exact ⟨S,m⟩
    | succ n ih =>
      obtain ⟨T,h⟩ := ih
      exact ⟨_,by rw [Function.iterate_succ_apply']; exact a.run h⟩
  refine ⟨appS_seg m.seg shift,fun _ _ h => Ordinal.iSup_le fun n => ?_,fun r => ?_,fun P r hP l e => ?_⟩
  · obtain ⟨T,t⟩ := it (2^(n+1))
    exact (t.mono h).trans (Ordinal.le_iSup (fun n : ℕ => (Φ^[2^(n+1)] f) _) n)
  · obtain ⟨T,t⟩ := it (2^(0+1))
    exact (t.le r).trans (Ordinal.le_iSup (fun n : ℕ => (Φ^[2^(n+1)] f) r) 0)
  · have h4 := slot_gt l
    have p := m.seg.pos h4
    have rk : ∀ n : ℕ, Block (Product.sequence (P ++ S (slot P))
        (V (slot P) (slot (P ++ S (slot P)))) n) ((Φ^[n] f) r) ∧
        (ω:O)^((Φ^[n] f) r) = (Φ^[n] f) r := fun n => by
      obtain ⟨T,t,e'⟩ := a.times (P:=P) m l n
      rw [e']
      exact t.run hP l e
    have one := (rk 1).1
    rw [seq_one] at one
    have c := Block.close one (a.pos h4 (by rw [slot_add]; omega)) fun n => (rk (2^(n+1))).1
    refine ⟨?_,eps_sup fun n => (rk (2^(n+1))).2⟩
    have c : Block _ (starF Φ f r) := c
    convert c using 1
    rw [appS,starS,closeAt]
    simp only [slot_add,List.append_assoc,List.length_append,Nat.add_assoc]

/-! ## The nested pointer row -/

/-- The word, closed twice, with the row that points to the cut of the inner closed word. -/
def nestS (A B B' : ℕ → Pat) (i : ℕ) : Pat :=
  let j := i+(A i).length
  let k := j+(B j).length
  let l := k+(B' k).length
  A i ++ B j ++ (B' k ++ [nodeRow j l] ++ [nodeRow i (l+1)]) ++ [nodeRow k (l+2)]

/-- The piece after `n` copies. -/
def nestX (B B' : ℕ → Pat) : ℕ → ℕ → ℕ → Pat
  | 0 => wordS B
  | n+1 => compS (starS (compS (nestX B B' n) (wordS B'))) cloS

noncomputable def nestF (g g' : O → O) : ℕ → (O → O) → O → O
  | 0 => fun f => g ∘ f
  | n+1 => fun f => limF (starF (fun f => g' ∘ nestF g g' n f) f)

theorem nest_op (b : Moves B g) (b' : Moves B' g') : ∀ n, OpS (nestX B B' n) (nestF g g' n)
  | 0 => OpS.word b
  | n+1 => (((nest_op b b' n).comp (OpS.word b')).star).comp OpS.clo

theorem nest_seq (a : Segment A) (b : Moves B g) (b' : Moves B' g') (l : 0 < P.length) :
    let i := slot P
    let j := i+(A i).length
    let k := j+(B j).length
    let l := k+(B' k).length
    ∀ n : ℕ, Product.sequence (P ++ (A i ++ B j)) (B' k ++ [nodeRow j l] ++ [nodeRow i (l+1)]) n =
      P ++ appS A (nestX B B' n) i := by
  intro i j k l n
  have h4 : 4 < i := slot_gt (by assumption)
  have hj : i+(A i).length = j := rfl
  have hk : j+(B j).length = k := rfl
  have hl : k+(B' k).length = l := rfl
  have pa := a.pos h4
  have pb := b.seg.pos (j:=j) (by omega)
  have sk : slot (P ++ (A i ++ B j)) = k := by
    rw [slot_add,List.length_append]; omega
  induction n with
  | zero => rw [sequence_zero]; rfl
  | succ n ih =>
    have q := sequence_slot (P ++ (A i ++ B j)) (B' k ++ [nodeRow j l] ++ [nodeRow i (l+1)]) n
    rw [ih,sk,slot_add,appS,List.length_append] at q
    rw [hj] at q
    rw [sequence_step,ih,sk]
    set D := (B' k ++ [nodeRow j l] ++ [nodeRow i (l+1)]).length*n with hD
    have pos : j+(nestX B B' n i j).length = k+D := by omega
    have len : (B' (k+D)).length = (B' k).length := len_shift b'.seg (by omega) D
    rw [lift_append,lift_append,b'.seg.shift k (by omega) k (by omega) le_rfl D,
      lift_row (by omega) (by omega) (by omega),lift_row (by omega) (by omega) (by omega),sh,sh,
      if_pos (by omega),if_pos (by omega)]
    simp only [appS,nestX,compS,starS,wordS,cloS,List.append_assoc,List.length_append,
      List.length_singleton]
    rw [hj]
    change _ = P ++ (A i ++ (nestX B B' n i j ++ (B' (j+(nestX B B' n i j).length) ++ _)))
    rw [pos,len]
    congr 5
    · congr 2
      omega
    · congr 2
      omega

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
