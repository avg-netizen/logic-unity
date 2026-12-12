import LogicUnity.CrossRepo.RawPointerWords
import LogicUnity.Lanes.AstraA2.Endpoint

/-! Arbitrary finite words of roots and links to one
distinguished initial owner have exact ranks. This also
calculates a crossed two-owner word, whose E children
fall into the single-owner family. -/
namespace LogicUnity.CrossRepo.RawSingleAnchorRanks

open Ordinal Order LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA
open LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA2.Layout
open LogicUnity.CrossRepo.RawNodeProjection RawPointerWords RawBLPWellFormed
open LogicUnity.CrossRepo.RawCallOrder

def edge (b : Layout) (link : Bool) : Layout where
  floor := max 3 b.floor
  width := b.width+1
  pos := by omega
  atRow j := b.atRow j++[nodeRow (if link then j else 0) (j+b.width)]
  len := by
    intro j fit
    simp only [List.length_append,List.length_singleton,b.len j (by omega)]
  bound := by
    intro j fit r hr x hx
    rcases List.mem_append.mp hr with old|last
    · have t := b.bound j (by omega) r old x hx
      omega
    · obtain rfl := List.mem_singleton.mp last
      cases link <;> simp [nodeRow,show j≠0 by omega] at hx <;> omega
  move := by
    intro a j d f k
    rw [List.map_append,b.move a j d (by omega) k,List.map_singleton]
    congr 2
    cases link with
    | false =>
      simp only [Bool.false_eq_true,if_false]
      have h := mapped_node (a:=a) (n:=j+b.width) (p:=0) (d:=d)
        (by omega) (by omega) (.inl rfl)
      rw [show sh a d 0=0 from if_pos (by omega),
        show sh a d (j+b.width)=(j+d)+b.width from
          (if_neg (by omega)).trans (by omega)] at h
      exact h
    | true =>
      simp only [if_true]
      have h := mapped_node (a:=a) (n:=j+b.width) (p:=j) (d:=d)
        (by omega) (by omega) (.inr (by omega))
      rw [show sh a d j=j+d from if_neg (by omega),
        show sh a d (j+b.width)=(j+d)+b.width from
          (if_neg (by omega)).trans (by omega)] at h
      exact h

theorem stable_node {P : Pat} (b : base<+:P) (st : Stable P) {p n : ℕ}
    (allow : p=0 ∨ 3≤ p) : Stable (P++[nodeRow p n]) := by
  intro D r mem awake
  rcases List.mem_append.mp mem with old|last
  · rw [List.append_assoc]
    exact st _ r old awake
  obtain rfl := List.mem_singleton.mp last
  rcases allow with rfl|ge
  · have pref : base<+:(P++[nodeRow 0 n])++D :=
      b.trans ((List.prefix_append ..).trans (List.prefix_append ..))
    obtain ⟨T,eq⟩ := pref
    apply triv_root
    rw [←eq]
    rfl
  · simp [nodeRow,show p≠0 by omega,suitable] at awake

theorem edge_root_adds {b : Layout} {v : O} (h : b.Adds v) :
    (edge b false).Adds (v+1) := by
  intro R α a addr stable rank
  have ⟨preV,preR⟩ := h addr stable rank
  let U := (base++R)++b.atRow a
  have bU : base<+:U := (List.prefix_append ..).trans (List.prefix_append ..)
  have shape : (base++R)++(edge b false).atRow a=U++[nodeRow 0 (a+b.width)] := by
    simp only [edge,U,Bool.false_eq_true,if_false,List.append_assoc]
  rw [shape]
  refine ⟨stable_node bU preV (.inl rfl),?_⟩
  have c : case (U++[nodeRow 0 (a+b.width)])=.successor := by
    obtain ⟨D,e⟩ := bU
    rw [←e,case_node,if_pos rfl]
  rw [←add_assoc]
  exact .succ c (by simpa only [List.dropLast_concat] using preR)

theorem edge_link_adds {b : Layout} (floor : b.floor≤3) {v : O} (h : b.Adds v) :
    (edge b true).Adds (v*ω) := by
  intro R α a addr stable rank
  have ⟨preV,_⟩ := h addr stable rank
  have a3 : 3≤ a := by simp [base] at addr; omega
  let U := (base++R)++b.atRow a
  have bU : base<+:U := (List.prefix_append ..).trans (List.prefix_append ..)
  have shape : (base++R)++(edge b true).atRow a=U++[nodeRow a (a+b.width)] := by
    simp only [edge,U,if_true,List.append_assoc]
  rw [shape]
  refine ⟨stable_node bU preV (.inr a3),?_⟩
  have c : case (U++[nodeRow a (a+b.width)])=.limit :=
    RawCompleteReduction.terminal_limit bU a3
  rw [←Layout.dyadic_mul]
  exact .lim _ _ c (fun m=>b.E_leaf addr (floor.trans a3) a3 _ _) fun m=>
    (b.adds_blocks h addr (floor.trans a3) stable rank (2^(m+1))).2

def flat : List Bool→Layout
  | [] => rootLayout
  | bit::s => edge (flat s) bit

noncomputable def flatValue : List Bool→O
  | [] => 1
  | false::s => flatValue s+1
  | true::s => flatValue s*ω

theorem flat_floor (s : List Bool) : (flat s).floor=3 := by
  induction s with
  | nil => rfl
  | cons x s ih => simp [flat,edge,ih]

theorem flat_adds (s : List Bool) : (flat s).Adds (flatValue s) := by
  induction s with
  | nil =>
    intro R α a addr st rk
    simpa only [flat,flatValue,opow_zero] using root_adds addr st rk
  | cons x s ih =>
    cases x with
    | false => exact edge_root_adds ih
    | true => exact edge_link_adds (flat_floor s).le ih

def pairs : ℕ→List Bool
  | 0 => []
  | n+1 => true::false::pairs n

def letters : ℕ→Word
  | 0 => []
  | n+1 => letters n++[0,3]

theorem letters_len (n : ℕ) : (letters n).length=2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [letters,List.length_append,List.length_cons,List.length_nil,ih]; omega

theorem pair_width (n : ℕ) : (flat (pairs n)).width=1+2*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pairs,flat,edge,ih]; omega

theorem pair_rows (n : ℕ) : (flat (pairs n)).atRow 3=nodes 3 (0::letters n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [pairs,flat,edge,if_true,Bool.false_eq_true,if_false,
      pair_width,ih,letters,←List.cons_append,nodes_append,letters_len,nodes]
    simp only [Nat.add_assoc,List.append_assoc,List.singleton_append]

theorem add_one_mul_omega (β : O) : (ω^β+1)*ω=ω^(β+1) := by
  rw [opow_add_one]
  apply le_antisymm
  · have one : 1≤ω^β := Order.one_le_iff_pos.2 (opow_pos β omega0_pos)
    have bound : ω^β+1≤ω^β*(2:O) := by
      rw [show (2:O)=1+1 by norm_num,mul_add,mul_one]
      exact (add_le_add_iff_left _).2 one
    calc
      _ ≤ (ω^β*2)*ω := mul_le_mul_left bound ω
      _ = _ := by rw [mul_assoc,show (2:O)*ω=ω from natCast_mul_omega0 (n:=2) (by decide)]
  · exact mul_le_mul_left (le_add_right le_rfl) ω

theorem pair_value (n : ℕ) : flatValue (pairs n)=ω^(n:O) := by
  induction n with
  | zero => simp [pairs,flatValue]
  | succ n ih => simp only [pairs,flatValue,ih,add_one_mul_omega,Nat.cast_succ]

theorem letters_blocks (n : ℕ) : RawPointerWords.blocks 4 [0,3] n=letters n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [RawPointerWords.blocks,letters,ih,sh]

def crossed : Pat := encode [0,0,3,4]

theorem crossed_children (m : ℕ) :
    E crossed (m+1)=some (base++(flat (pairs (2^(m+1)))).atRow 3) := by
  have allowed : Allowed [0,0,3,4] := by
    intro j fit
    have c : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by simp at fit; omega
    rcases c with rfl|rfl|rfl|rfl <;> simp
  have q := word_move allowed m
  have c : case crossed=.limit := by decide
  change rawStep crossed m=(step [0,0,3,4] m).map encode at q
  rw [rawStep,c] at q
  change E crossed (m+1)=(step [0,0,3,4] m).map encode at q
  rw [q]
  have z : step [0,0,3,4] m=some (0::RawPointerWords.blocks 4 [0,3] (2^(m+1))) := rfl
  rw [z,Option.map_some,pair_rows,letters_blocks]
  rfl

theorem crossed_rank : HasRankRaw crossed (ω^ω) := by
  have expSup : (⨆ m : ℕ, ((2^(m+1) : ℕ) : O))=ω := by
    simpa only [zero_add,one_mul] using Layout.dyadic_mul 0 (1:O)
  have value : (⨆ m : ℕ, ω^(((2^(m+1) : ℕ) : O)))=ω^ω := by
    rw [←(isNormal_opow one_lt_omega0).map_iSup Ordinal.bddAbove_of_small,expSup]
  rw [←value]
  refine .lim _ _ (by decide) crossed_children (fun m=>?_ )
  have rank0 : HasRankRaw (base++[]) 0 := .zero rfl
  have stable0 : Stable (base++[]) := stable_of_local (by decide)
  have h := ((flat_adds (pairs (2^(m+1)))) (show (base++([]:Pat)).length+1=3 from rfl) stable0 rank0).2
  simpa only [List.append_nil,zero_add,pair_value] using h

end LogicUnity.CrossRepo.RawSingleAnchorRanks

#print axioms LogicUnity.CrossRepo.RawSingleAnchorRanks.flat_adds
#print axioms LogicUnity.CrossRepo.RawSingleAnchorRanks.crossed_rank
