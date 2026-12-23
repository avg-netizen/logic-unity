import LogicUnity.CrossRepo.RoadCrossRootWqoWwri
/-!
# CROSS-ROOT: the wider class of tapes is decidable

`WideT U`: some block of the wider class has the rows `U` and an exponent.
* `Bl.found`: such a block can be replaced by one with the same rows and exponent in the finite list `gen n M d`, with the bounds `n`, `M`, `d` read off `U`.
* **`rdX_iff`**: the program `rdX` returns the exponent `t` of `U` exactly if a block with the rows `U` has the exponent `t`. So `WideT` is decidable,
  also on tapes that are not legal.
* **`canX_iff`**: two tapes of the class have the same rank if and only if the program `canX` gives the same canonical tape; `cmpX_lt` compares.
The search is finite, but it is not a usable program: it runs through all trees below the bounds.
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
open LogicUnity.CrossRepo.RoadCrossRoot.Compose.Tm (eps_fix lt_by_head)
open LogicUnity.CrossRepo.RoadCrossRoot.Compose (Te)
open LogicUnity.CrossRepo RawFrozenSuffixCopy RawIsolatedProduct
namespace Wide
variable {x y s r z : O} {i j n M d : ℕ} {U V W X P : Pat} {a b p q : At} {c e t : Tm} {k k' : SK} {A B : Bl}

/-! ## Smaller tapes -/

def rwt (r : Row × ℕ) : ℕ := r.2 + r.1.length + r.1.sum
def Fits (M : ℕ) (U : Pat) : Prop := ∀ r ∈ U, rwt r ≤ M
/-- `V` is not longer than `U`, and its rows are bounded by the rows of `U`. -/
def Bel (V U : Pat) : Prop := V.length ≤ U.length ∧ ∀ M, Fits M U → Fits M V

theorem Bel.refl (U : Pat) : Bel U U := ⟨le_rfl,fun _ h => h⟩
theorem Bel.trans (h : Bel U V) (g : Bel V W) : Bel U W := ⟨h.1.trans g.1,fun M m => h.2 M (g.2 M m)⟩
theorem bel_left (U V : Pat) : Bel U (U ++ V) := ⟨by simp,fun _ h r m => h r (List.mem_append_left _ m)⟩
theorem bel_right (U V : Pat) : Bel V (U ++ V) := ⟨by simp,fun _ h r m => h r (List.mem_append_right _ m)⟩

theorem sum_map {f : ℕ → ℕ} (hf : ∀ x, x ≤ f x) : ∀ l : List ℕ, l.sum ≤ (l.map f).sum
  | [] => le_rfl
  | x::l => by rw [List.map_cons,List.sum_cons,List.sum_cons]; exact Nat.add_le_add (hf x) (sum_map hf l)
theorem bel_map {f : ℕ → ℕ} (hf : ∀ x, x ≤ f x) (U : Pat) : Bel U (U.map (mapRow f)) := by
  refine ⟨by simp,fun M h r m => le_trans ?_ (h _ (List.mem_map_of_mem m))⟩
  change r.2 + r.1.length + r.1.sum ≤ r.2 + (r.1.map f).length + (r.1.map f).sum
  rw [List.length_map]
  exact Nat.add_le_add_left (sum_map hf _) _
theorem sh_le (a d x : ℕ) : x ≤ sh a d x := by unfold sh; split_ifs <;> omega
theorem jump_le (a d x : ℕ) : x ≤ Product.jump a d x := by
  unfold Product.jump; split_ifs
  · omega
  · exact sh_le _ _ _
theorem bel_relabel (p d : ℕ) (U : Pat) : Bel U (relabel p d U) := bel_map (jump_le p d) U

theorem mul_l (U V : Pat) : Bel U (product U V) := bel_left _ _
theorem mul_r (U V : Pat) : Bel V (product U V) := (bel_map (sh_le 4 U.length) V).trans (bel_right _ _)
theorem pow_l (U V : Pat) : Bel U (layer 1 U V) := bel_left _ _
theorem pow_r (U V : Pat) : Bel V (layer 1 U V) := (bel_relabel _ _ V).trans (bel_right _ _)
theorem slf_l (U : Pat) : Bel U (Calc.ready U) := bel_left _ _
theorem stub_l (U : Pat) : Bel U (innRows U) := by
  unfold innRows closeAt
  exact ((bel_left _ _).trans (bel_left _ _)).trans (bel_left _ _)
theorem mul_len (U V : Pat) : (product U V).length = U.length + V.length := by simp [product,Above.liftAt]
theorem pow_len (U V : Pat) : (layer 1 U V).length = U.length + V.length := by simp [layer,relabel]
theorem slf_len (U : Pat) : (Calc.ready U).length = U.length + 1 := by simp [Calc.ready]
theorem stub_len (U : Pat) : U.length < (innRows U).length := by unfold innRows closeAt; simp

theorem ins_all (i : ℕ) (P Q : Pat) (j : ℕ) : (Bel P (stp i P Q j) ∧ Bel Q (stp i P Q j)) ∧ P.length + Q.length + i + 2 ≤ (stp i P Q j).length := by
  obtain ⟨M,lM,r⟩ := inscribe_rows P Q (lifted epsStep i) j
  have l := lifted_len epsStep j i
  have l2 : (epsStep j).length = 2 := rfl
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [stp,r]
    exact (((bel_relabel _ _ P).trans (bel_left _ _)).trans (bel_right _ _)).trans (bel_right _ _)
  · rw [stp,r]
    exact (((bel_relabel _ _ Q).trans (bel_right _ _)).trans (bel_right _ _)).trans (bel_right _ _)
  · rw [stp,r]
    simp only [List.length_append,relabel_len,lM]
    omega

theorem St.pos (s : St) (j : ℕ) : 0 < (s.step j).length := by
  cases s with
  | eps => rw [St.step]; exact Nat.zero_lt_two
  | ins i p q => rw [St.step]; exact stp_pos _ _ _ _

theorem mkw_den (w : Ww) (p : List Dir) (v j : ℕ) : ∃ R, (Ww.mk w p v).den j = w.den j ++ R ∧ ((w.dS p).isSome = true → R.length = v+1) := by
  rw [Ww.den]
  split_ifs with h
  · exact ⟨_,rfl,fun _ => rowsTo_length _ _ _⟩
  · exact ⟨[],(List.append_nil _).symm,fun q => absurd q h⟩

theorem Ww.pos : ∀ (w : Ww) (j : ℕ), 0 < (w.den j).length
  | .st s, j => by rw [Ww.den]; exact s.pos j
  | .cat a b, j => by rw [Ww.den,two,List.length_append]; exact Nat.add_pos_left (a.pos j) _
  | .cp a, j => by rw [Ww.den,capStep,List.length_append]; exact Nat.add_pos_left (a.pos j) _
  | .ov a X, j => by rw [Ww.den,Product.placed,List.length_append]; exact Nat.add_pos_left (a.pos j) _
  | .mk a p v, j => by
    obtain ⟨R,e,_⟩ := mkw_den a p v j
    rw [e,List.length_append]; exact Nat.add_pos_left (a.pos j) _

theorem Bl.has_bel : ∀ (A : Bl) {X : Pat}, A.has X = true → Bel X A.rows
  | .leaf U, X, h => by simp only [Bl.has] at h; rw [← of_decide_eq_true h]; exact .refl _
  | .stub U, X, h => by simp only [Bl.has] at h; rw [← of_decide_eq_true h]; exact .refl _
  | .row _ _, X, h => by simp only [Bl.has] at h; rw [← of_decide_eq_true h]; exact .refl _
  | .big _ _ _, X, h => by simp only [Bl.has] at h; rw [← of_decide_eq_true h]; exact .refl _
  | .slf A, X, h => by
    rw [Bl.has,Bool.or_eq_true] at h
    rcases h with h|h
    · rw [← of_decide_eq_true h]; exact .refl _
    · rw [Bl.rows]; exact (A.has_bel h).trans (slf_l _)
  | .mul A B, X, h => by
    rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true] at h
    rcases h with h|h|h
    · rw [← of_decide_eq_true h]; exact .refl _
    · rw [Bl.rows]; exact (A.has_bel h).trans (mul_l _ _)
    · rw [Bl.rows]; exact (B.has_bel h).trans (mul_r _ _)
  | .pow A B, X, h => by
    rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true] at h
    rcases h with h|h|h
    · rw [← of_decide_eq_true h]; exact .refl _
    · rw [Bl.rows]; exact (A.has_bel h).trans (pow_l _ _)
    · rw [Bl.rows]; exact (B.has_bel h).trans (pow_r _ _)

theorem St.has_bel {s : St} (h : s.has X = true) (j : ℕ) : Bel X (s.step j) := by
  cases s with
  | eps => rw [St.has] at h; cases h
  | ins i p q =>
    rw [St.has,Bool.or_eq_true] at h
    rw [St.step]
    rcases h with h|h
    · rw [← of_decide_eq_true h]; exact (ins_all i _ _ j).1.1
    · rw [← of_decide_eq_true h]; exact (ins_all i _ _ j).1.2

theorem Ww.has_bel : ∀ (w : Ww) {X : Pat}, w.has X = true → ∀ j, Bel X (w.den j)
  | .st s, X, h, j => by rw [Ww.has] at h; rw [Ww.den]; exact St.has_bel h j
  | .cat a b, X, h, j => by
    rw [Ww.has,Bool.or_eq_true] at h
    rw [Ww.den,two]
    rcases h with h|h
    · exact (a.has_bel h j).trans (bel_left _ _)
    · exact (b.has_bel h _).trans (bel_right _ _)
  | .cp a, X, h, j => by rw [Ww.has] at h; rw [Ww.den,capStep]; exact (a.has_bel h j).trans (bel_left _ _)
  | .ov a Y, X, h, j => by
    rw [Ww.has,Bool.or_eq_true] at h
    rw [Ww.den,Product.placed]
    rcases h with h|h
    · exact (a.has_bel h j).trans (bel_left _ _)
    · exact ((Y.has_bel h).trans (bel_relabel _ _ _)).trans (bel_right _ _)
  | .mk a p v, X, h, j => by
    rw [Ww.has] at h
    obtain ⟨R,e,_⟩ := mkw_den a p v j
    rw [e]; exact (a.has_bel h j).trans (bel_left _ _)

theorem Ww.hit_has {w : Ww} (h : w.hit X = true) : w.has X = true := by
  cases w with
  | st _ => simp [Ww.hit] at h
  | cat _ _ => simp [Ww.hit] at h
  | cp a => rw [Ww.hit] at h; rw [Ww.has]; exact h
  | mk a _ _ => rw [Ww.hit] at h; rw [Ww.has]; exact h
  | ov a Y =>
    rw [Ww.hit,Bool.or_eq_true,Bool.and_eq_true] at h
    rw [Ww.has,Bool.or_eq_true]
    exact h.imp id And.right

/-! ## Paths are short -/

theorem Ww.dep_len : ∀ (w : Ww) {p : List Dir} {o : Bool} {m : ℕ}, w.dep p o = some m → ∀ j, p.length ≤ (w.den j).length
  | .st _, p, o, m, h, j => by simp [Ww.dep] at h
  | .ov _ _, p, o, m, h, j => by simp [Ww.dep] at h
  | .mk _ _ _, p, o, m, h, j => by simp [Ww.dep] at h
  | .cat a b, [], o, m, h, j => Nat.zero_le _
  | .cat a b, .l::p, o, m, h, j => by
    rw [Ww.dep] at h
    have := a.dep_len h j
    have := b.pos (j+(a.den j).length)
    rw [Ww.den,two,List.length_append,List.length_cons]; omega
  | .cat a b, .r::p, o, m, h, j => by
    rw [Ww.dep] at h
    have := b.dep_len h (j+(a.den j).length)
    have := a.pos j
    rw [Ww.den,two,List.length_append,List.length_cons]; omega
  | .cat a b, .c::p, o, m, h, j => by simp [Ww.dep] at h
  | .cat a b, .s::p, o, m, h, j => by simp [Ww.dep] at h
  | .cp a, .c::p, o, m, h, j => by
    rw [Ww.dep] at h
    obtain ⟨m',h,_⟩ := Option.map_eq_some_iff.mp h
    have := a.dep_len h j
    rw [Ww.den,capStep,List.length_append,List.length_cons,List.length_singleton]; omega
  | .cp a, [], o, m, h, j => Nat.zero_le _
  | .cp a, .l::p, o, m, h, j => by simp [Ww.dep] at h
  | .cp a, .r::p, o, m, h, j => by simp [Ww.dep] at h
  | .cp a, .s::p, o, m, h, j => by simp [Ww.dep] at h

theorem Ww.dS_len : ∀ (w : Ww) {p : List Dir} {m : ℕ × ℕ}, w.dS p = some m → ∀ j, p.length ≤ (w.den j).length
  | .st _, p, m, h, j => by simp [Ww.dS] at h
  | .ov _ _, p, m, h, j => by simp [Ww.dS] at h
  | .cat a b, .l::p, m, h, j => by
    rw [Ww.dS] at h
    have := a.dS_len h j
    have := b.pos (j+(a.den j).length)
    rw [Ww.den,two,List.length_append,List.length_cons]; omega
  | .cat a b, [], m, h, j => Nat.zero_le _
  | .cat a b, .r::p, m, h, j => by simp [Ww.dS] at h
  | .cat a b, .c::p, m, h, j => by simp [Ww.dS] at h
  | .cat a b, .s::p, m, h, j => by simp [Ww.dS] at h
  | .cp a, .c::p, m, h, j => by
    rw [Ww.dS] at h
    have : p.length ≤ (a.den j).length := by
      split at h
      next q => exact a.dep_len q j
      next => exact a.dS_len h j
    rw [Ww.den,capStep,List.length_append,List.length_cons,List.length_singleton]; omega
  | .cp a, [], m, h, j => Nat.zero_le _
  | .cp a, .l::p, m, h, j => by simp [Ww.dS] at h
  | .cp a, .r::p, m, h, j => by simp [Ww.dS] at h
  | .cp a, .s::p, m, h, j => by simp [Ww.dS] at h
  | .mk a p v, q, m, h, j => by
    have : q.length ≤ 1 := by
      match q, h with
      | [], _ => exact Nat.zero_le _
      | [_], _ => exact le_rfl
      | _::_::_, h => simp [Ww.dS] at h
    exact this.trans ((Ww.mk a p v).pos j)

/-! ## The finite lists -/

def listsN {α : Type} : ℕ → List α → List (List α)
  | 0, _ => [[]]
  | n+1, l => [] :: l.flatMap fun a => (listsN n l).map (a::·)
theorem listsN_mem {α : Type} {l : List α} : ∀ {n : ℕ} {m : List α}, m.length ≤ n → (∀ x ∈ m, x ∈ l) → m ∈ listsN n l
  | 0, [], _, _ => List.mem_singleton_self _
  | 0, _::_, h, _ => absurd h (by simp)
  | n+1, [], _, _ => List.mem_cons_self
  | n+1, x::m, h, g => List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨x,g x List.mem_cons_self,
      List.mem_map.mpr ⟨m,listsN_mem (Nat.le_of_succ_le_succ h) fun y w => g y (List.mem_cons_of_mem _ w),rfl⟩⟩)

def rowsN (M : ℕ) : List (Row × ℕ) := (listsN M (List.range (M+1))).flatMap fun r => (List.range (M+1)).map (r,·)
theorem rowsN_mem {r : Row × ℕ} (h : rwt r ≤ M) : r ∈ rowsN M := by
  unfold rwt at h
  refine List.mem_flatMap.mpr ⟨r.1,listsN_mem (by omega) fun x m => List.mem_range.mpr ?_,List.mem_map.mpr ⟨r.2,List.mem_range.mpr (by omega),rfl⟩⟩
  have := List.single_le_sum (l:=r.1) (fun _ _ => Nat.zero_le _) x m
  omega
def patN (n M : ℕ) : List Pat := listsN n (rowsN M)
theorem patN_mem (h : U.length ≤ n) (g : Fits M U) : U ∈ patN n M := listsN_mem h fun r m => rowsN_mem (g r m)
def dirN (n : ℕ) : List (List Dir) := listsN n [.l,.r,.c,.s]
theorem dirN_mem {p : List Dir} (h : p.length ≤ n) : p ∈ dirN n := listsN_mem h fun x _ => by cases x <;> simp

structure Gn where
  bl : List Bl
  st : List St
  ww : List Ww

/-- One more level of constructors. -/
def nxt (n M : ℕ) (g : Gn) : Gn where
  bl := (patN n M).map .leaf ++ ((g.bl.flatMap fun A => g.bl.map (.mul A)) ++ ((g.bl.flatMap fun A => g.bl.map (.pow A)) ++ (g.bl.map .slf ++
    (g.bl.map .stub ++ ((g.bl.flatMap fun B => g.ww.map (.row B)) ++ (g.bl.flatMap fun B => g.bl.flatMap fun X => g.ww.map (.big B X)))))))
  st := .eps :: (List.range (n+1)).flatMap fun i => g.bl.flatMap fun p => g.bl.map (.ins i p)
  ww := g.st.map .st ++ ((g.ww.flatMap fun a => g.ww.map (.cat a)) ++ (g.ww.map .cp ++ ((g.ww.flatMap fun a => g.bl.map (.ov a)) ++
    (g.ww.flatMap fun a => (dirN n).flatMap fun p => (List.range (n+1)).map (.mk a p)))))
def gen (n M : ℕ) : ℕ → Gn
  | 0 => ⟨[],[],[]⟩
  | d+1 => nxt n M (gen n M d)

/-! ## Completeness -/

theorem empty_ex (h : B.ex = some e) (g : B.rows = []) : e = .z := ex_unique h unit_ex (g.trans (show [] = (Bl.leaf (powB .z)).rows from rfl))
theorem len_pos (h : B.ex = some e) (ne : e ≠ .z) : 0 < B.rows.length := List.length_pos_iff.mpr fun q => ne (empty_ex h q)
theorem add_z (h : e.Nf) : add e .z = e := by
  obtain ⟨u,v⟩ := add_spec h nz_z
  exact Tm.inj _ _ u h (by rw [v,vz,add_zero])
theorem mulPow_z : mulPow e .z = e := by rw [mulPow,if_pos rfl]
theorem mul_nil (U : Pat) : product U [] = U := by simp [product,Above.liftAt]
theorem nil_mul (U : Pat) : product [] U = U := by
  simp only [product,Above.liftAt,List.nil_append,List.length_nil]
  exact (List.map_congr_left fun r _ => RawTransientClosure.mapRow_zero 4 r).trans (List.map_id _)
theorem pow_nil (U : Pat) : layer 1 U [] = U := by simp [layer,relabel]

/-- The same block for all purposes, in the lists. -/
structure Rep (B B' : Bl) : Prop where
  rows : B'.rows = B.rows
  ex : B'.ex = B.ex
  has : ∀ X, X ≠ [] → B.has X = true → B'.has X = true
  mem : ∀ n M d, B.rows.length ≤ n → Fits M B.rows → B.rows.length < d → B' ∈ (gen n M d).bl
structure RepS (s s' : St) : Prop where
  step : s'.step = s.step
  key : s'.key = s.key
  has : ∀ X, X ≠ [] → s.has X = true → s'.has X = true
  mem : ∀ n M d j, (s.step j).length ≤ n → Fits M (s.step j) → (s.step j).length ≤ d → s' ∈ (gen n M d).st
structure RepW (w w' : Ww) : Prop where
  den : w'.den = w.den
  dep : w'.dep = w.dep
  dS : w'.dS = w.dS
  mkpos : w'.mkpos = w.mkpos
  top : w'.top = w.top
  wf : w'.wf = w.wf
  inc : w'.inc = w.inc
  fin : w'.fin = w.fin
  has : ∀ X, X ≠ [] → w.has X = true → w'.has X = true
  hit : ∀ X, X ≠ [] → w.hit X = true → w'.hit X = true
  mem : ∀ n M d j, (w.den j).length ≤ n → Fits M (w.den j) → (w.den j).length < d → w' ∈ (gen n M d).ww

theorem low_has {A A' : Bl} (r : Rep A A') (e : B.rows = A.rows) : ∀ X, X ≠ [] → decide (B.rows = X) = true → A'.has X = true := fun X _ h => by
  rw [← of_decide_eq_true h,e,← r.rows]; exact A'.has_self rfl

theorem no_has (h : B.rows = []) (ne : X ≠ []) (g : B.has X = true) : False := by
  have := (B.has_bel g).1
  rw [h] at this
  exact ne (List.length_eq_zero_iff.mp (Nat.le_zero.mp this))

set_option maxHeartbeats 1600000 in
mutual
/-- **Every block with an exponent has a copy in the finite lists.** -/
theorem Bl.found : ∀ (B : Bl) {e : Tm}, B.ex = some e → ∃ B', Rep B B'
  | .leaf U, e, h => ⟨.leaf U,rfl,rfl,fun _ _ h => h,fun n M d l f g => by
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt g)
      rw [Bl.rows] at l f
      exact List.mem_append_left _ (List.mem_map.mpr ⟨U,patN_mem l f,rfl⟩)⟩
  | .mul A B, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨A',rA⟩ := Bl.found A ha
    obtain ⟨B',rB⟩ := Bl.found B hb
    have exm : (Bl.mul A B).ex = some (add a b) := by rw [Bl.ex,ha,hb]; rfl
    by_cases ea : A.rows = []
    · have rr : (Bl.mul A B).rows = B.rows := by rw [Bl.rows,ea,nil_mul]
      refine ⟨B',by rw [rB.rows,rr],by rw [rB.ex,exm,hb,empty_ex ha ea]; rfl,fun X ne h => ?_,fun n M d l f g => ?_⟩
      · rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true] at h
        rcases h with h|h|h
        · exact low_has rB rr X ne h
        · exact (no_has ea ne h).elim
        · exact rB.has X ne h
      · rw [rr] at l f g; exact rB.mem n M d l f g
    by_cases eb : B.rows = []
    · have rr : (Bl.mul A B).rows = A.rows := by rw [Bl.rows,eb,mul_nil]
      refine ⟨A',by rw [rA.rows,rr],by rw [rA.ex,exm,ha,empty_ex hb eb,add_z (Bl.reads A ha).1],fun X ne h => ?_,fun n M d l f g => ?_⟩
      · rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true] at h
        rcases h with h|h|h
        · exact low_has rA rr X ne h
        · exact rA.has X ne h
        · exact (no_has eb ne h).elim
      · rw [rr] at l f g; exact rA.mem n M d l f g
    have rr : (Bl.mul A' B').rows = (Bl.mul A B).rows := by rw [Bl.rows,Bl.rows,rA.rows,rB.rows]
    refine ⟨.mul A' B',rr,by rw [Bl.ex,Bl.ex,rA.ex,rB.ex],fun X ne h => ?_,fun n M d l f g => ?_⟩
    · rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true] at h ⊢
      rw [rr]
      exact h.imp id (Or.imp (rA.has X ne) (rB.has X ne))
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt g)
      have pa := List.length_pos_iff.mpr ea
      have pb := List.length_pos_iff.mpr eb
      rw [Bl.rows] at l f g
      have ff := f
      rw [mul_len] at l g
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨A',rA.mem n M d (by omega) ((mul_l _ _).2 M ff) (by omega),
        List.mem_map.mpr ⟨B',rB.mem n M d (by omega) ((mul_r _ _).2 M ff) (by omega),rfl⟩⟩))
  | .pow A B, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b,hb,rfl⟩ := Option.map_eq_some_iff.mp h
    have na := ha
    obtain ⟨ha,pa⟩ := nzT_some ha
    obtain ⟨A',rA⟩ := Bl.found A ha
    obtain ⟨B',rB⟩ := Bl.found B hb
    have ea : A.rows ≠ [] := fun q => by rw [empty_ex ha q,vz] at pa; exact absurd pa (lt_irrefl _)
    have exm : (Bl.pow A B).ex = some (mulPow a b) := by rw [Bl.ex,na,hb]; rfl
    by_cases eb : B.rows = []
    · have rr : (Bl.pow A B).rows = A.rows := by rw [Bl.rows,eb,pow_nil]
      refine ⟨A',by rw [rA.rows,rr],by rw [rA.ex,exm,ha,empty_ex hb eb,mulPow_z],fun X ne h => ?_,fun n M d l f g => ?_⟩
      · rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true] at h
        rcases h with h|h|h
        · exact low_has rA rr X ne h
        · exact rA.has X ne h
        · exact (no_has eb ne h).elim
      · rw [rr] at l f g; exact rA.mem n M d l f g
    have rr : (Bl.pow A' B').rows = (Bl.pow A B).rows := by rw [Bl.rows,Bl.rows,rA.rows,rB.rows]
    refine ⟨.pow A' B',rr,by rw [Bl.ex,Bl.ex,rA.ex,rB.ex],fun X ne h => ?_,fun n M d l f g => ?_⟩
    · rw [Bl.has,Bool.or_eq_true,Bool.or_eq_true] at h ⊢
      rw [rr]
      exact h.imp id (Or.imp (rA.has X ne) (rB.has X ne))
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt g)
      have pa := List.length_pos_iff.mpr ea
      have pb := List.length_pos_iff.mpr eb
      rw [Bl.rows] at l f g
      have ff := f
      rw [pow_len] at l g
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨A',
        rA.mem n M d (by omega) ((pow_l _ _).2 M ff) (by omega),List.mem_map.mpr ⟨B',rB.mem n M d (by omega) ((pow_r _ _).2 M ff) (by omega),rfl⟩⟩)))
  | .slf A, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨ha,pa⟩ := nzT_some ha
    obtain ⟨A',rA⟩ := Bl.found A ha
    have rr : (Bl.slf A').rows = (Bl.slf A).rows := by rw [Bl.rows,Bl.rows,rA.rows]
    refine ⟨.slf A',rr,by rw [Bl.ex,Bl.ex,rA.ex],fun X ne h => ?_,fun n M d l f g => ?_⟩
    · rw [Bl.has,Bool.or_eq_true] at h ⊢
      rw [rr]
      exact h.imp id (rA.has X ne)
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt g)
      rw [Bl.rows] at l f g
      rw [slf_len] at l g
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨A',rA.mem n M d (by omega) ((slf_l _).2 M f) (by omega),rfl⟩))))
  | .stub A, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨A',rA⟩ := Bl.found A (atm_some ha)
    have rr : (Bl.stub A').rows = (Bl.stub A).rows := by rw [Bl.rows,Bl.rows,rA.rows]
    refine ⟨.stub A',rr,by rw [Bl.ex,Bl.ex,rA.ex],fun X ne h => ?_,fun n M d l f g => ?_⟩
    · simp only [Bl.has] at h ⊢; rw [rr]; exact h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt g)
      rw [Bl.rows] at l f g
      have q := stub_len A.rows
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨A',rA.mem n M d (by omega) ((stub_l _).2 M f) (by omega),rfl⟩)))))
  | .row B w, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next t =>
    obtain ⟨B',rB⟩ := Bl.found B (atm_some ha)
    obtain ⟨w',rw'⟩ := Ww.found w (Bool.and_eq_true_iff.mp t).1
    have pB := len_pos (atm_some ha) (by simp)
    have rr : (Bl.row B' w').rows = (Bl.row B w).rows := by rw [Bl.rows,Bl.rows,rB.rows,rw'.den]
    refine ⟨.row B' w',rr,by rw [Bl.ex,Bl.ex,rB.ex,rw'.top,rw'.wf,rw'.fin,rw'.inc],fun X ne h => ?_,fun n M d l f g => ?_⟩
    · simp only [Bl.has] at h ⊢; rw [rr]; exact h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt g)
      have pw := w.pos (slot B.rows)
      rw [Bl.rows] at l f g
      rw [List.length_append] at l g
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_left _ (List.mem_flatMap.mpr ⟨B',rB.mem n M d (by omega) ((bel_left _ _).2 M f) (by omega),
          List.mem_map.mpr ⟨w',rw'.mem n M d _ (by omega) ((bel_right _ _).2 M f) (by omega),rfl⟩⟩))))))
  | .big B X w, e, h => by
    rw [Bl.ex] at h
    obtain ⟨a,ha,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,hk,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    swap
    · cases h
    next t =>
    obtain ⟨t1,_⟩ := Bool.and_eq_true_iff.mp t
    obtain ⟨t2,ht⟩ := Bool.and_eq_true_iff.mp t1
    obtain ⟨B',rB⟩ := Bl.found B (atm_some ha)
    obtain ⟨X',rX⟩ := Bl.found X (atm_some hx)
    obtain ⟨w',rw'⟩ := Ww.found w (Bool.and_eq_true_iff.mp t2).1
    have pB := len_pos (atm_some ha) (by simp)
    have pX := len_pos (atm_some hx) (by simp)
    have rr : (Bl.big B' X' w').rows = (Bl.big B X w).rows := by rw [Bl.rows,Bl.rows,rB.rows,rw'.den]
    refine ⟨.big B' X' w',rr,?_,fun Y ne h => ?_,fun n M d l f g => ?_⟩
    · rw [Bl.ex,Bl.ex,rB.ex,rX.ex,rw'.top,rw'.wf,rw'.fin,rw'.inc,rX.rows,ht,rw'.hit _ (List.length_pos_iff.mp pX) ht]
    · simp only [Bl.has] at h ⊢; rw [rr]; exact h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt g)
      have pw := w.pos (slot B.rows)
      rw [Bl.rows] at l f g
      rw [List.length_append] at l g
      have bw := w.has_bel (Ww.hit_has ht) (slot B.rows)
      have fw := (bel_right _ _).2 M f
      have lx := bw.1
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨B',rB.mem n M d (by omega) ((bel_left _ _).2 M f) (by omega),
          List.mem_flatMap.mpr ⟨X',rX.mem n M d (by omega) (bw.2 M fw) (by omega),
          List.mem_map.mpr ⟨w',rw'.mem n M d _ (by omega) fw (by omega),rfl⟩⟩⟩))))))
theorem St.found : ∀ (s : St), s.key.isSome = true → ∃ s', RepS s s'
  | .eps, _ => ⟨.eps,rfl,rfl,fun _ _ h => h,fun n M d j l f g => by
      have := St.eps.pos j
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
      exact List.mem_cons_self⟩
  | .ins i p q, h => by
    obtain ⟨k,h⟩ := Option.isSome_iff_exists.mp h
    rw [St.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨p',rp⟩ := Bl.found p (atL_some hu).1
    obtain ⟨q',rq⟩ := Bl.found q (atL_some hv).1
    have rr : (St.ins i p' q').step = (St.ins i p q).step := by rw [St.step,St.step,rp.rows,rq.rows]
    refine ⟨.ins i p' q',rr,by rw [St.key,St.key,rp.ex,rq.ex],fun X ne h => ?_,fun n M d j l f g => ?_⟩
    · rw [St.has,Bool.or_eq_true] at h ⊢; rw [rp.rows,rq.rows]; exact h
    · rw [St.step] at l f g
      obtain ⟨⟨b1,b2⟩,b3⟩ := ins_all i p.rows q.rows j
      obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
      exact List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr (by omega),
        List.mem_flatMap.mpr ⟨p',rp.mem n M d (by omega) (b1.2 M f) (by omega),
        List.mem_map.mpr ⟨q',rq.mem n M d (by omega) (b2.2 M f) (by omega),rfl⟩⟩⟩)
theorem Ww.found : ∀ (w : Ww), w.wf = true → ∃ w', RepW w w'
  | .st s, h => by
    rw [Ww.wf] at h
    obtain ⟨s',r⟩ := St.found s h
    refine ⟨.st s',by rw [Ww.den,Ww.den,r.step],?_,?_,?_,by rw [Ww.top,Ww.top,r.key],by rw [Ww.wf,Ww.wf,r.key],?_,?_,fun X ne h => ?_,
      fun X ne h => ?_,fun n M d j l f g => ?_⟩
    · funext p o; simp only [Ww.dep]
    · funext p; simp only [Ww.dS]
    · funext p j; simp only [Ww.mkpos]
    · funext a k; rw [Ww.inc,Ww.inc,r.key]
    · funext k; rw [Ww.fin,Ww.fin,r.key]
    · rw [Ww.has] at h ⊢; exact r.has X ne h
    · simp [Ww.hit] at h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt g)
      rw [Ww.den] at l f g
      exact List.mem_append_left _ (List.mem_map.mpr ⟨s',r.mem n M d j l f (by omega),rfl⟩)
  | .cat a b, h => by
    rw [Ww.wf,Bool.and_eq_true] at h
    obtain ⟨a',ra⟩ := Ww.found a h.1
    obtain ⟨b',rb⟩ := Ww.found b h.2
    refine ⟨.cat a' b',by rw [Ww.den,Ww.den,ra.den,rb.den],?_,?_,?_,by rw [Ww.top,Ww.top,ra.top,rb.top],by rw [Ww.wf,Ww.wf,ra.wf,rb.wf],?_,?_,
      fun X ne h => ?_,fun X ne h => ?_,fun n M d j l f g => ?_⟩
    · funext p o; rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Ww.dep,ra.dep,rb.dep]
    · funext p; rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Ww.dS,ra.dS]
    · funext p j; rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Ww.mkpos,ra.mkpos,rb.mkpos,ra.den]
    · funext a k; rw [Ww.inc,Ww.inc,ra.inc,rb.inc]
    · funext k; rw [Ww.fin,Ww.fin,rb.fin]
    · rw [Ww.has,Bool.or_eq_true] at h ⊢; exact h.imp (ra.has X ne) (rb.has X ne)
    · simp [Ww.hit] at h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt g)
      have pa := a.pos j
      have pb := b.pos (j+(a.den j).length)
      rw [Ww.den,two] at l f g
      rw [List.length_append] at l g
      exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a',ra.mem n M d j (by omega) ((bel_left _ _).2 M f) (by omega),
        List.mem_map.mpr ⟨b',rb.mem n M d _ (by omega) ((bel_right _ _).2 M f) (by omega),rfl⟩⟩))
  | .cp a, h => by
    rw [Ww.wf] at h
    obtain ⟨a',ra⟩ := Ww.found a h
    refine ⟨.cp a',by rw [Ww.den,Ww.den,ra.den],?_,?_,?_,by rw [Ww.top,Ww.top,ra.top],by rw [Ww.wf,Ww.wf,ra.wf],?_,?_,
      fun X ne h => ?_,fun X ne h => ?_,fun n M d j l f g => ?_⟩
    · funext p o; rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Ww.dep,ra.dep]
    · funext p; rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Ww.dS,ra.dS,ra.dep]
    · funext p j; rcases p with _|⟨_|_|_|_,p⟩ <;> simp only [Ww.mkpos,ra.mkpos]
    · funext x k; rw [Ww.inc,Ww.inc,ra.inc,ra.top]
    · funext k; rw [Ww.fin,Ww.fin,ra.top]
    · rw [Ww.has] at h ⊢; exact ra.has X ne h
    · rw [Ww.hit] at h ⊢; exact ra.has X ne h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt g)
      rw [Ww.den,capStep] at l f g
      rw [List.length_append,List.length_singleton] at l g
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
        (List.mem_map.mpr ⟨a',ra.mem n M d j (by omega) ((bel_left _ _).2 M f) (by omega),rfl⟩)))
  | .ov a X, h => by
    rw [Ww.wf,Bool.and_eq_true] at h
    obtain ⟨a',ra⟩ := Ww.found a h.1
    obtain ⟨e,he⟩ : ∃ e, X.ex = some e := by
      cases q : X.ex with
      | none => rw [q,letB] at h; exact absurd h.2 (by simp)
      | some e => exact ⟨e,rfl⟩
    have ne : e ≠ .z := by
      have := h.2
      rw [he,letB,Bool.and_eq_true] at this
      exact of_decide_eq_true this.1
    obtain ⟨X',rX⟩ := Bl.found X he
    refine ⟨.ov a' X',by rw [Ww.den,Ww.den,ra.den,rX.rows],?_,?_,?_,by rw [Ww.top,Ww.top,ra.top],by rw [Ww.wf,Ww.wf,ra.wf,rX.ex],?_,?_,
      fun Y ne h => ?_,fun Y ne h => ?_,fun n M d j l f g => ?_⟩
    · funext p o; simp only [Ww.dep]
    · funext p; simp only [Ww.dS]
    · funext p j; simp only [Ww.mkpos]
    · funext x k; rw [Ww.inc,Ww.inc,ra.inc,ra.top,rX.ex]
    · funext k; rw [Ww.fin,Ww.fin,ra.top]
    · rw [Ww.has,Bool.or_eq_true] at h ⊢; exact h.imp (ra.has Y ne) (rX.has Y ne)
    · rw [Ww.hit,Bool.or_eq_true,Bool.and_eq_true] at h ⊢
      rw [rX.ex]
      exact h.imp (ra.has Y ne) (And.imp id (rX.has Y ne))
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt g)
      have pa := a.pos j
      have pX := len_pos he ne
      rw [Ww.den,Product.placed] at l f g
      rw [List.length_append,relabel_len] at l g
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨a',
        ra.mem n M d j (by omega) ((bel_left _ _).2 M f) (by omega),
        List.mem_map.mpr ⟨X',rX.mem n M d (by omega) (((bel_relabel _ _ _).trans (bel_right _ _)).2 M f) (by omega),rfl⟩⟩))))
  | .mk a p v, h => by
    rw [Ww.wf,Bool.and_eq_true] at h
    obtain ⟨a',ra⟩ := Ww.found a h.1
    refine ⟨.mk a' p v,by rw [Ww.den,Ww.den,ra.den,ra.dS,ra.mkpos],?_,?_,?_,by rw [Ww.top,Ww.top,ra.top],by rw [Ww.wf,Ww.wf,ra.wf,ra.dS],?_,?_,
      fun X ne h => ?_,fun X ne h => ?_,fun n M d j l f g => ?_⟩
    · funext p o; simp only [Ww.dep]
    · funext q; rcases q with _|⟨_|_|_|_,_|⟨_,_⟩⟩ <;> simp only [Ww.dS,ra.dS]
    · funext q j; rcases q with _|⟨_|_|_|_,q⟩ <;> simp only [Ww.mkpos,ra.mkpos]
    · funext x k; rw [Ww.inc,Ww.inc,ra.inc,ra.top,ra.dS]
    · funext k; rw [Ww.fin,Ww.fin,ra.top]
    · rw [Ww.has] at h ⊢; exact ra.has X ne h
    · rw [Ww.hit] at h ⊢; exact ra.has X ne h
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt g)
      obtain ⟨R,eR,lR⟩ := mkw_den a p v j
      have lR := lR h.2
      rw [eR] at l f g
      rw [List.length_append] at l g
      obtain ⟨m,hm⟩ := Option.isSome_iff_exists.mp h.2
      have pl := a.dS_len hm j
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a',
        ra.mem n M d j (by omega) ((bel_left _ _).2 M f) (by omega),
        List.mem_flatMap.mpr ⟨p,dirN_mem (by omega),List.mem_map.mpr ⟨v,List.mem_range.mpr (by omega),rfl⟩⟩⟩))))
end

/-! ## The program -/

def maxW : Pat → ℕ
  | [] => 0
  | r::U => max (rwt r) (maxW U)
theorem maxW_fits : ∀ U : Pat, Fits (maxW U) U
  | [], r, m => absurd m List.not_mem_nil
  | r::U, x, m => by
    rcases List.mem_cons.mp m with rfl|m
    · exact le_max_left _ _
    · exact (maxW_fits U x m).trans (le_max_right _ _)

/-- The exponent of a tape of the wider class, by a finite search. -/
def rdX (U : Pat) : Option Tm := ((gen U.length (maxW U) (U.length+1)).bl.filter fun B => decide (B.rows = U)).findSome? Bl.ex

/-- A tape of the wider class (without the three rows of the stem). -/
def WideT (U : Pat) : Prop := ∃ B : Bl, B.rows = U ∧ B.ex.isSome = true

/-- **The search is exact.** -/
theorem rdX_iff : rdX U = some t ↔ ∃ B : Bl, B.rows = U ∧ B.ex = some t := by
  have snd : ∀ {t}, rdX U = some t → ∃ B : Bl, B.rows = U ∧ B.ex = some t := fun h => by
    obtain ⟨B,m,h⟩ := List.exists_of_findSome?_eq_some h
    exact ⟨B,of_decide_eq_true (List.mem_filter.mp m).2,h⟩
  refine ⟨snd,?_⟩
  rintro ⟨B,rfl,h⟩
  obtain ⟨B',r⟩ := B.found h
  have m := r.mem B.rows.length (maxW B.rows) (B.rows.length+1) le_rfl (maxW_fits _) (Nat.lt_succ_self _)
  cases q : rdX B.rows with
  | none =>
    have := List.findSome?_eq_none_iff.mp q B' (List.mem_filter.mpr ⟨m,decide_eq_true r.rows⟩)
    rw [r.ex,h] at this; cases this
  | some t' =>
    obtain ⟨B2,e2,h2⟩ := snd q
    rw [ex_unique h2 h e2]

/-- **The wider class is decidable**, on all tapes. -/
theorem wideT_iff : (rdX U).isSome = true ↔ WideT U := by
  constructor
  · intro h
    obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨B,e,h⟩ := rdX_iff.mp h
    exact ⟨B,e,by rw [h]; rfl⟩
  · rintro ⟨B,e,h⟩
    obtain ⟨t,h⟩ := Option.isSome_iff_exists.mp h
    rw [rdX_iff.mpr ⟨B,e,h⟩]; rfl
instance (U : Pat) : Decidable (WideT U) := decidable_of_iff _ wideT_iff

theorem rdX_reads (h : rdX U = some t) : (t.Nf ∧ attT t = true) ∧ Block U ((ω:O)^t.val) := by
  obtain ⟨B,rfl,g⟩ := rdX_iff.mp h
  exact ⟨⟨(Bl.reads B g).1,B.att g⟩,(Bl.reads B g).2⟩

/-- The canonical tape of a tape. -/
def canX (U : Pat) : Option Pat := (rdX U).map fun t => (wT t).rows

/-- **Canonical tapes**: `canX U` is again a tape of the class with the rank of `U`, and it is its own canonical tape. -/
theorem canX_spec (h : canX U = some V) : WideT V ∧ canX V = some V ∧ ∃ x, HasRankRaw (stem ++ U) x ∧ HasRankRaw (stem ++ V) x := by
  obtain ⟨t,g,rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨⟨u,v⟩,b⟩ := rdX_reads g
  have q := wT_ex t u v
  exact ⟨⟨_,rfl,by rw [q]; rfl⟩,by rw [canX,rdX_iff.mpr ⟨_,rfl,q⟩]; rfl,_,b.rank,(Bl.reads _ q).2.rank⟩

/-- **Two tapes of the class have the same rank if and only if they have the same canonical tape.** -/
theorem canX_iff (h : WideT U) (k : WideT V) : (∃ x, HasRankRaw (stem ++ U) x ∧ HasRankRaw (stem ++ V) x) ↔ canX U = canX V := by
  obtain ⟨A,rfl,h⟩ := h
  obtain ⟨B,rfl,k⟩ := k
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨d,k⟩ := Option.isSome_iff_exists.mp k
  rw [canon_iff h k,canX,canX,rdX_iff.mpr ⟨A,rfl,h⟩,rdX_iff.mpr ⟨B,rfl,k⟩,Option.map_some,Option.map_some,Option.some.injEq]

/-- Comparison of two tapes; `none` outside the class. -/
def cmpX (U V : Pat) : Option Ordering := (rdX U).bind fun c => (rdX V).map fun d => cmpT c d

theorem cmpX_lt (hx : HasRankRaw (stem ++ U) x) (hy : HasRankRaw (stem ++ V) y) (h : WideT U) (k : WideT V) :
    (cmpX U V = some .lt ↔ x < y) ∧ (cmpX U V = some .eq ↔ x = y) := by
  obtain ⟨A,rfl,h⟩ := h
  obtain ⟨B,rfl,k⟩ := k
  obtain ⟨c,h⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨d,k⟩ := Option.isSome_iff_exists.mp k
  obtain ⟨u,v⟩ := Bl.reads A h
  obtain ⟨u',v'⟩ := Bl.reads B k
  rw [cmpX,rdX_iff.mpr ⟨A,rfl,h⟩,rdX_iff.mpr ⟨B,rfl,k⟩,Option.bind_some,Option.map_some,Option.some.injEq,Option.some.injEq,
    hasRankRaw_unique hx v.rank,hasRankRaw_unique hy v'.rank,cmpT_lt u u',cmpT_eq u u',opow_lt_opow_iff_right one_lt_omega0]
  exact ⟨Iff.rfl,fun e => by rw [e],fun e => (isNormal_opow one_lt_omega0).strictMono.injective e⟩

end Wide
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
