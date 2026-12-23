import LogicUnity.CrossRepo.RoadCrossRootNestRank

/-!
# CROSS-ROOT: pieces of every finite type

A piece may point to its own start and to the starts of the pieces it stands in. `Sem k` is the type of
its action: ranks, actions on ranks, actions on those, and so on. `Mv k V F` says that the piece `V`
with `k` outer starts acts by `F`. Composition (`Mv.comp`), pieces with fewer starts (`Mv.up`), closing
(`Mv.clo`), closing all outer starts (`Mv.addZ`) and the row over any uniform sequence of copies
(`close_all`) stay in the class.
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
variable {k : ℕ} {rs : List ℕ} {i j c : ℕ} {f g : O → O}

@[reducible] def Sem : ℕ → Type 1
  | 0 => O
  | k+1 => Sem k → Sem k

noncomputable def supS : {k : ℕ} → (ℕ → Sem k) → Sem k
  | 0, f => ⨆ n, (f n : O)
  | _+1, f => fun x => supS (fun n => f n x)

/-- The limit of the iterates. -/
noncomputable def limS (F : Sem k → Sem k) : Sem k → Sem k := fun x => supS fun n => F^[2^(n+1)] x

/-- A piece: outer starts, the nearest first, and its own start. -/
abbrev Pc := List ℕ → ℕ → Pat

structure Gd (rs : List ℕ) (j : ℕ) : Prop where
  low : ∀ r ∈ rs, 4 < r
  lt : ∀ r ∈ rs, r < j
  big : 4 < j

theorem Gd.cons (h : Gd rs i) (l : i < j) : Gd (i::rs) j :=
  ⟨fun r m => (List.mem_cons.mp m).elim (fun e => e ▸ h.big) (h.low r),
    fun r m => (List.mem_cons.mp m).elim (fun e => e ▸ l) fun m => (h.lt r m).trans l,h.big.trans l⟩

theorem Gd.mono (h : Gd rs i) (l : i ≤ j) : Gd rs j :=
  ⟨h.low,fun r m => (h.lt r m).trans_le l,h.big.trans_le l⟩

theorem Gd.keep (h : Gd rs i) (d : ℕ) (l : i ≤ c) : rs.map (sh c d) = rs := by
  have e : rs.map (sh c d) = rs.map id := List.map_congr_left fun r m => by
    rw [sh,if_pos ((h.lt r m).trans_le l)]; rfl
  rw [e,List.map_id]

theorem Gd.shift (h : Gd rs i) (d : ℕ) (c : ℕ) : Gd (rs.map (sh c d)) (i+d) := by
  refine ⟨fun r m => ?_,fun r m => ?_,by have := h.big; omega⟩
  all_goals
    obtain ⟨s,m',rfl⟩ := List.mem_map.mp m
    have := h.low s m'
    have := h.lt s m'
    rw [sh]
    split <;> omega

structure Shp (k : ℕ) (V : Pc) : Prop where
  pos : ∀ {rs j}, rs.length = k → Gd rs j → 0 < (V rs j).length
  shift : ∀ {rs j c}, rs.length = k → Gd rs j → 4 < c → c ≤ j → ∀ d,
    liftAt c d (V rs j) = V (rs.map (sh c d)) (j+d)

theorem Shp.len {V : Pc} (h : Shp k V) (l : rs.length = k) (g : Gd rs j) (hc : 4 < c) (cj : c ≤ j) (d : ℕ) :
    (V (rs.map (sh c d)) (j+d)).length = (V rs j).length := by
  rw [← h.shift l g hc cj d,Above.lift_len]

/-- The content `S` followed by a piece that also sees the start of `S`. -/
def app (S V : Pc) : Pc := fun rs i => S rs i ++ V (i::rs) (i+(S rs i).length)
/-- One piece after another. -/
def cmp (S V : Pc) : Pc := fun rs i => S rs i ++ V rs (i+(S rs i).length)

def Mv : (k : ℕ) → Pc → Sem (k+1) → Prop
  | 0, V, F => Moves (V []) F
  | k+1, V, F => Shp (k+1) V ∧ ∀ S T, Mv k S T → Mv k (app S V) (F T)

theorem Mv.shp : ∀ {k : ℕ} {V : Pc} {F : Sem (k+1)}, Mv k V F → Shp k V
  | 0, V, F, h => by
    have h : Moves (V []) F := h
    refine ⟨fun {rs j} l g => ?_,fun {rs j c} l g hc cj d => ?_⟩
    · obtain rfl := List.length_eq_zero_iff.mp l; exact h.seg.pos g.big
    · obtain rfl := List.length_eq_zero_iff.mp l; exact h.seg.shift j g.big c hc cj d
  | k+1, _, _, h => h.1

theorem Mv.congr : ∀ {k : ℕ} {V W : Pc} {F : Sem (k+1)},
    (∀ rs j, rs.length = k → Gd rs j → V rs j = W rs j) → Mv k V F → Mv k W F
  | 0, V, W, F, e, h => by
    have h : Moves (V []) F := h
    have e : ∀ j, 4 < j → V [] j = W [] j := fun j hj =>
      e [] j rfl ⟨fun _ m => absurd m List.not_mem_nil,fun _ m => absurd m List.not_mem_nil,hj⟩
    refine show Moves (W []) F from ⟨⟨fun j hj => by rw [← e j hj]; exact h.seg.head j hj,
      fun j hj c hc cj d => ?_⟩,h.mono,h.le,fun P r hP l e' => ?_⟩
    · rw [← e j hj,← e (j+d) (by omega)]; exact h.seg.shift j hj c hc cj d
    · rw [← e _ (slot_gt l)]; exact h.run hP l e'
  | k+1, V, W, F, e, h => by
    refine ⟨⟨fun {rs j} l g => by rw [← e rs j l g]; exact h.1.pos l g,fun {rs j c} l g hc cj d => ?_⟩,
      fun S T hS => Mv.congr (fun rs i l g => ?_) (h.2 S T hS)⟩
    · rw [← e rs j l g,← e _ _ (by rw [List.length_map]; exact l) (g.shift d c)]
      exact h.1.shift l g hc cj d
    · have p := hS.shp.pos l g
      rw [app,app,e _ _ (by rw [List.length_cons,l]) (g.cons (by omega))]

theorem Shp.cmp {S V : Pc} (a : Shp k S) (b : Shp k V) : Shp k (cmp S V) := by
  refine ⟨fun l g => ?_,fun {rs j c} l g hc cj d => ?_⟩
  · rw [Gen.cmp,List.length_append]; exact Nat.add_pos_left (a.pos l g) _
  · rw [Gen.cmp,lift_append,a.shift l g hc cj d,b.shift l (g.mono (by omega)) hc (by omega) d,Gen.cmp,
      a.len l g hc cj d,show j+(S rs j).length+d = j+d+(S rs j).length by omega]

theorem Mv.comp : ∀ {k : ℕ} {S V : Pc} {F G : Sem (k+1)}, Mv k S F → Mv k V G →
    Mv k (cmp S V) (fun x => G (F x))
  | 0, _, _, _, _, a, b => Moves.two a b
  | k+1, S, V, F, G, a, b => by
    refine ⟨a.1.cmp b.1,fun S0 T h => ?_⟩
    have e : app S0 (cmp S V) = app (app S0 S) V := by
      funext rs i
      simp only [app,cmp,List.length_append,List.append_assoc,Nat.add_assoc]
    rw [e]
    exact b.2 _ _ (a.2 _ _ h)

/-- A piece that does not point to the nearest start. -/
def upP (V : Pc) : Pc := fun rs j => V rs.tail j

theorem Mv.up {V : Pc} {F : Sem (k+1)} (h : Mv k V F) :
    Mv (k+1) (upP V) (fun T x => F (T x)) := by
  have tl : ∀ {rs : List ℕ} {j : ℕ}, rs.length = k+1 → Gd rs j → rs.tail.length = k ∧ Gd rs.tail j :=
    fun l g => ⟨by rw [List.length_tail,l]; rfl,fun r m => g.low r (List.mem_of_mem_tail m),
      fun r m => g.lt r (List.mem_of_mem_tail m),g.big⟩
  refine ⟨⟨fun l g => h.shp.pos (tl l g).1 (tl l g).2,fun l g hc cj d => ?_⟩,fun S T a => a.comp h⟩
  rw [upP,h.shp.shift (tl l g).1 (tl l g).2 hc cj d,upP,List.map_tail]

/-- A word as a piece. -/
def wordP (b : ℕ → Pat) : Pc := fun _ j => b j
noncomputable def upw : (k : ℕ) → (O → O) → Sem (k+1)
  | 0, g => g
  | k+1, g => fun T x => upw k g (T x)

theorem Mv.word {b : ℕ → Pat} (h : Moves b g) : ∀ k, Mv k (wordP b) (upw k g)
  | 0 => h
  | k+1 => (Mv.word h k).up

/-! ## Copies and the row over them -/

/-- `P` and `n` copies of `Q`. -/
def cps (P Q : Pc) (n : ℕ) : Pc := fun rs i =>
  P rs i ++ RawTransientClosure.copies (i+(P rs i).length) (Q rs i) n
/-- `P`, `Q` and the row to the start of `Q`. -/
def ncl (P Q : Pc) : Pc := fun rs i => P rs i ++ Q rs i ++
  [nodeRow (i+(P rs i).length) (i+(P rs i).length+(Q rs i).length)]

theorem copies_one (j : ℕ) (V : Pat) : RawTransientClosure.copies j V 1 = V := by
  have z : mapRow (sh j 0) = id := by
    funext t
    rw [sh_zero]
    rcases t with ⟨t,m⟩
    cases t <;> simp [mapRow]
  simp [RawTransientClosure.copies,z]

theorem copies_succ (j : ℕ) (V : Pat) (n : ℕ) : RawTransientClosure.copies j V (n+1) =
    RawTransientClosure.copies j V n ++ liftAt j (V.length*n) V := by
  simp [RawTransientClosure.copies,liftAt]

theorem copy_len (j : ℕ) (V : Pat) : ∀ n : ℕ, (RawTransientClosure.copies j V n).length = V.length*n
  | 0 => by simp [RawTransientClosure.copies]
  | n+1 => by rw [copies_succ,List.length_append,copy_len j V n,Above.lift_len,Nat.mul_succ]

theorem cps_zero (P Q : Pc) : cps P Q 0 = P := by
  funext rs i; simp [cps,RawTransientClosure.copies]
theorem cps_one (P Q : Pc) : cps P Q 1 = fun rs i => P rs i ++ Q rs i := by
  funext rs i; rw [cps,copies_one]

theorem ncl_shape {P Q : Pc} (a : Shp k P) (b : Shp k (fun rs i => P rs i ++ Q rs i)) :
    Shp k (ncl P Q) := by
  refine ⟨fun _ _ => by rw [ncl,List.length_append]; exact Nat.succ_pos _,fun {rs j c} l g hc cj d => ?_⟩
  have s := b.shift l g hc cj d
  have n := b.len l g hc cj d
  simp only [List.length_append] at n
  have la := a.len l g hc cj d
  have big := g.big
  rw [ncl,lift_append,s,lift_row (by omega) (by omega) (by omega),ncl,la,sh,if_neg (by omega)]
  congr 3 <;> omega

/-- **The row over a uniform sequence of copies is the supremum**, at every type. -/
theorem close_all : ∀ {k : ℕ} {P Q : Pc} {R : ℕ → Sem (k+1)},
    (∀ {rs i}, rs.length = k → Gd rs i → 0 < (Q rs i).length) → (∀ n, Mv k (cps P Q n) (R n)) →
    Mv k (ncl P Q) (supS fun n => R (2^(n+1)))
  | 0, P, Q, R, q, h => by
    have sP : Shp 0 P := by have := Mv.shp (h 0); rwa [cps_zero] at this
    have s1 : Shp 0 (fun rs i => P rs i ++ Q rs i) := by have := Mv.shp (h 1); rwa [cps_one] at this
    have h : ∀ n, Moves (cps P Q n []) (R n) := h
    have sN := ncl_shape sP s1
    have g0 : ∀ {j}, 4 < j → Gd [] j := fun hj =>
      ⟨fun _ m => absurd m List.not_mem_nil,fun _ m => absurd m List.not_mem_nil,hj⟩
    refine show Moves (ncl P Q []) (fun r => ⨆ n : ℕ, (R (2^(n+1)) r : O)) from
      ⟨⟨fun j hj => ?_,fun j hj c hc cj d => sN.shift rfl (g0 hj) hc cj d⟩,
        fun _ _ l => Ordinal.iSup_le fun n => ((h _).mono l).trans
          (Ordinal.le_iSup (fun n : ℕ => (R (2^(n+1)) _ : O)) n),
        fun r => ((h _).le r).trans (Ordinal.le_iSup (fun n : ℕ => (R (2^(n+1)) r : O)) 0),
        fun U r hU l e => ?_⟩
    · have h0 := (h 0).seg.head j hj
      rw [cps_zero] at h0
      obtain ⟨X,e⟩ := h0
      exact ⟨X ++ _,by rw [ncl,e,List.append_assoc]; rfl⟩
    · have rk := fun n => (h n).run hU l e
      have sq : ∀ n, Product.sequence (U ++ P [] (slot U)) (Q [] (slot U)) n =
          U ++ cps P Q n [] (slot U) := fun n => by
        rw [Product.sequence,cps,slot_add,List.append_assoc]
      have one := (rk 1).1
      rw [cps_one,← List.append_assoc] at one
      have c := Block.close one (q rfl (g0 (slot_gt l))) fun n => by
        rw [sq (2^(n+1))]; exact (rk (2^(n+1))).1
      refine ⟨?_,eps_sup fun n => (rk (2^(n+1))).2⟩
      convert c using 1
      rw [ncl,closeAt]
      simp only [slot_add,List.append_assoc,List.length_append,Nat.add_assoc]
  | k+1, P, Q, R, q, h => by
    have sP : Shp (k+1) P := by have := Mv.shp (h 0); rwa [cps_zero] at this
    have s1 : Shp (k+1) (fun rs i => P rs i ++ Q rs i) := by
      have := Mv.shp (h 1); rwa [cps_one] at this
    refine ⟨ncl_shape sP s1,fun S T hS => ?_⟩
    have e : app S (ncl P Q) = ncl (app S P) (fun rs i => Q (i::rs) (i+(S rs i).length)) := by
      funext rs i
      simp only [app,ncl,List.length_append,List.append_assoc,Nat.add_assoc]
    rw [e]
    refine close_all (R:=fun n => R n T) (fun {rs i} l g => ?_) fun n => ?_
    · have := hS.shp.pos l g
      exact q (by rw [List.length_cons,l]) (g.cons (by omega))
    · have e : cps (app S P) (fun rs i => Q (i::rs) (i+(S rs i).length)) n = app S (cps P Q n) := by
        funext rs i
        simp only [app,cps,List.length_append,List.append_assoc,Nat.add_assoc]
      rw [e]
      exact (h n).2 S T hS

/-- Copies of a piece that sees the start before it. -/
theorem Mv.times {S V : Pc} {T : Sem (k+1)} {F : Sem (k+2)} (hS : Mv k S T) (hV : Mv (k+1) V F) : ∀ n : ℕ,
    Mv k (cps S (fun rs i => V (i::rs) (i+(S rs i).length)) n) (F^[n] T)
  | 0 => by rw [cps_zero]; exact hS
  | n+1 => by
    rw [Function.iterate_succ_apply']
    refine Mv.congr (fun rs i l g => ?_) (hV.2 _ _ (hS.times hV n))
    have p := hS.shp.pos l g
    have g' : Gd (i::rs) (i+(S rs i).length) := g.cons (by omega)
    have s := hV.1.shift (by rw [List.length_cons,l]) g' g'.big le_rfl
      ((V (i::rs) (i+(S rs i).length)).length*n)
    rw [g'.keep _ le_rfl] at s
    rw [app,cps,cps,copies_succ,s]
    simp only [List.length_append,List.append_assoc,copy_len,Nat.add_assoc]

/-- A piece with its closing row. -/
def cloP (S : Pc) : Pc := fun rs i => S rs i ++ [nodeRow i (i+(S rs i).length)]

theorem Mv.clo : ∀ {k : ℕ} {S : Pc} {T : Sem (k+1)}, Mv k S T → Mv k (cloP S) (limS T)
  | 0, _, _, h => Moves.cap h
  | k+1, S, T, h => by
    refine ⟨⟨fun _ _ => by rw [cloP,List.length_append]; exact Nat.succ_pos _,
      fun {rs j c} l g hc cj d => ?_⟩,fun S0 T0 h0 => ?_⟩
    · have big := g.big
      have n := h.1.len l g hc cj d
      rw [cloP,lift_append,h.1.shift l g hc cj d,lift_row (by omega) (by omega) (by omega),cloP,n,sh,
        if_neg (by omega),show j+(S rs j).length+d = j+d+(S rs j).length by omega]
    · have e : app S0 (cloP S) = ncl S0 (fun rs i => S (i::rs) (i+(S0 rs i).length)) := by
        funext rs i
        simp only [app,cloP,ncl,List.append_assoc]
      rw [e]
      refine close_all (R:=fun n => T^[n] T0) (fun {rs i} l g => ?_) (h0.times h)
      have := h0.shp.pos l g
      exact h.1.pos (by rw [List.length_cons,l]) (g.cons (by omega))

/-- One closing row for every outer start. -/
def zr : List ℕ → ℕ → Pat
  | [], _ => []
  | r::rs, j => nodeRow r j :: zr rs (j+1)
def addZ (S : Pc) : Pc := fun rs i => S rs i ++ zr rs (i+(S rs i).length)
noncomputable def zv : (k : ℕ) → Sem (k+1) → Sem (k+1)
  | 0, T => T
  | k+1, T => fun T0 => zv k (limS (T T0))

theorem zr_shift : ∀ {rs : List ℕ} {j : ℕ}, Gd rs j → 4 < c → c ≤ j → ∀ d,
    liftAt c d (zr rs j) = zr (rs.map (sh c d)) (j+d)
  | [], _, _, _, _, _ => rfl
  | r::rs, j, g, hc, cj, d => by
    have b := g.low r List.mem_cons_self
    have g' : Gd rs (j+1) := ⟨fun s m => g.low s (List.mem_cons_of_mem _ m),
      fun s m => (g.lt s (List.mem_cons_of_mem _ m)).trans (Nat.lt_succ_self j),by have := g.big; omega⟩
    have s := zr_shift g' hc (by omega) d
    rw [zr,← List.singleton_append,lift_append,lift_row (by omega) (by omega) cj,s,List.map_cons,zr,
      show j+1+d = j+d+1 by omega]
    rfl

theorem Mv.addZ : ∀ {k : ℕ} {S : Pc} {T : Sem (k+1)}, Mv k S T → Mv k (addZ S) (zv k T)
  | 0, S, T, h => by
    refine Mv.congr (fun rs i l _ => ?_) h
    obtain rfl := List.length_eq_zero_iff.mp l
    rw [Gen.addZ,zr,List.append_nil]
  | k+1, S, T, h => by
    refine ⟨⟨fun l g => ?_,fun {rs j c} l g hc cj d => ?_⟩,fun S0 T0 h0 => ?_⟩
    · rw [Gen.addZ,List.length_append]; exact Nat.add_pos_left (h.1.pos l g) _
    · have n := h.1.len l g hc cj d
      rw [Gen.addZ,lift_append,h.1.shift l g hc cj d,zr_shift (g.mono (by omega)) hc (by omega),
        Gen.addZ,n,show j+(S rs j).length+d = j+d+(S rs j).length by omega]
    · have e : app S0 (Gen.addZ S) = Gen.addZ (cloP (app S0 S)) := by
        funext rs i
        simp only [app,Gen.addZ,cloP,zr,List.length_append,List.append_assoc,Nat.add_assoc,
          List.singleton_append,List.length_singleton]
      rw [e]
      exact ((h.2 S0 T0 h0).clo).addZ

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
