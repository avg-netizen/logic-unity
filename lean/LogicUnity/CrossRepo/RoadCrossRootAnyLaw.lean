import LogicUnity.CrossRepo.RoadCrossRootHighFlat

/-!
# CROSS-ROOT: words and closings after a cut, at every type

After a cut inside nested closed words come, for each enclosing start (the nearest first), a list of
items: a word, or a row closing to that start. `itP`/`tmF`: the items of the piece's own start; `addQ`/`zq`:
the items of all outer starts. `cutP`: the row that points to the cut.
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
variable {k : ℕ} {rs : List ℕ} {r i j c : ℕ} {f g : O → O} {b : ℕ → Pat}

/-- A word with its action. -/
abbrev Mw := {p : (ℕ → Pat) × (O → O) // Moves p.1 p.2}
/-- A closing row (`none`) or a word. -/
abbrev Itm := Option Mw

def itR : List Itm → ℕ → ℕ → Pat
  | [], _, _ => []
  | none::l, r, j => nodeRow r j :: itR l r (j+1)
  | some c::l, r, j => c.1.1 j ++ itR l r (j+(c.1.1 j).length)

def itP : List Itm → Pc → Pc
  | [], V => V
  | none::l, V => itP l (cloP V)
  | some c::l, V => itP l (cmp V (wordP c.1.1))

noncomputable def tmF (k : ℕ) : List Itm → Sem (k+1) → Sem (k+1)
  | [], T => T
  | none::l, T => tmF k l (limS T)
  | some c::l, T => tmF k l (fun x => upw k c.1.2 (T x))

theorem itP_rows : ∀ (l : List Itm) (V : Pc) (rs : List ℕ) (i : ℕ),
    itP l V rs i = V rs i ++ itR l i (i+(V rs i).length)
  | [], V, rs, i => by rw [itP,itR,List.append_nil]
  | none::l, V, rs, i => by
    rw [itP,itP_rows l,itR,cloP,List.length_append,List.append_assoc,← Nat.add_assoc]; rfl
  | some c::l, V, rs, i => by
    rw [itP,itP_rows l,itR,cmp,wordP,List.length_append,List.append_assoc,← Nat.add_assoc]

theorem Mv.items : ∀ (l : List Itm) {V : Pc} {T : Sem (k+1)}, Mv k V T → Mv k (itP l V) (tmF k l T)
  | [], _, _, h => h
  | none::l, _, _, h => Mv.items l h.clo
  | some c::l, _, _, h => Mv.items l (h.comp (Mv.word c.2 k))

theorem itR_shift : ∀ (l : List Itm) {r j : ℕ}, 4 < r → r < j → 4 < c → c ≤ j → ∀ d,
    liftAt c d (itR l r j) = itR l (sh c d r) (j+d)
  | [], _, _, _, _, _, _, _ => rfl
  | none::l, r, j, hr, rj, hc, cj, d => by
    rw [itR,← List.singleton_append,lift_append,lift_row (by omega) (by omega) cj,
      itR_shift l hr (by omega) hc (by omega) d,itR,show j+1+d = j+d+1 by omega]
    rfl
  | some b::l, r, j, hr, rj, hc, cj, d => by
    have s := b.2.seg.shift j (by omega) c hc cj d
    have n : (b.1.1 (j+d)).length = (b.1.1 j).length := by rw [← s,Above.lift_len]
    rw [itR,lift_append,s,itR_shift l hr (by omega) hc (by omega) d,itR,n,
      show j+(b.1.1 j).length+d = j+d+(b.1.1 j).length by omega]

/-- The items of the outer starts. -/
def qr (I : ℕ → List Itm) : ℕ → List ℕ → ℕ → Pat
  | 0, _, _ => []
  | _+1, [], _ => []
  | k+1, r::rs, j => itR (I k) r j ++ qr I k rs (j+(itR (I k) r j).length)

theorem qr_shift (I : ℕ → List Itm) : ∀ (k : ℕ) {rs : List ℕ} {j : ℕ}, Gd rs j → 4 < c → c ≤ j → ∀ d,
    liftAt c d (qr I k rs j) = qr I k (rs.map (sh c d)) (j+d)
  | 0, _, _, _, _, _, _ => rfl
  | _+1, [], _, _, _, _, _ => rfl
  | k+1, r::rs, j, g, hc, cj, d => by
    have b := g.low r List.mem_cons_self
    have l := g.lt r List.mem_cons_self
    have g' : Gd rs j := ⟨fun s m => g.low s (List.mem_cons_of_mem _ m),
      fun s m => g.lt s (List.mem_cons_of_mem _ m),g.big⟩
    have s := itR_shift (I k) b l hc cj d
    have n : (itR (I k) (sh c d r) (j+d)).length = (itR (I k) r j).length := by rw [← s,Above.lift_len]
    rw [qr,lift_append,s,qr_shift I k (g'.mono (Nat.le_add_right _ _)) hc (by omega) d,List.map_cons,qr,n,
      show j+(itR (I k) r j).length+d = j+d+(itR (I k) r j).length by omega]

def addQ (I : ℕ → List Itm) (k : ℕ) (V : Pc) : Pc := fun rs i => V rs i ++ qr I k rs (i+(V rs i).length)

noncomputable def zq (I : ℕ → List Itm) : (k : ℕ) → Sem (k+1) → Sem (k+1)
  | 0, T => T
  | k+1, T => fun T0 => zq I k (tmF k (I k) (T T0))

theorem Mv.outer (I : ℕ → List Itm) : ∀ {k : ℕ} {V : Pc} {T : Sem (k+1)}, Mv k V T →
    Mv k (addQ I k V) (zq I k T)
  | 0, V, T, h => by
    refine Mv.congr (fun rs i l _ => ?_) h
    rw [addQ,qr,List.append_nil]
  | k+1, V, T, h => by
    refine ⟨⟨fun l g => ?_,fun {rs j c} l g hc cj d => ?_⟩,fun S0 T0 h0 => ?_⟩
    · rw [addQ,List.length_append]; exact Nat.add_pos_left (h.1.pos l g) _
    · have n := h.1.len l g hc cj d
      rw [addQ,lift_append,h.1.shift l g hc cj d,qr_shift I _ (g.mono (by omega)) hc (by omega),
        addQ,n,show j+(V rs j).length+d = j+d+(V rs j).length by omega]
    · have e : app S0 (addQ I (k+1) V) = addQ I k (itP (I k) (app S0 V)) := by
        funext rs i
        rw [addQ,itP_rows]
        simp only [app,addQ,qr,List.length_append,List.append_assoc,Nat.add_assoc]
      rw [e]
      exact Mv.outer I (Mv.items (I k) (h.2 S0 T0 h0))

/-! ## Copies -/

/-- `b` and all items after it. -/
def tailC (I : ℕ → List Itm) (k : ℕ) (A : Pc) (b : ℕ → Pat) : Pc := fun rs i =>
  b (i+(A rs i).length) ++ qr I (k+1) (i::rs) (i+(A rs i).length+(b (i+(A rs i).length)).length)

def ciP (I : ℕ → List Itm) (k : ℕ) (A : Pc) (b : ℕ → Pat) : ℕ → Pc
  | 0 => A
  | n+1 => addQ I k (itP (I k) (cmp (ciP I k A b n) (wordP b)))

noncomputable def ciF (I : ℕ → List Itm) (k : ℕ) (T : Sem (k+1)) (g : O → O) : ℕ → Sem (k+1)
  | 0 => T
  | n+1 => zq I k (tmF k (I k) (fun x => upw k g (ciF I k T g n x)))

theorem ciP_mv (I : ℕ → List Itm) {A : Pc} {T : Sem (k+1)} (hA : Mv k A T) (hb : Moves b g) : ∀ n,
    Mv k (ciP I k A b n) (ciF I k T g n)
  | 0 => hA
  | n+1 => Mv.outer I (Mv.items (I k) ((ciP_mv I hA hb n).comp (Mv.word hb k)))

theorem ciP_step (I : ℕ → List Itm) (A : Pc) (n : ℕ) (rs : List ℕ) (i : ℕ) : ciP I k A b (n+1) rs i =
    ciP I k A b n rs i ++ (b (i+(ciP I k A b n rs i).length) ++ qr I (k+1) (i::rs)
      (i+(ciP I k A b n rs i).length+(b (i+(ciP I k A b n rs i).length)).length)) := by
  rw [ciP,addQ,itP_rows]
  simp only [cmp,wordP,qr,List.length_append,List.append_assoc,Nat.add_assoc]

theorem ci_eq (I : ℕ → List Itm) {A : Pc} {T : Sem (k+1)} (hA : Mv k A T) (hb : Moves b g)
    (l : rs.length = k) (q : Gd rs i) : ∀ n, ciP I k A b n rs i = cps A (tailC I k A b) n rs i
  | 0 => by rw [cps_zero]; rfl
  | n+1 => by
    have p := hA.shp.pos l q
    have big := q.big
    set j := i+(A rs i).length with hj
    have g' : Gd (i::rs) j := q.cons (by omega)
    set D := (tailC I k A b rs i).length*n with hD
    have e : i+(ciP I k A b n rs i).length = j+D := by
      rw [ci_eq I hA hb l q n,cps,List.length_append,copy_len]; omega
    have lb := len_shift hb.seg (j:=j) (by omega) D
    have s : liftAt j D (tailC I k A b rs i) =
        b (j+D) ++ qr I (k+1) (i::rs) (j+D+(b (j+D)).length) := by
      rw [tailC,← hj,lift_append,hb.seg.shift j (by omega) j (by omega) le_rfl D,
        qr_shift I _ (g'.mono (by omega)) (by omega) (by omega),g'.keep _ le_rfl,lb,
        show j+(b j).length+D = j+D+(b j).length by omega]
    rw [ciP_step,e,ci_eq I hA hb l q n,← s,cps,cps,copies_succ,← hj,hD,List.append_assoc]

/-- The row that points to the cut. -/
def cutP (I : ℕ → List Itm) (k : ℕ) (A : Pc) (b : ℕ → Pat) : Pc := ncl A (tailC I k A b)

theorem cutP_mv (I : ℕ → List Itm) {A : Pc} {T : Sem (k+1)} (hA : Mv k A T) (hb : Moves b g) :
    Mv k (cutP I k A b) (supS fun n => ciF I k T g (2^(n+1))) := by
  refine close_all (R:=ciF I k T g) (fun {rs i} l q => ?_) fun n =>
    (ciP_mv I hA hb n).congr fun rs i l q => ci_eq I hA hb l q n
  rw [tailC,List.length_append]
  exact Nat.add_pos_left (hb.seg.pos (by have := q.big; omega)) _

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
