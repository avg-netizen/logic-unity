import LogicUnity.CrossRepo.RoadCrossRootHighRank

/-!
# CROSS-ROOT: a pointer into a closed word nested at any depth

`highS w b N`: the words `w 0, ..., w (N+1), b`; a row closing at the start of each `w j`, the last one
first; a row that points to the start of `b`. `Moves.high`: with `h` the action of the whole word, the
row acts as `h` closed `ω^...^ω` times, with `N+2` letters `ω`.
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
  {a : ℕ → O → O} {G : O → O} {L : ℕ → Pat} {z β : O}

/-- `b` and the closing rows for the start before it and all outer starts. -/
def tailQ (A : Pc) (b : ℕ → Pat) : Pc := fun rs i =>
  b (i+(A rs i).length) ++ zr (i::rs) (i+(A rs i).length+(b (i+(A rs i).length)).length)

/-- The piece after `n` copies. -/
def xiP (A : Pc) (b : ℕ → Pat) : ℕ → Pc
  | 0 => A
  | n+1 => addZ (cloP (cmp (xiP A b n) (wordP b)))

theorem xiP_mv {A : Pc} {T : Sem (k+1)} (hA : Mv k A T) (hb : Moves b g) : ∀ n,
    Mv k (xiP A b n) (xiF T g n)
  | 0 => hA
  | n+1 => (((xiP_mv hA hb n).comp (Mv.word hb k)).clo).addZ

theorem copies_eq {A : Pc} {T : Sem (k+1)} (hA : Mv k A T) (hb : Moves b g) (l : rs.length = k)
    (q : Gd rs i) : ∀ n, xiP A b n rs i = cps A (tailQ A b) n rs i
  | 0 => by rw [cps_zero]; rfl
  | n+1 => by
    have p := hA.shp.pos l q
    have big := q.big
    set j := i+(A rs i).length with hj
    have g' : Gd (i::rs) j := q.cons (by omega)
    set D := (tailQ A b rs i).length*n with hD
    have e : i+(xiP A b n rs i).length = j+D := by
      rw [copies_eq hA hb l q n,cps,List.length_append,copy_len]; omega
    have lb := len_shift hb.seg (j:=j) (by omega) D
    have s : liftAt j D (tailQ A b rs i) = b (j+D) ++ zr (i::rs) (j+D+(b (j+D)).length) := by
      rw [tailQ,← hj,lift_append,hb.seg.shift j (by omega) j (by omega) le_rfl D,
        zr_shift (g'.mono (by omega)) (by omega) (by omega),g'.keep _ le_rfl,lb,
        show j+(b j).length+D = j+D+(b j).length by omega]
    have t : xiP A b (n+1) rs i = xiP A b n rs i ++ (b (j+D) ++ zr (i::rs) (j+D+(b (j+D)).length)) := by
      rw [← e]
      simp only [xiP,addZ,cloP,cmp,wordP,zr,List.length_append,List.append_assoc,Nat.add_assoc,
        List.singleton_append,List.length_singleton]
    rw [t,copies_eq hA hb l q n,← s,cps,cps,copies_succ,← hj,hD,List.append_assoc]

/-- The row at type `k`. -/
def hiP (A : Pc) (b : ℕ → Pat) : Pc := ncl A (tailQ A b)

theorem hiP_mv {A : Pc} {T : Sem (k+1)} (hA : Mv k A T) (hb : Moves b g) :
    Mv k (hiP A b) (supS fun n => xiF T g (2^(n+1))) := by
  refine close_all (R:=xiF T g) (fun {rs i} l q => ?_) fun n =>
    (xiP_mv hA hb n).congr fun rs i l q => copies_eq hA hb l q n
  rw [tailQ,List.length_append]
  exact Nat.add_pos_left (hb.seg.pos (by have := q.big; omega)) _

/-- Put the outer words before a piece. -/
def dnP (w : ℕ → ℕ → Pat) : (k : ℕ) → Pc → Pc
  | 0, V => V
  | k+1, V => dnP w k (app (wordP (w k)) V)

theorem dnP_mv (hw : ∀ j, Moves (w j) (a j)) : ∀ {k : ℕ} {V : Pc} {F : Sem (k+1)}, Mv k V F →
    Mv 0 (dnP w k V) (dnF a k F)
  | 0, _, _, h => h
  | k+1, V, F, h => by
    have q := h.2 _ _ (Mv.word (hw k) k)
    exact dnP_mv (k:=k) (V:=app (wordP (w k)) V) hw q

theorem dnP_congr : ∀ {k : ℕ} {V : Pc}, (∀ j, j < k → w j = w' j) → dnP w k V = dnP w' k V
  | 0, _, _ => rfl
  | k+1, V, h => by
    rw [dnP,dnP,h k (Nat.lt_succ_self k)]
    exact dnP_congr fun j l => h j (l.trans (Nat.lt_succ_self k))

def highS (w : ℕ → ℕ → Pat) (b : ℕ → Pat) (N : ℕ) : ℕ → Pat :=
  dnP w (N+1) (hiP (wordP (w (N+1))) b) []

theorem highS_congr (h : ∀ j, j ≤ N+1 → w j = w' j) : highS w b N = highS w' b N := by
  rw [highS,highS,h (N+1) le_rfl,dnP_congr fun j l => h j l.le]

/-- The word `w 0 ... w j`. -/
def wdsS (w : ℕ → ℕ → Pat) : ℕ → ℕ → Pat
  | 0 => w 0
  | j+1 => Calc.two (wdsS w j) (w (j+1))

theorem wds_moves (hw : ∀ j, Moves (w j) (a j)) : ∀ j, Moves (wdsS w j) (wds a j)
  | 0 => hw 0
  | j+1 => (wds_moves hw j).two (hw (j+1))

theorem wds_ge (hw : ∀ j, Moves (w j) (a j)) : ∀ {n j : ℕ}, j ≤ n → ∀ r, a j r ≤ wds a n r
  | 0, j, l, r => by obtain rfl := Nat.le_zero.mp l; exact le_rfl
  | n+1, j, l, r => by
    rcases Nat.lt_or_eq_of_le l with l|rfl
    · exact (wds_ge hw (Nat.lt_succ_iff.mp l) r).trans ((hw (n+1)).le _)
    · exact (hw (n+1)).mono ((wds_moves hw n).le r)

/-- **The rank at depth `N+2`.** Words after `w (N+1)` are not used. -/
theorem Moves.high (hw : ∀ j, j ≤ N+1 → Moves (w j) (a j)) (hb : Moves b g) :
    Moves (highS w b N) (powF (g ∘ wds a (N+1)) (twr N ((ω:O)^(ω:O)))) := by
  have wc : ∀ (a a' : ℕ → O → O) n, (∀ j, j ≤ n → a j = a' j) → wds a n = wds a' n := fun a a' n => by
    induction n with
    | zero => intro h; exact h 0 le_rfl
    | succ n ih => intro h; rw [wds,wds,h _ le_rfl,ih fun j l => h j (l.trans (Nat.le_succ n))]
  set v : ℕ → ℕ → Pat := fun j => w (min j (N+1)) with hv
  set d : ℕ → O → O := fun j => a (min j (N+1)) with hd
  have mv : ∀ j, Moves (v j) (d j) := fun j => hw _ (min_le_right _ _)
  rw [highS_congr (w':=v) fun j l => by rw [hv]; dsimp only; rw [min_eq_left l],
    wc a d _ fun j l => by rw [hd]; dsimp only; rw [min_eq_left l]]
  have W := (wds_moves mv (N+1)).two hb
  have dj : ∀ j r, d j r ≤ (g ∘ wds d (N+1)) r := fun j r => by
    refine le_trans ?_ (hb.le _)
    have e : d j = d (min j (N+1)) := by rw [hd]; dsimp only; rw [min_assoc,min_self]
    rw [e]
    exact wds_ge mv (min_le_right _ _) r
  rw [← high_value (a:=d) (g:=g) W.mono W.le hb.le (fun j => (mv j).le) (fun _ => le_rfl) hb.mono
    (fun r => hb.mono ((wds_moves mv (N+1)).le r)) (fun j => (mv j).mono) dj]
  exact dnP_mv mv (hiP_mv (Mv.word (mv (N+1)) (N+1)) hb)

/-- The end is exact in a window, given any tape body of the rank of the tower. -/
theorem high_exact (j : Jumps L G) (ez : (ω:O)^z = z) (hw : ∀ j, j ≤ N+1 → Moves (w j) (a j))
    (hb : Moves b g) {S : ℕ → Pat} (hS : Moves S (g ∘ wds a (N+1))) (p : Pass G z S β) (h : 0 < β)
    {W : Pat} {t : O} (ht : t = twr N ((ω:O)^(ω:O))) (t0 : t ≠ 0) (hW : Block W ((ω:O)^t)) :
    Exact G z (highS w b N) (β*(ω:O)^t) := fun V α r hV l m => by
  have ne : (ω:O)^t ≠ 1 := (one_lt_opow.mpr ⟨one_lt_omega0,t0⟩).ne'
  have x := p.over j ez h hW ne hV l m
  have y := ((hS.over hW).run hV l m.eps).1
  rw [log_pow,ht] at y
  rw [hasRankRaw_unique x.rank y.rank]
  exact ((Moves.high hw hb).run hV l m.eps).1

/-! ## Depth two is `nestS` -/

theorem high_zero (w : ℕ → ℕ → Pat) (b : ℕ → Pat) : highS w b 0 = nestS (w 0) (w 1) b := by
  funext i
  simp only [highS,dnP,app,hiP,ncl,tailQ,wordP,zr,nestS,List.length_append,List.length_cons,
    List.length_nil,List.append_assoc,Nat.add_assoc,List.cons_append,List.nil_append,Nat.zero_add,
    Nat.reduceAdd]

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
