import LogicUnity.CrossRepo.RoadCrossRootWqoParse
import LogicUnity.CrossRepo.RoadCrossRootWqoFac

/-!
# CROSS-ROOT: the normal form of a tape

`nfT U`, computed from the rows alone: the shortest bottom such that the rest is a word (`peelT`), the canonical word, the forms of
the parts of all its steps, and the forms of the factors of its placed blocks (`fac`). A bottom that is a `stub` is opened; any other bottom is kept literally.
* `nf_rows`: the rows can be read back, so `nfT` is injective.
* **`Tr.nf_tape`**: the form `Tr.nf s` computed from a described tree is `nfT s.rows`. So it is the same for all described trees of a tape.
* `work_le`: over all recursive calls, at most `n³` rows are handed to the word reader for a tape of `n` rows.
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
variable {D D' : Desc} {k k' : SKey} {c c' : Cnf} {U V X : Pat} {j n : ℕ}

mutual
/-- Forms of tapes. -/
inductive Fm
  | lit (U : Pat)
  | stub (V : Fm)
  | row (B : Fm) (c : Co) (ps ls : Fms)
/-- Lists of forms of steps and letters. -/
inductive Fms
  | nil
  | eps (t : Fms)
  | ins (i : ℕ) (P Q : Fm) (t : Fms)
  | lt (X : Fm) (t : Fms)
end

def Fms.app : Fms → Fms → Fms
  | .nil, t => t
  | .eps s, t => .eps (s.app t)
  | .ins i P Q s, t => .ins i P Q (s.app t)
  | .lt X s, t => .lt X (s.app t)

/-- The rows of a form. -/
def Fm.rows : Fm → Pat
  | .lit U => U
  | .stub V => innRows V.rows
  | .row B c _ _ => B.rows ++ c.den (slot B.rows)

/-! ## The bottom -/

/-- Try the slots from `m` on. -/
def peelF (U : Pat) : ℕ → ℕ → Option (ℕ × Co)
  | 0, _ => none
  | f+1, m => match Co.pw (4+m) (U.drop m) with
    | some d => some (m,d)
    | none => peelF U f (m+1)

/-- **The shortest bottom, and the word over it.** -/
def peelT (U : Pat) : Option (ℕ × Co) := peelF U (U.length-1) 1

/-- `d` is a word over the first `m` rows of `U`. -/
def WordAt (U : Pat) (m : ℕ) (d : Co) : Prop := (0 < m ∧ m < U.length) ∧ d.Good (4+m) ∧ d.den (4+m) = U.drop m

theorem peelF_some {U : Pat} : ∀ {f m x : ℕ} {d : Co}, 0 < m → f+m = U.length → peelF U f m = some (x,d) →
    WordAt U x d ∧ d.canon = d ∧ ∀ y, m ≤ y → y < x → ∀ e, ¬ WordAt U y e
  | 0, _, _, _, _, _, h => by cases h
  | f+1, m, x, d, hm, l, h => by
    rw [peelF] at h
    cases q : Co.pw (4+m) (U.drop m) with
    | some e =>
      rw [q] at h
      cases h
      obtain ⟨a,b,c⟩ := (Co.pw_iff (by omega)).mp q
      exact ⟨⟨⟨hm,by omega⟩,a,b⟩,c,fun y p r => by omega⟩
    | none =>
      rw [q] at h
      obtain ⟨a,b,c⟩ := peelF_some (Nat.succ_pos m) (by omega) h
      refine ⟨a,b,fun y p r e o => ?_⟩
      rcases Nat.eq_or_lt_of_le p with rfl|p
      · have := Co.pw_word (by omega) o.2.1
        rw [o.2.2,q] at this; cases this
      · exact c y p r e o

theorem peelF_none {U : Pat} : ∀ {f m : ℕ}, 0 < m → f+m = U.length → peelF U f m = none → ∀ y, m ≤ y → ∀ e, ¬ WordAt U y e
  | 0, m, _, l, _ => by
    intro y p e o
    have h1 : m < U.length := Nat.lt_of_le_of_lt p o.1.2
    rw [Nat.zero_add] at l
    exact absurd l h1.ne
  | f+1, m, hm, l, h => by
    rw [peelF] at h
    cases q : Co.pw (4+m) (U.drop m) with
    | some e => rw [q] at h; cases h
    | none =>
      rw [q] at h
      intro y p e o
      rcases Nat.eq_or_lt_of_le p with rfl|p
      · have := Co.pw_word (by omega) o.2.1
        rw [o.2.2,q] at this; cases this
      · exact peelF_none (Nat.succ_pos m) (by omega) h y p e o

/-- The bottom and the word are the only ones with this property. -/
theorem peel_some {m : ℕ} {d : Co} : peelT U = some (m,d) ↔ WordAt U m d ∧ d.canon = d ∧ ∀ y < m, ∀ e, ¬ WordAt U y e := by
  have key : ∀ {m d}, peelT U = some (m,d) → WordAt U m d ∧ d.canon = d ∧ ∀ y < m, ∀ e, ¬ WordAt U y e := by
    intro m d h
    unfold peelT at h
    rcases Nat.lt_or_ge U.length 1 with l|l
    · rw [show U.length-1 = 0 by omega] at h; cases h
    · obtain ⟨a,b,c⟩ := peelF_some Nat.one_pos (by omega) h
      exact ⟨a,b,fun y p e o => c y o.1.1 p e o⟩
  refine ⟨key,fun ⟨a,b,c⟩ => ?_⟩
  cases q : peelT U with
  | none =>
    unfold peelT at q
    have := a.1
    exact absurd a (peelF_none Nat.one_pos (by omega) q m a.1.1 d)
  | some x =>
    obtain ⟨x,e⟩ := x
    obtain ⟨a',b',c'⟩ := key q
    obtain rfl : x = m := by
      rcases Nat.lt_trichotomy x m with l|l|l
      · exact absurd a' (c x l e)
      · exact l
      · exact absurd a (c' m l d)
    have := (Co.den_canon (j:=4+x) (by have := a.1.1; omega) a'.2.1.1 a.2.1.1).mp (a'.2.2.trans a.2.2.symm)
    rw [b,b'] at this
    rw [this]

theorem peel_none : peelT U = none ↔ ∀ y e, ¬ WordAt U y e := by
  constructor
  · intro h y e o
    have := o.1
    unfold peelT at h
    exact peelF_none Nat.one_pos (by omega) h y o.1.1 e o
  · intro h
    cases q : peelT U with
    | none => rfl
    | some x => exact absurd (peel_some.mp q).1 (h _ _)

/-- A word over a tape goes with the word that the tape has. -/
theorem peel_app {B : Pat} {w : Co} (hB : 0 < B.length) (g : w.Good (4+B.length)) : peelT (B ++ w.den (4+B.length)) = match peelT B with
    | none => some (B.length,w.canon)
    | some (m,u) => some (m,(Co.cat u w).canon) := by
  have p := g.1.pos
  -- a word over an earlier slot gives one over a shorter bottom of `B`
  have back : ∀ y e, y < B.length → WordAt (B ++ w.den (4+B.length)) y e → ∃ u, WordAt B y u := by
    intro y e l o
    have d := o.2.2
    rw [List.drop_append_of_le_length l.le] at d
    have s : 4+y+(B.drop y).length = 4+B.length := by rw [List.length_drop]; omega
    obtain ⟨u,a,b,_⟩ := Co.suffix_good (A:=B.drop y) (d:=w) (by have := o.1.1; omega) o.2.1
      (by intro q; have := congrArg List.length q; rw [List.length_drop,List.length_nil] at this; omega) (by rw [s]; exact g) (by rw [s]; exact d)
    exact ⟨u,⟨o.1.1,l⟩,a,b⟩
  cases q : peelT B with
  | none =>
    obtain ⟨a,b⟩ := Co.good_canon (by omega) g
    refine peel_some.mpr ⟨⟨⟨hB,by rw [List.length_append]; omega⟩,a,by rw [b,List.drop_left]⟩,Co.canon_canon w,fun y l e o => ?_⟩
    obtain ⟨u,o⟩ := back y e l o
    exact peel_none.mp q y u o
  | some x =>
    obtain ⟨m,u⟩ := x
    obtain ⟨a,b,c⟩ := peel_some.mp q
    have a1 := a.1
    have s : 4+m+(u.den (4+m)).length = 4+B.length := by rw [a.2.2,List.length_drop]; have := a.1; omega
    have gg : (Co.cat u w).Good (4+m) := Co.good_cat.mpr ⟨a.2.1,by rw [s]; exact g⟩
    obtain ⟨a',b'⟩ := Co.good_canon (by omega) gg
    refine peel_some.mpr ⟨⟨⟨a.1.1,by rw [List.length_append]; have := a.1; omega⟩,a',?_⟩,Co.canon_canon _,fun y l e o => ?_⟩
    · rw [b',Co.den,s,a.2.2,List.drop_append_of_le_length a.1.2.le]
    · obtain ⟨u',o⟩ := back y e (l.trans a.1.2) o
      exact c y l u' o

/-- There is no word at the end of a `stub`. -/
theorem peel_stub (V : Pat) : peelT (innRows V) = none := by
  refine peel_none.mpr fun y e o => ?_
  have r := stub_rows V
  have l : (innRows V).length = V.length+3 := by rw [r,List.length_append]; rfl
  have h := o.1
  have d := o.2.2
  rcases Nat.lt_or_ge V.length y with g|g
  · have f := e.first_stubG (by omega) o.2.1
    rw [d,r,List.drop_append,List.drop_eq_nil_of_le g.le,List.nil_append] at f
    have m := List.mem_of_getElem? f
    rw [show y-V.length = (y-V.length-1)+1 by omega,List.drop_succ_cons] at m
    have m := List.mem_of_mem_drop m
    have t3 := tgt_stub (4+y)
    rcases List.mem_cons.mp m with m|m
    · rw [m,slot4,tgt_node (by omega)] at t3; have := Option.some.inj t3; omega
    · rw [List.mem_singleton.mp m,slot4,tgt_node (by omega)] at t3; have := Option.some.inj t3; omega
  · rw [r,List.drop_append_of_le_length g] at d
    have s : slot V = 4+y+(V.drop y).length := by rw [slot4,List.length_drop]; omega
    rw [s] at d
    exact Co.no_stubG (by omega) o.2.1 d

/-! ## The program -/

/-- The forms of the steps. -/
def stF (g : Pat → Fm) : List (ℕ × Pat) → Fms
  | [] => .nil
  | t::l => match stepOf t.1 t.2 with
    | some (some (i,P,Q)) => .ins i (g P) (g Q) (stF g l)
    | _ => .eps (stF g l)
def lvF (g : Pat → Fm) : List Pat → Fms
  | [] => .nil
  | X::l => .lt (g X) (lvF g l)
/-- A bottom: a `stub`, or literal rows. -/
def baF (g : Pat → Fm) (U : Pat) : Fm :=
  if U = innRows (U.take (U.length-3)) then .stub (g (U.take (U.length-3))) else .lit U

/-- One level of the normal form; `g` is used for the parts. -/
def nf1 (g : Pat → Fm) (U : Pat) : Fm := match peelT U with
  | none => baF g U
  | some (m,d) => .row (baF g (U.take m)) d (stF g (d.steps (4+m))) (lvF g d.facs)

def nfF : ℕ → Pat → Fm
  | 0, U => .lit U
  | n+1, U => nf1 (nfF n) U

/-- **The normal form of a tape.** -/
def nfT (U : Pat) : Fm := nfF (U.length+1) U

/-! ## The tapes of the recursive calls -/

def stK : List (ℕ × Pat) → List Pat
  | [] => []
  | t::l => match stepOf t.1 t.2 with
    | some (some (_,P,Q)) => P::Q::stK l
    | _ => stK l
def baK (U : Pat) : List Pat := if U = innRows (U.take (U.length-3)) then [U.take (U.length-3)] else []
/-- The tapes for which `nf1` calls `g`. -/
def kids (U : Pat) : List Pat := match peelT U with
  | none => baK U
  | some (m,d) => baK (U.take m) ++ (stK (d.steps (4+m)) ++ d.facs)

def tot (l : List Pat) : ℕ := (l.map List.length).sum

theorem tot_append (a b : List Pat) : tot (a ++ b) = tot a+tot b := by simp [tot]

theorem stF_congr {g g' : Pat → Fm} : ∀ {l : List (ℕ × Pat)}, (∀ V ∈ stK l, g V = g' V) → stF g l = stF g' l
  | [], _ => rfl
  | t::l, h => by
    rw [stF,stF]; rw [stK] at h
    split at h
    · next i P Q q =>
      rw [h P List.mem_cons_self,h Q (List.mem_cons_of_mem _ List.mem_cons_self),
        stF_congr fun V m => h V (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m))]
    · next q =>
      rw [stF_congr h]

theorem lvF_congr {g g' : Pat → Fm} : ∀ {l : List Pat}, (∀ V ∈ l, g V = g' V) → lvF g l = lvF g' l
  | [], _ => rfl
  | X::l, h => by rw [lvF,lvF,h X List.mem_cons_self,lvF_congr fun V m => h V (List.mem_cons_of_mem _ m)]

theorem baF_congr {g g' : Pat → Fm} (h : ∀ V ∈ baK U, g V = g' V) : baF g U = baF g' U := by
  unfold baF; unfold baK at h
  split_ifs at h ⊢ with q
  · rw [h _ List.mem_cons_self]
  · rfl

/-- `nf1` uses `g` only on the tapes in `kids`. -/
theorem nf1_congr {g g' : Pat → Fm} (h : ∀ V ∈ kids U, g V = g' V) : nf1 g U = nf1 g' U := by
  unfold nf1; unfold kids at h
  split at h
  · exact baF_congr h
  · next m d q =>
    rw [baF_congr fun V m => h V (List.mem_append_left _ m),
      stF_congr fun V m => h V (List.mem_append_right _ (List.mem_append_left _ m)),
      lvF_congr fun V m => h V (List.mem_append_right _ (List.mem_append_right _ m))]

theorem baK_tot : baK U = [] ∨ tot (baK U)+3 = U.length := by
  unfold baK
  split_ifs with q
  · right
    have := congrArg List.length q
    rw [stub_rows,List.length_append] at this
    simp only [tot,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.length_cons,List.length_nil] at this ⊢
    omega
  · exact .inl rfl

theorem stK_tot : ∀ l : List (ℕ × Pat), (∀ t ∈ l, 4 < t.1 ∧ t.2 ≠ []) → tot (stK l)+l.length ≤ (l.map fun t => t.2.length).sum
  | [], _ => le_rfl
  | t::l, h => by
    have ih := stK_tot l fun t m => h t (List.mem_cons_of_mem _ m)
    obtain ⟨a,b⟩ := h t List.mem_cons_self
    have p := List.length_pos_iff.mpr b
    rw [stK,List.map_cons,List.sum_cons,List.length_cons]
    split
    · next i P Q q =>
      have := congrArg List.length ((stepOf_iff a).mp q).2
      rw [show (Sc.step (some (i,P,Q))) t.1 = stp i P Q t.1 from rfl,stp_len] at this
      simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
      omega
    · omega

namespace Co

theorem steps_full : ∀ (e : Co) (j : ℕ), e.Full → (∀ t ∈ e.steps j, t.2 ≠ []) ∧ 0 < (e.steps j).length
  | .st T, j, h => ⟨fun t m => by rw [List.mem_singleton.mp m]; exact h,Nat.one_pos⟩
  | .cat a b, j, h => by
    obtain ⟨x,y⟩ := a.steps_full j h.1
    obtain ⟨z,_⟩ := b.steps_full (j+(a.den j).length) h.2
    refine ⟨fun t m => (List.mem_append.mp m).elim (x t) (z t),?_⟩
    rw [steps,List.length_append]; omega
  | .ov a _, j, h => a.steps_full j h
  | .mk a _ _, j, h => a.steps_full j h

/-- The steps and the factors of the placed blocks are disjoint parts of the rows. -/
theorem den_parts : ∀ (e : Co) (j : ℕ), ((e.steps j).map fun t => t.2.length).sum+tot e.facs ≤ (e.den j).length
  | .st T, j => by simp [steps,facs,tot,den]
  | .cat a b, j => by
    have x := a.den_parts j
    have y := b.den_parts (j+(a.den j).length)
    rw [steps,facs,den,List.map_append,List.sum_append,tot_append,List.length_append]; omega
  | .ov a X, j => by
    have x := a.den_parts j
    rw [steps,facs,den,tot_append,List.length_append,relabel_length,show tot (fac X) = X.length from fac_len X]; omega
  | .mk a x v, j => by
    have x := a.den_parts j
    rw [steps,facs,den,List.length_append]; omega

end Co

/-- **The tapes of the recursive calls together are shorter than the tape.** -/
theorem kids_tot : kids U = [] ∨ tot (kids U)+1 ≤ U.length := by
  unfold kids
  split
  · rcases baK_tot (U:=U) with h|h
    · exact .inl h
    · right; omega
  · next m d q =>
    right
    obtain ⟨a,_,_⟩ := peel_some.mp q
    have f := a.2.1.1.full
    obtain ⟨x,y⟩ := d.steps_full (4+m) f
    have g := stK_tot (d.steps (4+m)) fun t h => ⟨by have := d.steps_ge _ t h; have := a.1; omega,x t h⟩
    have e := d.den_parts (4+m)
    rw [a.2.2,List.length_drop] at e
    have b : tot (baK (U.take m)) ≤ m := by
      rcases baK_tot (U:=U.take m) with h|h
      · rw [h]; exact Nat.zero_le _
      · rw [List.length_take] at h; omega
    rw [tot_append,tot_append]
    have := a.1
    omega

theorem kid_lt (h : V ∈ kids U) : V.length < U.length := by
  rcases kids_tot (U:=U) with q|q
  · rw [q] at h; cases h
  · have : V.length ≤ tot (kids U) := List.single_le_sum (by simp) _ (List.mem_map_of_mem h)
    omega

theorem nfF_fuel : ∀ (n m : ℕ) (U : Pat), U.length < n → U.length < m → nfF n U = nfF m U
  | 0, _, _, h, _ => by omega
  | _+1, 0, _, _, h => by omega
  | n+1, m+1, U, h, h' => nf1_congr fun V k => by
    have := kid_lt k
    exact nfF_fuel n m V (by omega) (by omega)

/-- **The equation of the normal form.** -/
theorem nf_eq (U : Pat) : nfT U = nf1 nfT U := nf1_congr fun V k => by
  have := kid_lt k
  exact nfF_fuel _ _ V (by omega) (by omega)

/-! ## The work -/

/-- The rows handed to the word reader by `peelF`. -/
def peelW (U : Pat) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | f+1, m => (U.drop m).length+match Co.pw (4+m) (U.drop m) with
    | some _ => 0
    | none => peelW U f (m+1)

/-- The rows handed to the word reader in all recursive calls. -/
def workF : ℕ → Pat → ℕ
  | 0, _ => 0
  | n+1, U => peelW U (U.length-1) 1+((kids U).map (workF n)).sum

def work (U : Pat) : ℕ := workF (U.length+1) U

theorem peelW_le (U : Pat) : ∀ f m : ℕ, peelW U f m ≤ f*U.length
  | 0, _ => by rw [peelW]; exact Nat.zero_le _
  | f+1, m => by
    have := peelW_le U f (m+1)
    have l : (U.drop m).length ≤ U.length := by rw [List.length_drop]; omega
    rw [peelW,Nat.succ_mul]
    split <;> omega

theorem cube_sum : ∀ l : List Pat, (l.map fun V => V.length^3).sum ≤ (tot l)^3
  | [] => by simp [tot]
  | V::l => by
    have ih := cube_sum l
    have e : tot (V::l) = V.length+tot l := by simp [tot]
    rw [List.map_cons,List.sum_cons,e]
    generalize V.length = a at *
    generalize tot l = b at *
    calc a^3+_ ≤ a^3+b^3 := by omega
      _ ≤ (a+b)^3 := by nlinarith [Nat.zero_le (a*b*(a+b)),show (a+b)^3 = a^3+b^3+3*(a*b*(a+b)) by ring]

theorem workF_le : ∀ (n : ℕ) (U : Pat), workF n U ≤ U.length^3
  | 0, _ => Nat.zero_le _
  | n+1, U => by
    rw [workF]
    have p := peelW_le U (U.length-1) 1
    have s : ((kids U).map (workF n)).sum ≤ ((kids U).map fun V => V.length^3).sum :=
      List.sum_le_sum fun V _ => workF_le n V
    have c := cube_sum (kids U)
    rcases kids_tot (U:=U) with q|q
    · rw [q] at s ⊢
      simp only [List.map_nil,List.sum_nil] at s ⊢
      cases h : U.length with
      | zero => rw [h] at p; simpa using p
      | succ l =>
        rw [h] at p
        have : (l+1-1)*(l+1) ≤ (l+1)^3 := by rw [Nat.add_sub_cancel]; nlinarith [Nat.zero_le (l^3),Nat.zero_le (l^2)]
        omega
    · obtain ⟨l,h⟩ : ∃ l, U.length = l+1 := ⟨U.length-1,by omega⟩
      rw [h] at p q ⊢
      rw [Nat.add_sub_cancel] at p ⊢
      have t : (tot (kids U))^3 ≤ l^3 := Nat.pow_le_pow_left (by omega) 3
      have : l*(l+1)+l^3 ≤ (l+1)^3 := by nlinarith [Nat.zero_le (l^2)]
      omega

/-- **At most `n³` rows are handed to the word reader** for a tape of `n` rows, over all recursive calls. -/
theorem work_le (U : Pat) : work U ≤ U.length^3 := workF_le _ U

/-! ## Reading back -/

theorem baF_rows {g : Pat → Fm} (h : ∀ V ∈ baK U, (g V).rows = V) : (baF g U).rows = U := by
  unfold baF; unfold baK at h
  split_ifs at h ⊢ with q
  · rw [Fm.rows,h _ List.mem_cons_self]; exact q.symm
  · rfl

/-- **The normal form keeps the tape.** -/
theorem nf_rows (U : Pat) : (nfT U).rows = U := by
  have key : ∀ (n : ℕ) (U : Pat), (nfF n U).rows = U := by
    intro n
    induction n with
    | zero => intro U; rfl
    | succ n ih =>
      intro U
      rw [nfF,nf1]
      split
      · exact baF_rows fun V _ => ih V
      · next m d q =>
        obtain ⟨a,_,_⟩ := peel_some.mp q
        rw [Fm.rows,baF_rows fun V _ => ih V,slot4,List.length_take,Nat.min_eq_left a.1.2.le,a.2.2,List.take_append_drop]
  exact key _ U

theorem nf_inj {U V : Pat} : nfT U = nfT V ↔ U = V :=
  ⟨fun h => by rw [← nf_rows U,h,nf_rows],fun h => by rw [h]⟩

/-! ## The form of a tree -/

/-- A step with the forms `g` of its parts, before other forms. -/
def coF (g : Pat → Fm) : Sc → Fms → Fms
  | none, t => .eps t
  | some (i,P,Q), t => .ins i (g P) (g Q) t

/-- A word over a form: joined to the word that the form has. `qs` are the forms of the steps of the word, `rs` those of its factors. -/
def Fm.over : Fm → Co → Fms → Fms → Fm
  | .row B c ps ls, d, qs, rs => .row B (Co.cat c d).canon (ps.app qs) (ls.app rs)
  | B, d, qs, rs => .row B d.canon qs rs

/-- The block of `cap`. -/
def c34 : Pat := [nodeRow 3 4]
/-- `n` closings before other forms. -/
def capL (n : ℕ) (t : Fms) : Fms := (lvF nfT (List.replicate n c34)).app t

/-- The factors of the closing of a row. -/
def opL : Op → Fms → Fms
  | .opn, t => t
  | .cls, t => capL 1 t
  | .inn, t => (lvF nfT (fac [nodeRow 3 4,nodeRow 4 5])).app t

mutual
/-- **The form of a tree**, computed from the tree. Only literal bottoms, literal letters and letters with a cut are read from rows. -/
def Tr.nf : Tr → Fm
  | .leaf U _ => nfT U
  | .src p => nfT (Src.im4 epsStep p)
  | .stub U => .stub U.nf
  | .row o U _ w => U.nf.over ((opW o w).nf (slot U.rows)) (w.fs .nil) (w.lf (opL o .nil))
  | .big o U _ _ w => U.nf.over ((opW o w).nf (slot U.rows)) (w.fs .nil) (w.lf (opL o .nil))
termination_by structural t => t
/-- The step with the forms of its parts, before `t`. -/
def Sp.fs : Sp → Fms → Fms
  | .eps => fun t => .eps t
  | .ins i p q => fun t => .ins i p.nf q.nf t
termination_by structural t => t
/-- The steps of a word with the forms of their parts, before `t`. -/
def Wd.fs : Wd → Fms → Fms
  | .one s => s.fs
  | .put s _ => s.fs
  | .sm s _ _ => s.fs
  | .cat a b => fun t => a.fs (b.fs t)
  | .cap _ a => a.fs
  | .inn _ a => a.fs
  | .ptr _ a b => fun t => a.fs (b.fs t)
  | .ovr _ a _ _ => a.fs
  | .nst _ a b c => fun t => a.fs (b.fs (c.fs t))
  | .hi _ w _ => w.fs
  | .mk _ w _ _ => w.fs
termination_by structural t => t
/-- The forms of the factors of all letters and closings of a word, before `t`. -/
def Wd.lf : Wd → Fms → Fms
  | .one _ => fun t => t
  | .put _ X => fun t => if fac X.rows = [X.rows] then .lt X.nf t else (lvF nfT (fac X.rows)).app t
  | .sm _ X _ => fun t => (lvF nfT (fac X)).app t
  | .cat a b => fun t => a.lf (b.lf t)
  | .cap _ a => fun t => a.lf (capL 1 t)
  | .inn _ a => fun t => a.lf ((lvF nfT (fac [nodeRow 3 4,nodeRow 4 5])).app t)
  | .ptr _ a b => fun t => a.lf (b.lf (capL 1 t))
  | .ovr _ a X _ => fun t => a.lf ((lvF nfT (fac X)).app t)
  | .nst _ a b c => fun t => a.lf (b.lf (c.lf (capL 2 t)))
  | .hi _ w N => fun t => w.lf (capL (if N+2 ≤ w.wide then N+2 else 0) t)
  | .mk _ w _ _ => w.lf
termination_by structural t => t
end

/-- The factors of all letters and closings of a word. -/
def Wd.fcs : Wd → List Pat
  | .one _ => []
  | .put _ X => fac X.rows
  | .sm _ X _ => fac X
  | .cat a b => a.fcs ++ b.fcs
  | .cap _ a => a.fcs ++ List.replicate 1 c34
  | .inn _ a => a.fcs ++ fac [nodeRow 3 4,nodeRow 4 5]
  | .ptr _ a b => a.fcs ++ (b.fcs ++ List.replicate 1 c34)
  | .ovr _ a X _ => a.fcs ++ fac X
  | .nst _ a b c => a.fcs ++ (b.fcs ++ (c.fcs ++ List.replicate 2 c34))
  | .hi _ w N => w.fcs ++ List.replicate (if N+2 ≤ w.wide then N+2 else 0) c34
  | .mk _ w _ _ => w.fcs

theorem fac_c34 : fac c34 = [c34] := by decide +kernel

theorem hiW_fcs (s : Sp) : ∀ (m : ℕ) (w : Wd), m ≤ w.wide → (hiW s m w).fcs = w.fcs ++ List.replicate (m+1) c34
  | 0, w, _ => by cases w <;> rfl
  | m+1, w, h => by
    cases w with
    | cat a b =>
      have ih := hiW_fcs s m b (by rw [Wd.wide] at h; omega)
      change (a.fcs ++ (hiW s m b).fcs) ++ List.replicate 1 c34 = (a.fcs ++ b.fcs) ++ _
      rw [ih,List.replicate_succ' (n:=m+1)]
      simp only [List.append_assoc,List.replicate_one]
    | _ => simp [Wd.wide] at h

theorem norm_fcs {A : Wd → Prop} : ∀ e : Wd, e.San A → e.norm.fcs = e.fcs
  | .one _, _ => rfl
  | .put _ _, _ => rfl
  | .sm _ _ _, _ => rfl
  | .cat a b, h => by rw [Wd.San] at h; simp only [Wd.norm,Wd.fcs,norm_fcs a h.1,norm_fcs b h.2]
  | .cap _ a, h => by rw [Wd.San] at h; simp only [Wd.norm,Wd.fcs,norm_fcs a h]
  | .inn _ a, h => by rw [Wd.San] at h; simp only [Wd.norm,Wd.fcs,norm_fcs a h]
  | .ptr _ a b, h => by
    rw [Wd.San] at h; simp only [Wd.norm,Wd.fcs,norm_fcs a h.1,norm_fcs b h.2,List.append_assoc]
  | .ovr _ a _ _, h => by rw [Wd.San] at h; simp only [Wd.norm,Wd.fcs,norm_fcs a h.2]
  | .nst s a b c, h => by
    rw [Wd.San] at h
    rw [Wd.norm]; change (hiW s 1 _).fcs = _; rw [hiW_fcs _ _ _ (by simp [Wd.wide])]
    simp only [Wd.fcs,norm_fcs a h.1.1,norm_fcs b h.1.2,norm_fcs c h.2,List.append_assoc]
  | .hi s w N, h => by
    rw [Wd.San] at h
    rw [Wd.norm,if_pos h.1]; change (hiW s (N+1) _).fcs = _; rw [hiW_fcs _ _ _ (by rw [san_wide w h.2]; have := h.1; omega),norm_fcs w h.2,Wd.fcs,if_pos h.1]
  | .mk _ w p _, h => by
    rw [Wd.San] at h
    rw [Wd.norm,if_pos h.1,Wd.fcs,norm_fcs w h.2,Wd.fcs]

/-- The factors of the form of a word are its factors. -/
theorem core_fcs : ∀ (e : Wd) (j : ℕ), e.Plain → (e.core j).facs = e.fcs
  | .one _, _, _ => rfl
  | .put _ X, j, _ => by
    rw [Wd.core,lett,Wd.fcs]; split_ifs with h
    · rw [h]; rfl
    · rfl
  | .sm _ X _, j, _ => by
    rw [Wd.core,lett,Wd.fcs]; split_ifs with h
    · rw [h]; rfl
    · rfl
  | .cat a b, j, h => by rw [Wd.Plain] at h; rw [Wd.core,Co.facs,core_fcs a j h.1,core_fcs b _ h.2,Wd.fcs]
  | .cap _ a, j, h => by
    rw [Wd.Plain] at h; rw [Wd.core,Co.facs,core_fcs a j h,Wd.fcs,show fac [nodeRow 3 4] = [c34] from fac_c34]; rfl
  | .inn _ a, j, h => by rw [Wd.Plain] at h; rw [Wd.core,Co.facs,core_fcs a j h,Wd.fcs]
  | .ovr _ a X _, j, h => by rw [Wd.Plain] at h; rw [Wd.core,Co.facs,core_fcs a j h,Wd.fcs]
  | .mk _ w _ _, j, h => by rw [Wd.Plain] at h; rw [Wd.core,Co.facs,core_fcs w j h,Wd.fcs]
  | .ptr _ _ _, _, h => by rw [Wd.Plain] at h; exact h.elim
  | .nst _ _ _ _, _, h => by rw [Wd.Plain] at h; exact h.elim
  | .hi _ _ _, _, h => by rw [Wd.Plain] at h; exact h.elim

/-- The steps of a word, from left to right. -/
def Wd.ats : Wd → List Sp
  | .one s => [s]
  | .put s _ => [s]
  | .sm s _ _ => [s]
  | .cat a b => a.ats ++ b.ats
  | .cap _ a => a.ats
  | .inn _ a => a.ats
  | .ptr _ a b => a.ats ++ b.ats
  | .ovr _ a _ _ => a.ats
  | .nst _ a b c => a.ats ++ (b.ats ++ c.ats)
  | .hi _ w _ => w.ats
  | .mk _ w _ _ => w.ats

theorem hiW_ats (s : Sp) : ∀ (m : ℕ) (w : Wd), (hiW s m w).ats = w.ats
  | 0, w => by cases w <;> rfl
  | m+1, w => by
    cases w with
    | cat a b => change a.ats ++ (hiW s m b).ats = _; rw [hiW_ats s m b]; rfl
    | _ => rfl

theorem norm_ats : ∀ e : Wd, e.norm.ats = e.ats
  | .one _ => rfl
  | .put _ _ => rfl
  | .sm _ _ _ => rfl
  | .cat a b => by rw [Wd.norm,Wd.ats,norm_ats a,norm_ats b,Wd.ats]
  | .cap _ a => by rw [Wd.norm,Wd.ats,norm_ats a,Wd.ats]
  | .inn _ a => by rw [Wd.norm,Wd.ats,norm_ats a,Wd.ats]
  | .ptr _ a b => by simp only [Wd.norm,Wd.ats,norm_ats a,norm_ats b]
  | .ovr _ a _ _ => by rw [Wd.norm,Wd.ats,norm_ats a,Wd.ats]
  | .nst s a b c => by simp only [Wd.norm,Wd.ats,hiW_ats,norm_ats a,norm_ats b,norm_ats c]
  | .hi s w N => by
    rw [Wd.norm]; split_ifs
    · simp only [Wd.ats,hiW_ats,norm_ats w]
    · rw [norm_ats w,Wd.ats]
  | .mk _ w p _ => by
    rw [Wd.norm]; split_ifs
    · rw [Wd.ats,norm_ats w,Wd.ats]
    · rw [norm_ats w,Wd.ats]

theorem ks_ats : ∀ e : Wd, e.Ks → ∀ s ∈ e.ats, s.key.isSome = true
  | .one _, h, s, m => by rw [List.mem_singleton.mp m]; exact h
  | .put _ _, h, s, m => by rw [List.mem_singleton.mp m]; exact h
  | .sm _ _ _, h, s, m => by rw [List.mem_singleton.mp m]; exact h
  | .cat a b, h, s, m => (List.mem_append.mp m).elim (ks_ats a h.1 s) (ks_ats b h.2 s)
  | .cap _ a, h, s, m => ks_ats a h s m
  | .inn _ a, h, s, m => ks_ats a h s m
  | .ptr _ a b, h, s, m => (List.mem_append.mp m).elim (ks_ats a h.1 s) (ks_ats b h.2 s)
  | .ovr _ a _ _, h, s, m => ks_ats a h s m
  | .nst _ a b c, h, s, m => (List.mem_append.mp m).elim (ks_ats a h.1 s) fun m =>
      (List.mem_append.mp m).elim (ks_ats b h.2.1 s) (ks_ats c h.2.2 s)
  | .hi _ w _, h, s, m => ks_ats w h s m
  | .mk _ w _ _, h, s, m => ks_ats w h s m

/-- The steps of the form of a word are its steps. -/
theorem core_ats : ∀ (e : Wd) {j : ℕ}, 4 < j → e.Rd →
    List.Forall₂ (fun (t : ℕ × Pat) (s : Sp) => t.2 = s.step t.1) ((e.core j).steps j) e.ats
  | .one s, j, _, _ => .cons rfl .nil
  | .put s X, j, _, _ => by
    rw [Wd.core,lett,Wd.ats]; split_ifs <;> exact .cons rfl .nil
  | .sm s X _, j, _, _ => by
    rw [Wd.core,lett,Wd.ats]; split_ifs <;> exact .cons rfl .nil
  | .cat a b, j, hj, h => by
    rw [Wd.Rd] at h
    rw [Wd.core,Co.steps,(a.core_ok hj h.1).den,Wd.ats]
    exact List.rel_append (core_ats a hj h.1) (core_ats b (by omega) h.2)
  | .cap _ a, j, hj, h => by rw [Wd.Rd] at h; exact core_ats a hj h
  | .inn _ a, j, hj, h => by rw [Wd.Rd] at h; exact core_ats a hj h
  | .ovr _ a _ _, j, hj, h => by rw [Wd.Rd] at h; exact core_ats a hj h.2
  | .mk _ w _ _, j, hj, h => by rw [Wd.Rd] at h; exact core_ats w hj h.2

theorem stF_steps {g : Pat → Fm} : ∀ {l : List (ℕ × Pat)} {m : List Sp}, List.Forall₂ (fun t s => t.2 = s.step t.1) l m →
    (∀ t ∈ l, 4 < t.1) → (∀ s ∈ m, s.key.isSome = true) → ∀ r : Fms, (stF g l).app r = m.foldr (fun s t => coF g s.code t) r
  | _, _, .nil, _, _, _ => rfl
  | t::l, s::m, .cons a b, h, k, r => by
    obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp (k s List.mem_cons_self)
    have q : stepOf t.1 t.2 = some s.code := (stepOf_iff (h t List.mem_cons_self)).mpr
      ⟨Sp.code_ok hx,by rw [Sp.code_step]; exact a⟩
    have ih := stF_steps b (g:=g) (fun t m => h t (List.mem_cons_of_mem _ m)) (fun s m => k s (List.mem_cons_of_mem _ m)) r
    rw [stF,q,List.foldr_cons,← ih]
    cases s <;> rfl

theorem Fms.app_nil : ∀ s : Fms, s.app .nil = s
  | .nil => rfl
  | .eps s => by rw [Fms.app,Fms.app_nil s]
  | .ins _ _ _ s => by rw [Fms.app,Fms.app_nil s]
  | .lt _ s => by rw [Fms.app,Fms.app_nil s]

theorem stF_append (g : Pat → Fm) : ∀ l m : List (ℕ × Pat), stF g (l ++ m) = (stF g l).app (stF g m)
  | [], _ => rfl
  | t::l, m => by
    rw [List.cons_append,stF,stF,stF_append g l m]
    split <;> rfl

theorem Fms.app_assoc : ∀ s t u : Fms, (s.app t).app u = s.app (t.app u)
  | .nil, _, _ => rfl
  | .eps s, t, u => by rw [Fms.app,Fms.app,Fms.app,Fms.app_assoc s]
  | .ins _ _ _ s, t, u => by rw [Fms.app,Fms.app,Fms.app,Fms.app_assoc s]
  | .lt _ s, t, u => by rw [Fms.app,Fms.app,Fms.app,Fms.app_assoc s]

theorem lvF_append (g : Pat → Fm) : ∀ l m : List Pat, lvF g (l ++ m) = (lvF g l).app (lvF g m)
  | [], _ => rfl
  | X::l, m => by rw [List.cons_append,lvF,lvF,lvF_append g l m]; rfl

/-- **The form of a tape with a word over it.** -/
theorem nf_over {B : Pat} {w : Co} (hB : 0 < B.length) (g : w.Good (slot B)) :
    nfT (B ++ w.den (slot B)) = (nfT B).over w (stF nfT (w.steps (slot B))) (lvF nfT w.facs) := by
  rw [slot4] at g ⊢
  have p := peel_app hB g
  have b0 : ∀ V : Pat, (baF nfT V = .lit V) ∨ ∃ W, baF nfT V = .stub W := by
    intro V; unfold baF; split_ifs
    · exact .inr ⟨_,rfl⟩
    · exact .inl rfl
  cases q : peelT B with
  | none =>
    rw [q] at p
    have e : nfT B = baF nfT B := by rw [nf_eq,nf1,q]
    rw [nf_eq,nf1,p]
    dsimp only
    rw [List.take_left,← w.canon_rw.steps g.1.full _ (by omega),w.facs_canon,e]
    rcases b0 B with h|⟨W,h⟩ <;> rw [h] <;> rfl
  | some x =>
    obtain ⟨m,u⟩ := x
    rw [q] at p
    obtain ⟨a,_,_⟩ := peel_some.mp q
    have a1 := a.1
    have s : 4+m+(u.den (4+m)).length = 4+B.length := by rw [a.2.2,List.length_drop]; omega
    have gg : (Co.cat u w).Good (4+m) := Co.good_cat.mpr ⟨a.2.1,by rw [s]; exact g⟩
    rw [nf_eq B,nf1,q,nf_eq,nf1,p]
    dsimp only [Fm.over]
    rw [List.take_append_of_le_length a1.2.le,← (Co.cat u w).canon_rw.steps gg.1.full _ (by omega),Co.steps,s,stF_append,Co.facs_canon,Co.facs,lvF_append]

theorem nf_stub (V : Pat) : nfT (innRows V) = .stub (nfT V) := by
  have t : (innRows V).take ((innRows V).length-3) = V := by
    have l : (innRows V).length-3 = V.length := by rw [stub_rows,List.length_append]; rfl
    rw [l,stub_rows,List.take_left]
  rw [nf_eq,nf1,peel_stub]
  dsimp only
  unfold baF
  rw [t,if_pos rfl]

theorem rd_opW {o : Op} {w : Wd} (h : w.inc D k = some c) : (opW o w).norm.Rd ∧ (opW o w).norm.Ks ∧ (opW o w).ats = w.ats := by
  obtain ⟨r,_⟩ := Wd.rd_of_inc h
  have q := norm_ks w (inc_ks w h)
  cases o
  · exact ⟨r,q,rfl⟩
  · exact ⟨by rw [opW,Wd.norm,Wd.Rd]; exact r,q,rfl⟩
  · exact ⟨by rw [opW,Wd.norm,Wd.Rd]; exact r,q,rfl⟩

/-- One row of a tree. -/
theorem nf_row {U : Tr} {o : Op} {w : Wd} (hU : U.nf = nfT U.rows) (l : 0 < U.rows.length) (h : w.inc D k = some c)
    (f : w.fs .nil = w.ats.foldr (fun s t => coF nfT s.code t) .nil) (f' : ∀ t, w.lf t = (lvF nfT w.fcs).app t) :
    U.nf.over ((opW o w).nf (slot U.rows)) (w.fs .nil) (w.lf (opL o .nil)) = nfT (opRows o U.rows (w.den (slot U.rows))) := by
  have hj : 4 < slot U.rows := by rw [slot4]; omega
  obtain ⟨a,b,d⟩ := opW_ok (o:=o) hj h
  obtain ⟨r,ks,e⟩ := rd_opW (o:=o) h
  have F := core_ats _ hj r
  have s := stF_steps (g:=nfT) F (fun t m => lt_of_lt_of_le hj (Co.steps_ge _ _ t m)) (ks_ats _ ks) .nil
  rw [Fms.app_nil,norm_ats,e,← f] at s
  have q : lvF nfT ((opW o w).nf (slot U.rows)).facs = w.lf (opL o .nil) := by
    have x := norm_fcs w (inc_san w h)
    have pl := norm_plain w
    rw [f']
    cases o
    · rw [opL,Fms.app_nil,← x,← core_fcs _ (slot U.rows) pl]; rfl
    · rw [opL,capL,Fms.app_nil,← lvF_append,← x]
      exact congrArg (lvF nfT) (core_fcs (.cap .eps w.norm) (slot U.rows) (by rw [Wd.Plain]; exact pl))
    · rw [opL,Fms.app_nil,← lvF_append,← x]
      exact congrArg (lvF nfT) (core_fcs (.inn .eps w.norm) (slot U.rows) (by rw [Wd.Plain]; exact pl))
  rw [opW_rows,← d,nf_over l ⟨a,Co.Real.code b⟩,hU,← s,q]
  rfl

mutual
/-- **The form of a described tree is the normal form of its rows.** -/
theorem Tr.nf_tape : ∀ (s : Tr) {D : Desc}, s.desc = some D → s.nf = nfT s.rows
  | .leaf U n, _, _ => by rw [Tr.nf,Tr.rows]
  | .src p, _, _ => by rw [Tr.nf,Tr.rows]
  | .stub U, _, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,_⟩ := Option.map_eq_some_iff.mp h
    rw [Tr.nf,Tr.rows,nf_stub,U.nf_tape hE]
  | .row o U s w, _, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Tr.nf,Tr.rows]
    exact nf_row (U.nf_tape hE) (Tr.reads _ hE).len hc (w.fs_ats hc .nil) (w.lf_fcs hc)
  | .big o U X s w, _, h => by
    rw [Tr.desc] at h
    obtain ⟨E,hE,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨c,hc,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Tr.nf,Tr.rows]
    exact nf_row (U.nf_tape hE) (Tr.reads _ hE).len hc (w.fs_ats hc .nil) (w.lf_fcs hc)
theorem Sp.fs_code : ∀ (s : Sp) {k : SKey}, s.key = some k → ∀ t : Fms, s.fs t = coF nfT s.code t
  | .eps, _, _, t => by rw [Sp.fs]; rfl
  | .ins i p q, _, h, t => by
    rw [Sp.key] at h
    obtain ⟨u,hu,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,hv,_⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨P,hP,_⟩ := Option.bind_eq_some_iff.mp hu
    obtain ⟨Q,hQ,_⟩ := Option.bind_eq_some_iff.mp hv
    rw [Sp.fs,p.nf_tape hP,q.nf_tape hQ]
    rfl
theorem Wd.fs_ats : ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf}, e.inc D k = some c → ∀ t : Fms,
    e.fs t = e.ats.foldr (fun s t => coF nfT s.code t) t
  | .one s, _, _, _, h, t => by
    rw [Wd.inc] at h; obtain ⟨k',q,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.fs]; exact s.fs_code q t
  | .put s X, _, _, _, h, t => by
    rw [Wd.inc] at h; obtain ⟨k',q,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.fs]; exact s.fs_code q t
  | .sm s X n, _, _, _, h, t => by
    rw [Wd.inc] at h; obtain ⟨k',q,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.fs]; exact s.fs_code q t
  | .cat a b, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.fs,Wd.ats,List.foldr_append]; dsimp only; rw [a.fs_ats hx,b.fs_ats hy]
  | .cap s a, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.fs,Wd.ats]; exact a.fs_ats hx t
  | .inn s a, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.fs,Wd.ats]; exact a.fs_ats hx t
  | .ptr s a b, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.fs,Wd.ats,List.foldr_append]; dsimp only; rw [a.fs_ats hx,b.fs_ats hy]
  | .ovr s a X n, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.fs,Wd.ats]; exact a.fs_ats hx t
  | .nst s a b c, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.fs,Wd.ats,List.foldr_append,List.foldr_append]; dsimp only; rw [a.fs_ats hx,b.fs_ats hy,c.fs_ats hz]
  | .hi s w N, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.fs,Wd.ats]; exact w.fs_ats hx t
  | .mk s w p v, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.fs,Wd.ats]; exact w.fs_ats hx t
theorem Wd.lf_fcs : ∀ (e : Wd) {D : Desc} {k : SKey} {c : Cnf}, e.inc D k = some c → ∀ t : Fms, e.lf t = (lvF nfT e.fcs).app t
  | .one s, _, _, _, _, t => by rw [Wd.lf,Wd.fcs]; rfl
  | .put s X, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u,hu,_⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨P,hP,_⟩ := Option.bind_eq_some_iff.mp hu
    rw [Wd.lf,Wd.fcs]; dsimp only
    split_ifs with q
    · rw [q,X.nf_tape hP]; rfl
    · rfl
  | .sm s X n, _, _, _, _, t => by rw [Wd.lf,Wd.fcs]
  | .cat a b, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.map_eq_some_iff.mp h
    rw [Wd.lf,Wd.fcs,lvF_append,Fms.app_assoc]; dsimp only; rw [a.lf_fcs hx,b.lf_fcs hy]
  | .cap s a, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.lf,Wd.fcs,lvF_append,Fms.app_assoc]; dsimp only; rw [a.lf_fcs hx]; rfl
  | .inn s a, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.lf,Wd.fcs,lvF_append,Fms.app_assoc]; dsimp only; rw [a.lf_fcs hx]
  | .ptr s a b, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.lf,Wd.fcs,lvF_append,lvF_append,Fms.app_assoc,Fms.app_assoc]; dsimp only; rw [a.lf_fcs hx,b.lf_fcs hy]; rfl
  | .ovr s a X n, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.lf,Wd.fcs,lvF_append,Fms.app_assoc]; dsimp only; rw [a.lf_fcs hx]
  | .nst s a b c, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨y,hy,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨z,hz,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.lf,Wd.fcs,lvF_append,lvF_append,lvF_append,Fms.app_assoc,Fms.app_assoc,Fms.app_assoc]; dsimp only
    rw [a.lf_fcs hx,b.lf_fcs hy,c.lf_fcs hz]; rfl
  | .hi s w N, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.lf,Wd.fcs,lvF_append,Fms.app_assoc]; dsimp only; rw [w.lf_fcs hx]; rfl
  | .mk s w p v, _, _, _, h, t => by
    rw [Wd.inc] at h
    obtain ⟨m,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k',_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨x,hx,_⟩ := Option.bind_eq_some_iff.mp h
    rw [Wd.lf,Wd.fcs]; exact w.lf_fcs hx t
end

/-- **Two described trees have the same form exactly if they have the same rows.** -/
theorem Tr.nf_iff {s t : Tr} (hs : s.desc = some D) (ht : t.desc = some D') : s.nf = t.nf ↔ s.rows = t.rows := by
  rw [s.nf_tape hs,t.nf_tape ht]; exact nf_inj

end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
