import LogicUnity.CrossRepo.RoadCrossRootOpsNestStep
/-!
# CROSS-ROOT: a law for the rows of all tapes of the chain cones

* `Hh g h a`: row `a` belongs to the block of `h`: it is `F h`, or `S h z` and `z` belongs to the block of `h`.
* **`JL g n`**: let row `i` be `N a` or `S t a`. A row `r` between `a` and `i` that refers to a row before `a` is a row `N h` where `h` is a row `K` and `a` belongs to the block of `h`.
* **`Lw.step`**, `Lw.reach`: all steps keep `Good` and `JL`. No bound for the rank.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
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
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open Kd
variable {g h : ℕ → Kd} {k k' : Kd} {n m a b c d p q r s t y z x l i j u v st en : ℕ} {Q : Pat}

/-- Row `a` belongs to the block of row `h`. -/
inductive Hh (g : ℕ → Kd) (h : ℕ) : ℕ → Prop
  | F {a : ℕ} : g a = Kd.F h → Hh g h a
  | S {a z : ℕ} : g a = Kd.S h z → Hh g h z → Hh g h a
theorem Hh.lt (H : Hh g u a) (G : Good g (n+1)) (a1 : 1 ≤ a) (an : a ≤ n) : u < a := by
  cases H with
  | F e => exact ((law_F e).mp (G a a1 (by omega))).2.1
  | S e _ => have := (law_S e).mp (G a a1 (by omega)); omega
theorem Hh.ge (H : Hh g u a) (G : Good g (n+1)) (a1 : 1 ≤ a) (an : a ≤ n) : 3 ≤ u := by
  cases H with
  | F e => exact ((law_F e).mp (G a a1 (by omega))).1
  | S e _ => exact ((law_S e).mp (G a a1 (by omega))).1
theorem Hh.uniq (H : Hh g u a) (H' : Hh g v a) : u = v := by
  cases H with
  | F e => cases H' with
    | F e' => rw [e] at e'; cases e'; rfl
    | S e' _ => rw [e] at e'; cases e'
  | S e _ => cases H' with
    | F e' => rw [e] at e'; cases e'
    | S e' _ => rw [e] at e'; cases e'; rfl
theorem Hh.over (H : Hh g u a) (G : Good g (n+1)) (a1 : 1 ≤ a) (an : a ≤ n) : Over g u (a+1) := fun i x y => by
  have o : Over g u a ∧ u ≤ pt g a := by
    cases H with
    | F e => exact ⟨((law_F e).mp (G a a1 (by omega))).2.2.2,(pt_F e).ge⟩
    | S e _ => have := (law_S e).mp (G a a1 (by omega)); exact ⟨this.2.2.2.2.1,by rw [pt_S e]; omega⟩
  rcases (show i ≤ a by omega).eq_or_lt with rfl|l
  · exact o.2
  · exact o.1 i x l
theorem Hh.congr (H : Hh g u a) (G : Good g (n+1)) (E : ∀ i ≤ n, h i = g i) (a1 : 1 ≤ a) (an : a ≤ n) : Hh h u a := by
  induction H with
  | F e => exact .F ((E _ an).trans e)
  | S e _ ih => have := (law_S e).mp (G _ a1 (by omega)); exact .S ((E _ an).trans e) (ih (by omega) (by omega))

/-- Row `r` is `N h` for a row `h` that is a `K`, and `a` belongs to the block of `h`. -/
def Jp (g : ℕ → Kd) (a r : ℕ) : Prop := ∃ u y, g r = N u ∧ g u = K y ∧ Hh g u a
/-- **The law of the jumped rows.** -/
def JL (g : ℕ → Kd) (n : ℕ) : Prop := ∀ i a, 1 ≤ i → i ≤ n → thru (g i) = some a → ∀ r, a < r → r < i → a ≤ pt g r ∨ Jp g a r
theorem Jp.congr (H : Jp g a r) (G : Good g (n+1)) (E : ∀ i ≤ n, h i = g i) (a1 : 1 ≤ a) (an : a ≤ n) (rn : r ≤ n) : Jp h a r := by
  obtain ⟨u,y,e,f,w⟩ := H
  have := w.lt G a1 an
  exact ⟨u,y,(E r rn).trans e,(E u (by omega)).trans f,w.congr G E a1 an⟩
theorem thru_lt (G : Good g (n+1)) (i1 : 1 ≤ i) (l : i ≤ n) (e : thru (g i) = some a) : 3 ≤ a ∧ a < i := by
  have L := G i i1 (by omega)
  have := pt_lt L i1
  rw [pt_link (thru_link e)] at this
  exact ⟨link_ge L (thru_link e),this⟩
theorem JL.pre (J : JL g n) (l : m ≤ n) : JL g m := fun i a b c => J i a b (by omega)
theorem JL.congr (J : JL g n) (G : Good g (n+1)) (E : ∀ i ≤ n, h i = g i) : JL h n := fun i a i1 l e r u v => by
  rw [E i l] at e
  have := thru_lt G i1 l e
  rcases J i a i1 l e r u v with w|w
  · exact .inl (by rwa [pt_congr (E r (by omega))])
  · exact .inr (w.congr G E (by omega) (by omega) (by omega))
theorem thru_inv {k : Kd} (e : thru (k.up a d) = some b) : ∃ c, thru k = some c ∧ b = up a d c := by
  cases k <;> simp only [Kd.up,thru] at e ⊢ <;> cases e <;> exact ⟨_,rfl,rfl⟩
/-- A shifted row that refers to a shifted row. -/
theorem pt_sh (E : h (r+d) = (g r).up a d) (a3 : 3 ≤ a) (ar : a < r) (l : a ≤ pt g r) : pt h (r+d) = pt g r+d := by
  cases e : g r with
  | B => unfold pt at l ⊢; rw [E,e]; rw [e] at l; simp only [Kd.up]; omega
  | V => unfold pt at l ⊢; rw [E,e]; simp only [Kd.up]; omega
  | R => rw [pt_R e] at l; omega
  | N x => rw [pt_N e] at l; rw [pt_N e,pt_N (a:=x+d) (by rw [E,e,Kd.up,up_ge l])]
  | K x => rw [pt_K e] at l; rw [pt_K e,pt_K (b:=x+d) (by rw [E,e,Kd.up,up_ge l])]
  | F x => rw [pt_F e] at l; rw [pt_F e,pt_F (z:=x+d) (by rw [E,e,Kd.up,up_ge l])]
  | S x y => rw [pt_S e] at l; rw [pt_S e,pt_S (t:=up a d x) (z:=y+d) (by rw [E,e,Kd.up,up_ge l])]

/-! ## A copy of a block -/

theorem JL.cop (J : JL g n) (G : Good g (n+1)) (X : Cop g h st en n d)
    (hf : ∀ a, thru (h (n+1)) = some a → 1 ≤ a ∧ a ≤ n ∧ ∀ r, a < r → r ≤ n → a ≤ pt g r ∨ Jp g a r)
    (hk : ∀ y, g st = K y → ∃ y, h (n+1) = K y) : JL h (n+(en-st)) := by
  have three := X.three; have lt := X.lt; have sh := X.sh; have le := X.le
  have hhup : ∀ {u a}, Hh g u a → st ≤ u → 1 ≤ a → a < en → Hh h (u+d) (a+d) := by
    intro u a H su
    induction H with
    | @F a e =>
      intro a1 ae
      have := ((law_F e).mp (G a a1 (by omega))).2.1
      exact .F (by rw [X.new a (by omega) ae,e,Kd.up,up_ge su])
    | @S a z e _ ih =>
      intro a1 ae
      have := (law_S e).mp (G a a1 (by omega))
      exact .S (z:=z+d) (by rw [X.new a (by omega) ae,e,Kd.up,up_ge su,up_ge (by omega)]) (ih (by omega) (by omega))
  intro i a i1 il e r ar ri
  rcases Nat.lt_trichotomy i (n+1) with c|rfl|c
  · exact J.congr G X.old i a i1 (by omega) e r ar ri
  · obtain ⟨a1,an,H⟩ := hf a e
    rcases H r ar (by omega) with w|w
    · exact .inl (by rwa [pt_congr (X.old r (by omega))])
    · exact .inr (w.congr G X.old a1 an (by omega))
  · obtain ⟨i,rfl⟩ : ∃ i0, i = i0+d := ⟨i-d,by omega⟩
    have E := X.new i (by omega) (by omega)
    rw [E] at e
    obtain ⟨a,e',rfl⟩ := thru_inv e
    clear e; rename' e' => e
    have o := X.ov i (by omega) (by omega)
    rw [pt_link (thru_link e)] at o
    rw [up_ge o] at ar ⊢
    obtain ⟨r,rfl⟩ : ∃ r0, r = r0+d := ⟨r-d,by omega⟩
    have Er := X.new r (by omega) (by omega)
    have or := X.ov r (by omega) (by omega)
    rcases J i a (by omega) (by omega) e r (by omega) (by omega) with w|⟨u,y,f1,f2,f3⟩
    · exact .inl (by rw [pt_sh Er three (by omega) or]; omega)
    · rw [pt_N f1] at or
      have ul := f3.lt G (by omega) (by omega)
      refine .inr ?_
      have k1 : ∃ y, h (u+d) = K y := by
        rcases or.eq_or_lt with c|c
        · obtain ⟨y',hy⟩ := hk y (by rw [c]; exact f2)
          exact ⟨y',by rw [← c,sh]; exact hy⟩
        · exact ⟨_,by rw [X.new u c (by omega),f2]; rfl⟩
      obtain ⟨y',k1⟩ := k1
      exact ⟨u+d,y',by rw [Er,f1,Kd.up,up_ge or],k1,hhup f3 or (by omega) (by omega)⟩

/-! ## A round of rule 4 -/

/-- What the rows after `a` may refer to. -/
def JW (g : ℕ → Kd) (a n : ℕ) : Prop := ∀ r, a < r → r ≤ n → a ≤ pt g r ∨ Jp g a r ∨ g r = g a
theorem JL.round (J : JL g n) (G : Good g (n+1)) (C : Round g h a (n+1) d) (W : JW g a n) : JL h (n+d) ∧ JW h a (n+d) := by
  have three := C.three; have lt := C.lt; have sh := C.shift
  have old : ∀ i ≤ n, h i = g i := fun i l => C.old i (by omega)
  have ptu : ∀ r, a ≤ r → r ≤ n → pt h (r+d) = up a d (pt g r) := fun r x y => round_pt G C x (by omega)
  have ule : ∀ x, x ≤ up a d x := fun x => by unfold up; split <;> omega
  have hhup : ∀ {u b}, Hh g u b → 1 ≤ b → b ≤ n → Hh h (up a d u) (up a d b) := by
    intro u b H
    induction H with
    | @F b e =>
      intro b1 bn
      have := ((law_F e).mp (G b b1 (by omega))).2.1
      by_cases w : a ≤ b
      · rw [up_ge w]; exact .F (by rw [C.new b w (by omega),e]; rfl)
      · rw [up_lt (by omega),up_lt (by omega)]; exact .F ((old b bn).trans e)
    | @S b z e _ ih =>
      intro b1 bn
      have := (law_S e).mp (G b b1 (by omega))
      have I := ih (by omega) (by omega)
      by_cases w : a ≤ b
      · rw [up_ge w]; exact .S (by rw [C.new b w (by omega),e]; rfl) I
      · rw [up_lt (r:=b) (by omega)]; rw [up_lt (r:=u) (by omega),up_lt (r:=z) (by omega)] at I
        rw [up_lt (by omega)]; exact .S ((old b bn).trans e) I
  have jpup : ∀ {b r}, Jp g b r → 1 ≤ b → b ≤ n → a ≤ r → r ≤ n → Jp h (up a d b) (r+d) := by
    rintro b r ⟨u,y,f1,f2,f3⟩ b1 bn ar rn
    have := f3.lt G b1 bn
    refine ⟨up a d u,up a d y,by rw [C.new r ar (by omega),f1]; rfl,?_,hhup f3 b1 bn⟩
    by_cases w : a ≤ u
    · rw [up_ge w,C.new u w (by omega),f2]; rfl
    · have := ((law_K f2).mp (G u (by have := f3.ge G b1 bn; omega) (by omega))).2.1
      rw [up_lt (by omega),up_lt (by omega),old u (by omega),f2]
  -- the rows after the reference of row `a`
  have U : ∀ b, thru (g a) = some b → ∀ r, b < r → r ≤ n → b ≤ pt g r ∨ Jp g b r := fun b e r x y => by
    have hb := thru_lt G (by omega) (by omega) e
    rcases Nat.lt_trichotomy r a with c|rfl|c
    · exact J a b (by omega) (by omega) e r x c
    · exact .inl (pt_link (thru_link e)).ge
    · rcases W r c y with w|⟨u,y',f1,f2,f3⟩|w
      · exact .inl (by omega)
      · cases f3 with
        | F f => rw [f] at e; cases e
        | S f f3 => rw [f] at e; cases e; exact .inr ⟨u,y',f1,f2,f3⟩
      · exact .inl (by rw [pt_congr (h:=g) (g:=fun _ => g a) (n:=r) w]; exact (pt_link (g:=fun _ => g a) (thru_link e)).ge)
  -- a row with the reference of row `a`
  have V : ∀ b, thru (g a) = some b → ∀ r, b < r → r ≤ n+d → b ≤ pt h r ∨ Jp h b r := fun b e r x y => by
    have hb := thru_lt G (by omega) (by omega) e
    rcases Nat.lt_or_ge n r with c|c
    · obtain ⟨r,rfl⟩ : ∃ r0, r = r0+d := ⟨r-d,by omega⟩
      rcases U b e r (by omega) (by omega) with w|w
      · exact .inl (by rw [ptu r (by omega) (by omega)]; exact w.trans (ule _))
      · have := jpup w (by omega) (by omega) (by omega) (by omega)
        rw [up_lt hb.2] at this; exact .inr this
    · rcases U b e r x c with w|w
      · exact .inl (by rwa [pt_congr (old r c)])
      · exact .inr (w.congr G old (by omega) (by omega) c)
  constructor
  · intro i b i1 il e r br ri
    rcases Nat.lt_or_ge n i with c|c
    swap
    · exact J.congr G old i b i1 c e r br ri
    obtain ⟨i,rfl⟩ : ∃ i0, i = i0+d := ⟨i-d,by omega⟩
    rw [C.new i (by omega) (by omega)] at e
    obtain ⟨b,e',rfl⟩ := thru_inv e
    clear e; rename' e' => e
    have hb := thru_lt G (by omega) (by omega) e
    by_cases ab : a ≤ b
    · rw [up_ge ab] at br ⊢
      obtain ⟨r,rfl⟩ : ∃ r0, r = r0+d := ⟨r-d,by omega⟩
      rcases J i b (by omega) (by omega) e r (by omega) (by omega) with w|w
      · exact .inl (by rw [ptu r (by omega) (by omega),up_ge (by omega)]; omega)
      · have := jpup w (by omega) (by omega) (by omega) (by omega)
        rw [up_ge ab] at this; exact .inr this
    rw [up_lt (by omega)] at br ⊢
    rcases (show a ≤ i by omega).eq_or_lt with rfl|ai
    · exact V b e r br (by omega)
    rcases W i ai (by omega) with w|⟨u,y,f1,f2,f3⟩|w
    · rw [pt_link (thru_link e)] at w; omega
    · rw [f1] at e; cases e
      have o := f3.over G (by omega) (by omega)
      have all : ∀ r, b < r → r ≤ n → b ≤ pt g r := fun r x y => by
        rcases Nat.lt_or_ge a r with c|c
        · rcases W r c y with w|⟨u',_,f1',_,f3'⟩|w
          · omega
          · rw [pt_N f1',f3.uniq f3']
          · have q := o a (by omega) (by omega)
            cases f3 with
            | F f => rw [pt_F (w.trans f)]
            | S f f3 => rw [pt_S (w.trans f)]; rwa [pt_S f] at q
        · exact o r x (by omega)
      left
      rcases Nat.lt_or_ge n r with c|c
      · obtain ⟨r,rfl⟩ : ∃ r0, r = r0+d := ⟨r-d,by omega⟩
        rw [ptu r (by omega) (by omega)]; exact (all r (by omega) (by omega)).trans (ule _)
      · rw [pt_congr (old r c)]; exact all r br c
    · rw [w] at e; exact V b e r br (by omega)
  · intro r ar rl
    rcases Nat.lt_or_ge n r with c|c
    · obtain ⟨r,rfl⟩ : ∃ r0, r = r0+d := ⟨r-d,by omega⟩
      rw [old a (by omega)]
      rcases (show a ≤ r by omega).eq_or_lt with rfl|ar'
      · exact .inr (.inr (round_same G C rfl le_rfl lt))
      rcases W r ar' (by omega) with w|w|w
      · exact .inl (by rw [ptu r (by omega) (by omega),up_ge w]; omega)
      · right; left
        obtain ⟨u,y,f1,f2,f3⟩ := w
        have ul := f3.lt G (by omega) (by omega)
        have := ((law_K f2).mp (G u (by have := f3.ge G (by omega) (by omega); omega) (by omega))).2.1
        exact ⟨u,y,by rw [C.new r (by omega) (by omega),f1,Kd.up,up_lt ul],(old u (by omega)).trans f2,f3.congr G old (by omega) (by omega)⟩
      · exact .inr (.inr (round_same G C w (by omega) (by omega)))
    · rw [old a (by omega)]
      rcases W r ar c with w|w|w
      · exact .inl (by rwa [pt_congr (old r c)])
      · exact .inr (.inl (w.congr G old (by omega) (by omega) c))
      · exact .inr (.inr ((old r c).trans w))
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.JL.round
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.JL.cop
