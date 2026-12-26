import Mathlib.SetTheory.Ordinal.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
/-!
# Two plays determine a notation

A play from x with answer n: at a successor go to the predecessor, at a limit to entry n, until 0. Only its length is seen.

* **`two_plays`**, for any linear order with moves and a size N: let k be the length of the play from x with a fixed small answer c, and j the length of the play with answer k. Then k and j determine x. Needed:
  moves go down; no play with answer n jumps over an element of size ≤ n; one move with answer c lowers the size by at most 1.
* **`normed_two_plays`**: this holds for every well-order with a size N such that N (x+1) ≤ N x + 1, if answer n leads to the greatest y < x with N y ≤ N x + n.
* **`eps_two_plays`**: so it is for the notations below ε₀ in mathlib with their usual sequences, with c = 0. The number of plays does not grow with the height of the tower.
* `one_play_not`: the length of one play with a fixed answer never suffices.
-/
namespace LogicUnity.CrossRepo.RoadTwoPlays
open Ordinal

/-! ## In general -/
section general
variable {T : Type*} [LinearOrder T] {o : T} {mv : ℕ → T → T} {N : T → ℕ} {c : ℕ}

/-- The play from x with fixed answer n has length k. -/
inductive Play (o : T) (mv : ℕ → T → T) (n : ℕ) : T → ℕ → Prop
  | stop : Play o mv n o 0
  | step {x k} : x ≠ o → Play o mv n (mv n x) k → Play o mv n x (k+1)

omit [LinearOrder T] in
theorem Play.unique {n k j : ℕ} {x : T} (h : Play o mv n x k) (h' : Play o mv n x j) : k = j := by
  induction h generalizing j with
  | stop => cases h' with
    | stop => rfl
    | step z _ => exact absurd rfl z
  | step z _ ih => cases h' with
    | stop => exact absurd rfl z
    | step _ q => rw [ih q]

/-- Every play ends. -/
theorem play_ends [WellFoundedLT T] (down : ∀ n x, x ≠ o → mv n x < x) (n : ℕ) (x : T) : ∃ k, Play o mv n x k := by
  induction x using WellFoundedLT.induction with
  | ind x ih =>
    by_cases z : x = o
    · exact ⟨0,z ▸ .stop⟩
    · obtain ⟨k,h⟩ := ih _ (down n x z); exact ⟨k+1,.step z h⟩

omit [LinearOrder T] in
/-- The length of the play with the small answer is at least the size. -/
theorem size_le (h0 : N o = 0) (small : ∀ x, x ≠ o → N x ≤ N (mv c x)+1) {x : T} {k : ℕ} (h : Play o mv c x k) : N x ≤ k := by
  induction h with
  | stop => omega
  | step z _ ih => have := small _ z; omega

/-- A play with answer n passes each smaller element of size ≤ n. -/
theorem passes {n : ℕ} (hit : ∀ x y, y < x → N y ≤ n → y ≤ mv n x) (low : ∀ x, o ≤ x) {x y : T} {k j : ℕ} (l : y < x) (s : N y ≤ n) (h : Play o mv n x k) (h' : Play o mv n y j) : j < k := by
  induction h with
  | stop => exact absurd l (low y).not_gt
  | step z q ih =>
    rcases (hit _ _ l s).lt_or_eq with e | e
    · exact (ih e).trans (Nat.lt_succ_self _)
    · rw [e] at h'; rw [h'.unique q]; exact Nat.lt_succ_self _

/-- **Two plays suffice**, the answer of the second is the length of the first. -/
theorem two_plays (low : ∀ x, o ≤ x) (h0 : N o = 0) (small : ∀ x, x ≠ o → N x ≤ N (mv c x)+1) (hit : ∀ n x y, y < x → N y ≤ n → y ≤ mv n x)
    {x y : T} {k j : ℕ} (hx : Play o mv c x k) (hy : Play o mv c y k) (hx' : Play o mv k x j) (hy' : Play o mv k y j) : x = y := by
  rcases lt_trichotomy x y with l | l | l
  · exact absurd (passes (hit k) low l (size_le h0 small hx) hy' hx') (lt_irrefl _)
  · exact l
  · exact absurd (passes (hit k) low l (size_le h0 small hy) hx' hy') (lt_irrefl _)

/-- **Every normed well-order.** Let N be a size with N (x+1) ≤ N x + 1, and let answer n lead from x to the greatest y < x of size ≤ N x + n. Then two plays suffice, however long the order is. -/
theorem normed_two_plays [WellFoundedLT T] (low : ∀ x, o ≤ x) (h0 : N o = 0) (next : ∀ x y, x ⋖ y → N y ≤ N x+1)
    (spec : ∀ n x, x ≠ o → IsGreatest {y | y < x ∧ N y ≤ N x+n} (mv n x))
    {x y : T} {k j : ℕ} (hx : Play o mv 0 x k) (hy : Play o mv 0 y k) (hx' : Play o mv k x j) (hy' : Play o mv k y j) : x = y := by
  refine two_plays (N := N) low h0 (fun x z => ?_) (fun n x y l s => ?_) hx hy hx' hy'
  · obtain ⟨⟨h1,_⟩,h2⟩ := spec 0 x z
    by_contra q
    -- the next element after the entry
    obtain ⟨s,hs,m⟩ := WellFounded.has_min (wellFounded_lt (α := T)) {s | mv 0 x < s} ⟨x,h1⟩
    have cov : mv 0 x ⋖ s := ⟨hs,fun u a b => m u a b⟩
    have e := next _ _ cov
    have le : s ≤ x := not_lt.mp (m x h1)
    rcases le.lt_or_eq with l | rfl
    · exact (h2 ⟨l,by omega⟩).not_gt hs
    · omega
  · have z : x ≠ o := fun e => (e ▸ l).not_ge (low y)
    exact (spec n x z).2 ⟨l,by omega⟩
end general

/-! ## Below ε₀ -/
open ONote

/-- The number of symbols ω^ in the normal form. -/
def size : ONote → ℕ
  | .zero => 0
  | .oadd e n a => n*(size e+1)+size a
theorem size0 : size 0 = 0 := rfl
theorem size_parts (e : ONote) (n : ℕ+) (a : ONote) : size e < size (.oadd e n a) ∧ (n:ℕ) ≤ size (.oadd e n a) ∧ size a ≤ size (.oadd e n a) := by
  have h : 1 ≤ (n:ℕ) := n.pos
  simp only [size]; refine ⟨?_,?_,?_⟩ <;> nlinarith [Nat.zero_le (size e),Nat.zero_le (size a),Nat.mul_le_mul_right (size e+1) h]

theorem trich (x y : ONote) (hx : x.NF) (hy : y.NF) : x < y ∨ x = y ∨ y < x := by
  haveI := hx; haveI := hy
  rcases lt_trichotomy (ONote.repr x) (ONote.repr y) with h | h | h
  · exact .inl h
  · exact .inr (.inl (repr_inj.mp h))
  · exact .inr (.inr h)
/-- Comparison by the leading term. -/
theorem lt_cases {e a : ONote} {k m : ℕ+} {c b : ONote} (hy : (ONote.oadd e k c).NF) (hx : (ONote.oadd a m b).NF) (h : ONote.oadd e k c < ONote.oadd a m b) :
    e < a ∨ (e = a ∧ (k:ℕ) < m) ∨ (e = a ∧ k = m ∧ c < b) := by
  rcases trich e a hy.fst hx.fst with q | rfl | q
  · exact .inl q
  · rcases lt_trichotomy (k:ℕ) m with r | r | r
    · exact .inr (.inl ⟨rfl,r⟩)
    · obtain rfl : k = m := PNat.coe_inj.mp r
      rcases trich c b hy.snd hx.snd with s | rfl | s
      · exact .inr (.inr ⟨rfl,rfl,s⟩)
      · exact absurd h (lt_irrefl _)
      · exact absurd h (oadd_lt_oadd_3 s).not_gt
    · exact absurd h (oadd_lt_oadd_2 hx r).not_gt
  · exact absurd h (oadd_lt_oadd_1 hx q).not_gt

/-- What is needed of the usual sequences. -/
def Good (x : ONote) : (Option ONote) ⊕ (ℕ → ONote) → Prop
  | .inl none => x = 0
  | .inl (some a) => size x = size a+1
  | .inr f => size x = size (f 0)+1 ∧ ∀ i y, y.NF → y < x → size y ≤ i → y < f i

theorem below_pow {e a : ONote} {k : ℕ+} {c : ONote} (hy : (ONote.oadd e k c).NF) (ha : a.NF) (h : ONote.oadd e k c < ONote.oadd a 1 0) : e < a := by
  haveI := ha
  rcases lt_cases hy (NF.oadd_zero a 1) h with q | ⟨_,q⟩ | ⟨_,_,q⟩
  · exact q
  · have := k.pos; simp at q
  · exact absurd q (by rw [lt_def]; simp)

theorem good (x : ONote) (hx : x.NF) : Good x (fundamentalSequence x) := by
  induction x with
  | zero => exact rfl
  | oadd a m b iha ihb =>
    have pb := fundamentalSequence_has_prop b
    have pa := fundamentalSequence_has_prop a
    have iha := iha hx.fst
    have ihb := ihb hx.snd
    -- the last power ω^a
    have lastS : ∀ a', fundamentalSequence a = .inl (some a') → ∀ i y, y.NF → y < ONote.oadd a 1 0 → size y ≤ i → y < ONote.oadd a' i.succPNat 0 := by
      intro a' ea i y ny l s
      rw [ea] at pa
      cases y with
      | zero => exact oadd_pos _ _ _
      | oadd e k c =>
        have q := below_pow ny hx.fst l
        have sz := size_parts e k c
        have na := pa.2 hx.fst
        rcases trich e a' ny.fst na with r | rfl | r
        · exact oadd_lt_oadd_1 ny r
        · exact oadd_lt_oadd_2 ny (by rw [Nat.succPNat_coe]; omega)
        · rw [lt_def] at q r; rw [pa.1] at q; exact absurd (Order.lt_succ_iff.mp q) (not_le.mpr r)
    have lastL : ∀ f, fundamentalSequence a = .inr f → ∀ i y, y.NF → y < ONote.oadd a 1 0 → size y ≤ i → y < ONote.oadd (f i) 1 0 := by
      intro f ea i y ny l s
      rw [ea] at iha
      cases y with
      | zero => exact oadd_pos _ _ _
      | oadd e k c =>
        have sz := size_parts e k c
        exact oadd_lt_oadd_1 ny (iha.2 i e ny.fst (below_pow ny hx.fst l) (by omega))
    -- an earlier part ω^a·(m+1) in front
    have front : ∀ (m' : ℕ) (g : ONote), m = (m'+1).succPNat → ∀ y, y.NF → y < ONote.oadd a m 0 → (∀ z, z.NF → z < ONote.oadd a 1 0 → size z ≤ size y → z < g) → y < ONote.oadd a m'.succPNat g := by
      intro m' g em y ny l h
      cases y with
      | zero => exact oadd_pos _ _ _
      | oadd e k c =>
        haveI := hx.fst
        rcases lt_cases ny (NF.oadd_zero a m) l with q | ⟨rfl,q⟩ | ⟨_,_,q⟩
        · exact oadd_lt_oadd_1 ny q
        · rw [em,Nat.succPNat_coe] at q
          rcases Nat.lt_or_ge (k:ℕ) (m'+1) with r | r
          · exact oadd_lt_oadd_2 ny (by rw [Nat.succPNat_coe]; omega)
          · obtain rfl : k = m'.succPNat := PNat.coe_inj.mp (by rw [Nat.succPNat_coe]; omega)
            refine oadd_lt_oadd_3 (h c ny.snd ?_ (size_parts _ _ _).2.2)
            rw [lt_def]; simpa [ONote.repr] using ny.snd'.repr_lt
        · exact absurd q (by rw [lt_def]; simp)
    have m1 : m.natPred = 0 → m = 1 := fun e => by have := PNat.natPred_add_one m; rw [e] at this; exact PNat.coe_inj.1 this.symm
    have m2 : ∀ m', m.natPred = m'+1 → m = (m'+1).succPNat := fun m' e => by rw [← e,← PNat.coe_inj,Nat.succPNat_coe,← Nat.add_one,PNat.natPred_add_one]
    rw [fundamentalSequence]
    rcases eb : b.fundamentalSequence with (⟨_ | b'⟩ | f)
    · rw [eb] at pb
      obtain rfl : b = 0 := pb
      rcases ea : a.fundamentalSequence with (⟨_ | a'⟩ | f) <;> rcases em : m.natPred with - | m' <;> simp only [Good] <;> rw [ea] at pa iha
      · obtain rfl : a = 0 := pa
        obtain rfl := m1 em
        simp [size]
      · obtain rfl : a = 0 := pa
        have em' := m2 _ em
        simp [size,zero_def,em',size0]
      · obtain rfl := m1 em
        exact ⟨by simp [size,zero_def,size0,show size a = size a'+1 from iha],lastS a' ea⟩
      · have em' := m2 _ em
        refine ⟨by simp only [size,zero_def,show size a = size a'+1 from iha,em',Nat.succPNat_coe]; simp [size0]; ring,fun i y ny l s => ?_⟩
        exact front m' _ em' y ny l fun z nz lz sz => lastS a' ea i z nz lz (by omega)
      · obtain rfl := m1 em
        exact ⟨by simp [size,zero_def,size0,iha.1],lastL f ea⟩
      · have em' := m2 _ em
        refine ⟨by simp only [size,zero_def,iha.1,em',Nat.succPNat_coe]; simp [size0]; ring,fun i y ny l s => ?_⟩
        exact front m' _ em' y ny l fun z nz lz sz => lastL f ea i z nz lz (by omega)
    · rw [eb] at ihb
      simp only [Good,size] at ihb ⊢; omega
    · rw [eb] at ihb
      refine ⟨by have := ihb.1; simp only [size] at this ⊢; omega,fun i y ny l s => ?_⟩
      cases y with
      | zero => exact oadd_pos _ _ _
      | oadd e k c =>
        rcases lt_cases ny hx l with q | ⟨rfl,q⟩ | ⟨rfl,rfl,q⟩
        · exact oadd_lt_oadd_1 ny q
        · exact oadd_lt_oadd_2 ny q
        · exact oadd_lt_oadd_3 (ihb.2 i c ny.snd q ((size_parts _ _ _).2.2.trans s))

/-- One move with answer i. -/
def move (i : ℕ) (x : ONote) : ONote := match fundamentalSequence x with
  | .inl none => 0
  | .inl (some a) => a
  | .inr f => f i
theorem move_nf (i : ℕ) (x : ONote) (hx : x.NF) : (move i x).NF := by
  have p := fundamentalSequence_has_prop x
  unfold move
  rcases e : fundamentalSequence x with (⟨_ | a⟩ | f) <;> rw [e] at p
  · exact .zero
  · exact p.2 hx
  · exact (p.2.1 i).2.2 hx
/-- The same on normal forms. -/
def mv (i : ℕ) (x : NONote) : NONote := ⟨move i x.1,move_nf i x.1 x.2⟩

theorem mv_lt (i : ℕ) (x : NONote) (z : x ≠ 0) : mv i x < x := by
  have p := fundamentalSequence_has_prop x.1
  show move i x.1 < x.1
  unfold move
  rcases e : fundamentalSequence x.1 with (⟨_ | a⟩ | f) <;> rw [e] at p
  · exact absurd (Subtype.ext (show x.1 = 0 from p)) z
  · show ONote.repr a < ONote.repr x.1; rw [p.1]; exact Order.lt_succ _
  · exact (p.2.1 i).2.1
theorem mv_small (x : NONote) (z : x ≠ 0) : size x.1 ≤ size (mv 0 x).1+1 := by
  have p := fundamentalSequence_has_prop x.1
  have g := good x.1 x.2
  show _ ≤ size (move 0 x.1)+1
  unfold move
  rcases e : fundamentalSequence x.1 with (⟨_ | a⟩ | f) <;> rw [e] at p g
  · exact absurd (Subtype.ext (show x.1 = 0 from p)) z
  · exact le_of_eq g
  · exact le_of_eq g.1
theorem mv_hit (i : ℕ) (x y : NONote) (l : y < x) (s : size y.1 ≤ i) : y ≤ mv i x := by
  have p := fundamentalSequence_has_prop x.1
  have g := good x.1 x.2
  show ONote.repr y.1 ≤ ONote.repr (move i x.1)
  have l' : ONote.repr y.1 < ONote.repr x.1 := l
  unfold move
  rcases e : fundamentalSequence x.1 with (⟨_ | a⟩ | f) <;> rw [e] at p g
  · rw [show x.1 = 0 from p] at l'; simp at l'
  · rw [p.1] at l'; exact Order.lt_succ_iff.mp l'
  · exact (g.2 i y.1 y.2 l' s).le
theorem zero_le' (x : NONote) : 0 ≤ x := by show ONote.repr 0 ≤ ONote.repr x.1; simp

/-- **Below ε₀ two plays suffice**: k is the length of the play with answer 0 (ω^(b+1)[i] = ω^b·(i+1)), j the length of the play with answer k. The two numbers determine x. -/
theorem eps_two_plays {x y : NONote} {k j : ℕ} (hx : Play 0 mv 0 x k) (hy : Play 0 mv 0 y k) (hx' : Play 0 mv k x j) (hy' : Play 0 mv k y j) : x = y :=
  two_plays (N := fun x => size x.1) zero_le' rfl mv_small (fun n x y => mv_hit n x y) hx hy hx' hy'
/-- Every play ends. -/
theorem eps_play_ends (n : ℕ) (x : NONote) : ∃ k, Play 0 mv n x k := play_ends mv_lt n x

theorem play_nat (n k : ℕ) (h : (ofNat k).NF) : Play 0 mv n ⟨ofNat k,h⟩ k := by
  induction k with
  | zero => exact .stop
  | succ k ih =>
    have e : mv n ⟨ofNat (k+1),h⟩ = ⟨ofNat k,inferInstance⟩ := by
      apply Subtype.ext
      show move n (ofNat (k+1)) = ofNat k
      cases k <;> rfl
    refine .step (fun q => ?_) (by rw [e]; exact ih _)
    have := congrArg Subtype.val q
    cases this
/-- **One play does not suffice**: with answer n the plays from ω and from n+2 have the same length. -/
theorem one_play_not (n : ℕ) : ∃ x y : NONote, x ≠ y ∧ ∃ k, Play 0 mv n x k ∧ Play 0 mv n y k := by
  have w : ONote.omega.NF := by unfold ONote.omega; infer_instance
  refine ⟨⟨ONote.omega,w⟩,⟨ofNat (n+2),inferInstance⟩,fun q => ?_,n+2,.step (fun q => ?_) ?_,play_nat _ _ _⟩
  · have := congrArg Subtype.val q
    simp [ONote.omega] at this
  · have := congrArg Subtype.val q; cases this
  · have e : mv n ⟨ONote.omega,w⟩ = ⟨ofNat (n+1),inferInstance⟩ := Subtype.ext rfl
    rw [e]; exact play_nat _ _ _

#print axioms two_plays
#print axioms normed_two_plays
#print axioms one_play_not
#print axioms eps_two_plays
#print axioms eps_play_ends
end LogicUnity.CrossRepo.RoadTwoPlays
