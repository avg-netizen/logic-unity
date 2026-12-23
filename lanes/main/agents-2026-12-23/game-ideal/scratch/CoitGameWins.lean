import CoitGameClosed

/-!
# Winning strategies of the second player

`Wins Ω δ τ`: the strategy τ of the second player gives increasing answers that decide the moves, against each sequence of moves with at
most |Ω| sets and functions at each step before δ.

* `Wins.answers`: then `Answers Ω δ`, that is, the first player has no winning strategy.
* `wins_iff_sys`: **the second player has a winning strategy in the game of length |Ω|⁺ iff there is a system of filters over an order
  that is closed under descending sequences of length below |Ω|⁺.** From a strategy one takes its positions as the order.
-/

namespace LogicUnity.CrossRepo.MainCoitPart
open Set Ordinal Cardinal

set_option autoImplicit false

universe u v

section
variable {Ω : Type u} [LinearOrder Ω]

/-- A strategy of the second player: the step and the moves up to this step determine the answer. -/
abbrev Reply (Ω : Type u) := ∀ a : Ordinal.{u}, (Iic a → Set (Set Ω) × Set (Ω → Ω)) → Filter Ω

/-- A small move. -/
def Small (m : Set (Set Ω) × Set (Ω → Ω)) : Prop := #m.1 ≤ #Ω ∧ #m.2 ≤ #Ω

/-- **τ wins the game of length δ.** -/
def Wins (δ : Ordinal.{u}) (τ : Reply Ω) : Prop :=
  ∀ m : Ordinal.{u} → Set (Set Ω) × Set (Ω → Ω), (∀ a, Small (m a)) →
    (∀ a b, a ≤ b → b < δ → τ b (fun d => m d) ≤ τ a fun d => m d) ∧ ∀ a < δ, Decides (τ a fun d => m d) (m a).1 (m a).2

open Classical in
/-- **A winning strategy of the second player answers each strategy of the first.** -/
theorem Wins.answers {δ : Ordinal.{u}} {τ : Reply Ω} (w : Wins δ τ) : Answers Ω δ := by
  intro σ hσ
  let step (a : Ordinal.{u}) (h : ∀ b, b < a → Set (Set Ω) × Set (Ω → Ω)) : Set (Set Ω) × Set (Ω → Ω) :=
    if a < δ then σ a fun b => τ b fun d => h d.1 ((mem_Iic.mp d.2).trans_lt b.2) else (∅, ∅)
  let m : Ordinal.{u} → Set (Set Ω) × Set (Ω → Ω) := WellFoundedLT.fix step
  have eq (a : Ordinal.{u}) : m a = if a < δ then σ a fun b => τ b fun d => m d else (∅, ∅) := WellFoundedLT.fix_eq step a
  obtain ⟨h1, h2⟩ := w m fun a => by
    rw [eq a]; split_ifs with ha
    · exact hσ a ha _
    · exact ⟨by simp, by simp⟩
  refine ⟨fun a => τ a fun d => m d, h1, fun a ha => ?_⟩
  have := h2 a ha
  rw [eq a, if_pos ha] at this
  exact this

/-! ### From a system to a strategy -/

/-- **A closed system gives a winning strategy.** -/
theorem FilterSys.wins {P : Type v} [Preorder P] {G : P → Filter Ω} (h : FilterSys Ω P G) (cl : ClosedDown P #Ω) (inf : ℵ₀ ≤ #Ω) :
    ∃ τ : Reply Ω, Wins (Order.succ #Ω).ord τ := by
  classical
  obtain ⟨p0⟩ := cl.nonempty
  let Q (m : Ordinal.{u} → Set (Set Ω) × Set (Ω → Ω)) (a : Ordinal.{u}) (_ : Iio a → P) (q : P) : Prop := Settles G q (m a)
  let ext (a : Ordinal.{u}) (m : Iic a → Set (Set Ω) × Set (Ω → Ω)) (b : Ordinal.{u}) : Set (Set Ω) × Set (Ω → Ω) :=
    if hb : b ≤ a then m ⟨b, hb⟩ else (∅, ∅)
  refine ⟨fun a m => G (dseq (Q (ext a m)) p0 a), fun m hm => ?_⟩
  have eq (a : Ordinal.{u}) : dseq (Q (ext a fun d => m d)) p0 a = dseq (Q m) p0 a := dseq_congr p0 fun b hb => by
    funext s q
    change Settles G q (ext a (fun d => m d) b) = Settles G q (m b)
    rw [show ext a (fun d => m d) b = m b from dif_pos hb]
  obtain ⟨h1, h2⟩ := dseq_spec (Q := Q m) cl p0 (δ := (Order.succ #Ω).ord) (fun a ha => Order.lt_succ_iff.mp (lt_ord.mp ha))
    fun a _ _ p => h.settle cl.distrib inf (hm a).1 (hm a).2 p
  simp only [eq]
  refine ⟨fun a b l hb => h.anti _ _ (h1 a b l hb), fun a ha => ⟨h.tail _, h.common _, fun S hS => ?_, fun f hf k => ?_⟩⟩
  · exact (h2 a ha).1 S (.inl (.inl (.inl hS)))
  · exact ((h2 a ha).2 f hf).resolve_left fun no => h.not_both k no

/-! ### From a strategy to a system -/

/-- A position in a game of length δ: the last step and the moves (those after the last step do not count). -/
structure Posn (Ω : Type u) (δ : Ordinal.{u}) where
  last : Ordinal.{u}
  lt : last < δ
  m : Ordinal.{u} → Set (Set Ω) × Set (Ω → Ω)
  small : ∀ a, Small (m a)

/-- Later positions are smaller. -/
instance (δ : Ordinal.{u}) : Preorder (Posn Ω δ) where
  le q p := p.last ≤ q.last ∧ ∀ b ≤ p.last, q.m b = p.m b
  le_refl p := ⟨le_rfl, fun _ _ => rfl⟩
  le_trans r q p h k := ⟨k.1.trans h.1, fun b hb => (h.2 b (hb.trans k.1)).trans (k.2 b hb)⟩

/-- The last answer. -/
def Posn.reply {δ : Ordinal.{u}} (τ : Reply Ω) (p : Posn Ω δ) : Filter Ω := τ p.last fun d => p.m d

theorem Posn.reply_le {δ : Ordinal.{u}} {τ : Reply Ω} (w : Wins δ τ) {p q : Posn Ω δ} (l : q ≤ p) : q.reply τ ≤ p.reply τ := by
  have := (w q.m q.small).1 _ _ l.1 q.lt
  have e : (fun d : Iic p.last => q.m d) = fun d : Iic p.last => p.m d := funext fun d => l.2 d.1 d.2
  rw [e] at this; exact this

open Classical in
/-- One more move. -/
theorem Posn.next {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) (p : Posn Ω δ) {m : Set (Set Ω) × Set (Ω → Ω)} (hm : Small m) :
    ∃ q ≤ p, q.m q.last = m := by
  refine ⟨⟨Order.succ p.last, hδ.succ_lt p.lt, fun b => if b ≤ p.last then p.m b else m, fun b => ?_⟩,
    ⟨Order.le_succ _, fun b hb => if_pos hb⟩, if_neg (not_le.mpr (Order.lt_succ _))⟩
  change Small (if b ≤ p.last then p.m b else m)
  split_ifs
  · exact p.small b
  · exact hm

theorem Wins.sys {δ : Ordinal.{u}} (hδ : Order.IsSuccLimit δ) (inf : ℵ₀ ≤ #Ω) {τ : Reply Ω} (w : Wins δ τ) :
    FilterSys Ω (Posn Ω δ) (Posn.reply τ) where
  anti p q l := Posn.reply_le w l
  tail p := ((w p.m p.small).2 _ p.lt).tail
  common p := ((w p.m p.small).2 _ p.lt).common
  ultra p S := by
    have one : #({S} : Set (Set Ω)) ≤ #Ω := by rw [mk_singleton]; exact one_le_aleph0.trans inf
    obtain ⟨q, l, e⟩ := p.next hδ (m := ({S}, ∅)) ⟨one, by simp⟩
    exact ⟨q, l, ((w q.m q.small).2 _ q.lt).ultra S (by rw [e]; exact rfl)⟩
  press p f hf := by
    have one : #({f} : Set (Ω → Ω)) ≤ #Ω := by rw [mk_singleton]; exact one_le_aleph0.trans inf
    obtain ⟨q, l, e⟩ := p.next hδ (m := (∅, {f})) ⟨by simp, one⟩
    exact ⟨q, l, ((w q.m q.small).2 _ q.lt).normal f (by rw [e]; exact rfl) (Posn.reply_le w l hf)⟩

omit [LinearOrder Ω] in
open Classical in
/-- **Positions are closed**: the moves of a descending sequence of positions form a sequence of moves. -/
theorem Posn.closed (inf : ℵ₀ ≤ #Ω) : ClosedDown (Posn Ω (Order.succ #Ω).ord) #Ω := by
  intro a s ha hs
  have r : (Order.succ #Ω).IsRegular := isRegular_succ inf
  let g (t : a.ToType) : Posn Ω (Order.succ #Ω).ord := s (ToType.mk.symm t)
  have hb : (⨆ t, (g t).last) < (Order.succ #Ω).ord := iSup_lt_of_lt_cof (by rw [r.cof_ord, mk_toType]; exact Order.lt_succ_iff.mpr ha)
    fun t => (g t).lt
  let m (b : Ordinal.{u}) : Set (Set Ω) × Set (Ω → Ω) := if k : ∃ i, b ≤ (s i).last then (s k.choose).m b else (∅, ∅)
  have hm (i : Iio a) (b : Ordinal.{u}) (h : b ≤ (s i).last) : m b = (s i).m b := by
    have k : ∃ i, b ≤ (s i).last := ⟨i, h⟩
    rw [show m b = (s k.choose).m b from dif_pos k]
    rcases le_total k.choose i with l | l
    · exact ((hs l).2 b k.choose_spec).symm
    · exact (hs l).2 b h
  refine ⟨⟨_, hb, m, fun b => ?_⟩, fun i => ⟨?_, hm i⟩⟩
  · by_cases k : ∃ i, b ≤ (s i).last
    · rw [hm _ b k.choose_spec]; exact (s _).small b
    · rw [show m b = (∅, ∅) from dif_neg k]; exact ⟨by simp, by simp⟩
  · have := Ordinal.le_iSup (fun t => (g t).last) (ToType.mk i)
    simpa only [g, OrderIso.symm_apply_apply] using this

/-- **The game of length |Ω|⁺ and closed systems.** -/
theorem wins_iff_sys (inf : ℵ₀ ≤ #Ω) : (∃ τ : Reply Ω, Wins (Order.succ #Ω).ord τ) ↔
    ∃ (P : Type (u+1)) (_ : Preorder P) (G : P → Filter Ω), FilterSys Ω P G ∧ ClosedDown P #Ω :=
  ⟨fun ⟨τ, w⟩ => ⟨_, _, Posn.reply τ, w.sys (isSuccLimit_ord (inf.trans (Order.le_succ _))) inf, Posn.closed inf⟩,
    fun ⟨_, _, _, h, cl⟩ => h.wins cl inf⟩

end

end LogicUnity.CrossRepo.MainCoitPart
#print axioms LogicUnity.CrossRepo.MainCoitPart.wins_iff_sys
#print axioms LogicUnity.CrossRepo.MainCoitPart.Wins.answers
