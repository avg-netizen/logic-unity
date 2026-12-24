import LogicUnity.CrossRepo.RoadWeakBaseSenClo
import LogicUnity.CrossRepo.RoadWeakBaseSenNam
/-! Second reading of `fullSent`, `leaSent`, `cmpSent`, `mulSent`, `isigSent`: what each says in a model, written down again by the reader, with the notions spelled out where they are short. -/
universe u
namespace LogicUnity.CrossRepo.WeakBase.Syn
open LogicUnity.CrossRepo.WeakBase
variable (𝔐 : Model.{u}) [RCA0 𝔐]

/-- y is an increasing list of names. -/
def Inclist (D L : Set 𝔐.N) (y : 𝔐.N) : Prop := Tup (NmD D L) (NmL L) (len y) y
/-- D is a datum and x a copy of it. -/
def IsCp (D L : Set 𝔐.N) (d x : 𝔐.N) : Prop := AxD d ∧ CopD D L d x

def R1 : Prop := ∀ D L : Set 𝔐.N, Lin D L → ∀ y, Inclist 𝔐 D L y → ((∃ d, IsCp 𝔐 D L d y) ↔ Closed (len y) y)
def R2 : Prop := ∀ D L : Set 𝔐.N, Lin D L → ∀ y, (∀ q < len y, ent y q ∈ NmD D L) → ∃ d x, IsCp 𝔐 D L d x ∧ (∀ q < len y, ∃ p < len x, ent x p = ent y q) ∧
  ∀ s, (∃ p < len x, SeedAt s (ent x p)) → ∃ q < len y, ∃ i < len (ent y q), fst (ent (ent y q) i) = s + 1
def R3 : Prop := ∀ D L D' L' : Set 𝔐.N, Lin D L → Lin D' L' → ∀ d d' x x', IsCp 𝔐 D L d x → IsCp 𝔐 D' L' d' x' → ((len x = len x' ∧ Same L L' (len x) x x') ↔ d = d')
def R4 : Prop := ∀ D L : Set 𝔐.N, Lin D L → ∀ d d' x x', IsCp 𝔐 D L d x → IsCp 𝔐 D L d' x' → {z | ∃ i < len x, ent x i = z} = {z | ∃ i < len x', ent x' i = z} → x = x' ∧ d = d'
def R5 : Prop := ∀ D L : Set 𝔐.N, Lin D L → ∃ S ∈ 𝔐.sets, ∀ d, d ∈ S ↔ ∃ x, IsCp 𝔐 D L d x
def R6 : Prop := ∀ D L : Set 𝔐.N, Lin D L →
  ((∀ d, (∃ x, IsCp 𝔐 D L d x) → ∃ x, CopD D L d x ∧ ∀ x', CopD D L d x' → ∀ p < fst d, ¬ Less (NmL L) (ent x' p) (ent x p)) ↔
    ∀ m, (∃ e, Tup D L m e) → ∃ e, Tup D L m e ∧ ∀ e', Tup D L m e' → ∀ i < m, ¬ Less L (ent e' i) (ent e i))
/-- Two functions that give the same shift on all names agree on D. No order is assumed, and no monotonicity. -/
def R7 : Prop := ∀ D L : 𝔐.sets, ∀ G F F' : Set 𝔐.N, ∀ (g : IsFun G) (f : IsFun F) (f' : IsFun F'),
  (∀ x ∈ NmD D.1 L.1, Shf D.1 f x (g.val x)) → (∀ x ∈ NmD D.1 L.1, Shf D.1 f' x (g.val x)) → ∀ s ∈ D.1, f.val s = f'.val s
def R8 : Prop := ∀ n : 𝔐.N, ∃ b, ∀ d, AxD d ∧ fst d = n → d < b

theorem full_again : Tru 𝔐 fullSent ↔ Tru 𝔐 levelSent ∧ R1 𝔐 ∧ R2 𝔐 ∧ R3 𝔐 ∧ R4 𝔐 ∧ R5 𝔐 ∧ R6 𝔐 ∧ R7 𝔐 ∧ R8 𝔐 := by
  rw [fullSent, levelSent, tru_tr, tru_tr]
  simp only [fullX, sat_and, tru_closed, tru_hull, tru_same, tru_set, tru_occs, tru_good, tru_shift, tru_few]
  have ln {D L : Set 𝔐.N} {d x : 𝔐.N} (h : CopD D L d x) : len x = fst d := h.1.len
  refine and_congr_right fun _ => and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))))))
  · exact forall₂_congr fun D L => forall_congr' fun l => forall₂_congr fun y t => ⟨Iff.symm, Iff.symm⟩
  · refine forall₂_congr fun D L => forall_congr' fun l => forall₂_congr fun y t => exists₂_congr fun d x => ?_
    constructor
    · rintro ⟨a, b, c, e⟩
      exact ⟨⟨a, b⟩, by rw [ln b]; exact fun q hq => c q hq, by rw [ln b]; rintro s ⟨p, hp, h⟩; exact e p hp s h⟩
    · rintro ⟨⟨a, b⟩, c, e⟩
      rw [ln b] at c e
      exact ⟨a, b, c, fun p hp s h => e s ⟨p, hp, h⟩⟩
  · refine forall₂_congr fun D L => forall₂_congr fun D' L' => forall₂_congr fun l l' => forall₂_congr fun d d' => forall₂_congr fun x x' => ?_
    constructor
    · rintro h ⟨a, b⟩ ⟨a', b'⟩; rw [ln b, ln b']; exact (h a a' b b').symm
    · intro h a a' b b'; have := h ⟨a, b⟩ ⟨a', b'⟩; rw [ln b, ln b'] at this; exact this.symm
  · refine forall₂_congr fun D L => forall_congr' fun l => forall₂_congr fun d d' => forall₂_congr fun x x' => ?_
    constructor
    · rintro h ⟨a, b⟩ ⟨a', b'⟩ e; rw [ln b, ln b'] at e; exact (h a a' b b' fun z => Set.ext_iff.mp e z).symm
    · intro h a a' b b' e; refine (h ⟨a, b⟩ ⟨a', b'⟩ ?_).symm; rw [ln b, ln b']; exact Set.ext e
  · refine forall₂_congr fun D L => forall_congr' fun l => ?_
    constructor
    · exact fun h => ⟨_, h, fun d => ⟨fun ⟨a, x, b⟩ => ⟨x, a, b⟩, fun ⟨x, a, b⟩ => ⟨a, x, b⟩⟩⟩
    · rintro ⟨S, hS, h⟩
      have : {d | AxD d ∧ ∃ c, CopD D L d c} = S := Set.ext fun d => ⟨fun ⟨a, x, b⟩ => (h d).mpr ⟨x, a, b⟩, fun k => by obtain ⟨x, a, b⟩ := (h d).mp k; exact ⟨a, x, b⟩⟩
      rw [this]; exact hS
  · refine forall₂_congr fun D L => forall_congr' fun l => iff_congr ?_ ?_
    · constructor
      · rintro h d ⟨x, a, b⟩; exact h d a ⟨x, b⟩
      · rintro h d a ⟨x, b⟩; exact h d ⟨x, a, b⟩
    · constructor
      · rintro h m ⟨e, he⟩; exact h m e he
      · intro h m e he; exact h m ⟨e, he⟩
  · constructor
    · intro h D L G F F' g f f' a b; exact h D L G F F' g f f' fun x hx => ⟨a x hx, b x hx⟩
    · intro h D L G F F' g f f' a; exact h D L G F F' g f f' (fun x hx => (a x hx).1) fun x hx => (a x hx).2
  · exact forall_congr' fun n => exists_congr fun b => forall_congr' fun d => ⟨fun h k => h k.1 k.2, fun h a b => h ⟨a, b⟩⟩

/-! The three sentences on one named map. -/
theorem lea_again : Tru 𝔐 leaSent ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ B ∈ Pw D L, ∀ y, ClosedB D L B y →
    ∃ c, CopB D L B y c ∧ ∀ c', CopB D L B y c' → ∀ p < len y, ¬ LexS L (ent c' p) (ent c p) := tru_leaB
theorem cmp_again : Tru 𝔐 cmpSent ↔ ∀ D L : Set 𝔐.N, WO D L → ∀ B ∈ Pw D L, ∃ F ∈ 𝔐.sets, ∀ y y' c c', ClosedB D L B y → ClosedB D L B y' → LeastB D L B y c → LeastB D L B y' c' →
    ∀ p < len y, ∀ q < len y', (RCA0.pair (RCA0.pair y p) (RCA0.pair y' q) ∈ F ↔ LexS L (ent c p) (ent c' q)) :=
  tru_cmpB.trans (forall₂_congr fun _ _ => forall_congr' fun _ => forall₂_congr fun _ _ => exists_congr fun _ => and_congr_right fun _ =>
    ⟨fun h y y' c c' a b => h y y' a b c c', fun h y y' a b c c' => h y y' c c' a b⟩)
theorem mul_again : Tru 𝔐 mulSent ↔ ∀ D L : Set 𝔐.N, WO D L → (∀ m, ∃ e, Tup D L m e) → ∃ G, ∃ g : IsFun G,
    (∀ x ∈ Pw D L, g.val x ∈ Pw D L) ∧ (∀ a ∈ Pw D L, ∀ b ∈ Pw D L, ∀ c ∈ Pw D L, AddR L a b c → AddR L (g.val a) (g.val b) (g.val c)) ∧
    (∀ a ∈ Pw D L, ∀ b ∈ Pw D L, LexS L a b → LexS L (g.val a) (g.val b)) ∧
    ∀ y ∈ Pw D L, (∃ x ∈ Pw D L, g.val x = y) ↔ ∀ i < len y, ∃ u ∈ D, Less L u (ent y i) :=
  tru_mul.trans (forall₂_congr fun _ _ => forall₂_congr fun _ _ => exists₂_congr fun _ _ =>
    ⟨fun h => ⟨h.into, fun a ha b hb c hc => h.add a b c ha hb hc, fun a ha b hb => h.inc a b ha hb, h.rng⟩,
     fun ⟨a, b, c, d⟩ => ⟨a, fun x y z hx hy hz => b x hx y hy z hz, fun x y hx hy => c x hx y hy, d⟩⟩)
/-- Each is derivable iff it is true in every model, with no hypothesis left out. -/
theorem all_again : (Prv RCA fullSent ∧ Prv RCA (collSent ⟺ leaSent) ∧ Prv RCA (isigSent ⟺ cmpSent) ∧ Prv RCA (rangeSent ⟺ mulSent)) := ⟨full_prv, lea_prv, cmp_prv, mul_prv⟩
#print axioms full_again
#print axioms mul_again
#print axioms all_again
end LogicUnity.CrossRepo.WeakBase.Syn
