import LogicUnity.CrossRepo.RealizeReplicaMap

/-!
# What a comparison preserves before evaluation

Positions are numbered from zero, rows from one. A row at x has
exactly the same word everywhere from f x up to, but excluding, f(x+1).
A completed row can therefore have arbitrarily many copies.
-/

namespace LogicUnity.CrossRepo.RealizeReplica

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawCallOrder
open LaverFBridge AppRibbonCopy RealizeQiTrace RealizeQiSource
open RealizeQiProcess (rowCode inputs)
open RealizePair TriplesMeasureSeeds SubtleOmega RealizeBranches
open AppSemanticCompletion ReflectionCompletion AppMixedSuffix RawOrderedCopy

variable {a b c d i k m n r t u : ℕ} {f g : ℕ → ℕ} {P Q R : Pat} {T S V : Deck}

def word (T : Deck) (x : ℕ) := rowCode T (x-1)

structure Carries (m n : ℕ) (f : ℕ → ℕ) (T S : Deck) : Prop where
  mono : StrictMono f
  low : f 1 = 1
  top : f (m+1) = n+1
  len : T.2.length = m
  len' : S.2.length = n
  point : ∀ x ≤ m+1, S.1 (f x) = T.1 x
  words : ∀ x, 1 ≤ x → x ≤ m → ∀ y, f x ≤ y → y < f (x+1) → word S y = word T x

theorem bracket {x y z : ℕ} (m : StrictMono f) (l : f x ≤ z) (r : z < f y) :
    ∃ k, x ≤ k ∧ k < y ∧ f k ≤ z ∧ z < f (k+1) := by
  induction y with
  | zero =>
    have := m.monotone (Nat.zero_le x)
    omega
  | succ y ih =>
    by_cases a : z < f y
    · obtain ⟨k,u,v,t,b⟩ := ih a
      exact ⟨k,u,v.trans (Nat.lt_succ_self _),t,b⟩
    exact ⟨y,Nat.le_of_lt_succ (m.lt_iff_lt.mp (l.trans_lt r)),Nat.lt_succ_self _,
      le_of_not_gt a,r⟩

namespace Carries

theorem refl (len : T.2.length = m) : Carries m m id T T :=
  ⟨strictMono_id,rfl,rfl,len,len,fun _ _ => rfl,fun x _ _ y l r => by
    simp only [id_eq] at l r;rw [show y=x by omega]⟩

theorem trans (h : Carries m n f T S) (w : Carries n k g S V) :
    Carries m k (g ∘ f) T V := by
  refine ⟨w.mono.comp h.mono,by simp [h.low,w.low],by simp [h.top,w.top],h.len,w.len',
    fun x l => (w.point (f x) ((h.mono.monotone l).trans_eq h.top)).trans (h.point x l),?_⟩
  intro x p b y l r
  obtain ⟨z,e,d,u,v⟩ := bracket w.mono (x:=f x) (y:=f (x+1)) l r
  have j := h.mono.monotone (Nat.succ_le_succ b)
  have a := h.mono.monotone p
  rw [h.top] at j
  rw [h.low] at a
  exact (w.words z (a.trans e) (Nat.le_of_lt_succ (d.trans_le j)) _ u v).trans (h.words x p b _ e d)

theorem words_at (h : Carries m n f T S) {x : ℕ} (p : 1 ≤ x) (b : x ≤ m) :
    word S (f x) = word T x := h.words x p b _ le_rfl (h.mono (Nat.lt_succ_self _))

theorem congr (h : Carries m n f T S) (w : StrictMono g) (e : ∀ x ≤ m+1, g x = f x) :
    Carries m n g T S := by
  refine ⟨w,(e _ (by omega)).trans h.low,(e _ le_rfl).trans h.top,h.len,h.len',?_,?_⟩
  · intro x b; rw [e _ b,h.point x b]
  intro x p b
  rw [e x (by omega),e (x+1) (by omega)]
  exact h.words x p b

end Carries

theorem old_word (len : T.2.length = P.length) (p : 0 < a) (b : a ≤ P.length)
    (w : Code) {x : ℕ} (l : x ≤ P.length) :
    word (RealizeQiTrace.round P T a w) x = word T x :=
  (prefix_get (prefix_round len a w).1 (i:=x-1) (by omega) Code.gen).symm

theorem new_word (len : T.2.length = P.length) (p : 0 < a) (b : a ≤ P.length)
    (w : Code) {x : ℕ} (l : a ≤ x) (u : x ≤ P.length) :
    word (RealizeQiTrace.round P T a w) (x+(P.length+1-a)) = w.app (word T x) := by
  have t : x+(P.length+1-a)-1 < (RealizeQiTrace.round P T a w).2.length := by
    rw [round_length len p b];omega
  rw [word,rowCode,List.getD_eq_getElem _ _ t,word,rowCode,List.getD_eq_getElem _ _ (by omega)]
  simp only [round_eq len p b]
  rw [List.getElem_append_right (by omega),List.getElem_map,List.getElem_drop]
  congr 2
  omega

theorem new_point (len : T.2.length = P.length) (p : 0 < a) (b : a ≤ P.length)
    (w : Code) {x : ℕ} (l : a < x) (u : x ≤ P.length+1) :
    (RealizeQiTrace.round P T a w).1 (x+(P.length+1-a)) = w.app (T.1 x) := by
  rw [round_eq len p b]
  simp only [rise,if_neg (show ¬x+(P.length+1-a) ≤ P.length+1 by omega),Nat.add_sub_cancel,
    if_pos u]


end LogicUnity.CrossRepo.RealizeReplica

#print axioms LogicUnity.CrossRepo.RealizeReplica.bracket
#print axioms LogicUnity.CrossRepo.RealizeReplica.Carries.refl
#print axioms LogicUnity.CrossRepo.RealizeReplica.Carries.trans
#print axioms LogicUnity.CrossRepo.RealizeReplica.Carries.congr
#print axioms LogicUnity.CrossRepo.RealizeReplica.old_word
#print axioms LogicUnity.CrossRepo.RealizeReplica.new_word
#print axioms LogicUnity.CrossRepo.RealizeReplica.new_point
