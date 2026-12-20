import LogicUnity.CrossRepo.RealizeTapePointwiseBetween
import LogicUnity.CrossRepo.RealizeTapePointwiseSharp

/-!
# Local leastness after appending a triple from the second position

On a tight prefix ending at 2^n, squaring succeeds exactly when n
is a power of two. Otherwise raising the last address to the next
tower before squaring produces a cheaper chart than every extension
of the tight prefix. This already gives a local decision at every
successful cap, without a totality assumption.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open AppFiniteCriticalAction RealizeFiniteOrbits
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart

variable {P : Pat} {xs ys : List ℕ} {a b x y n k : ℕ}

structure Tight (P : Pat) (xs : List ℕ) : Prop extends Sharp P xs where
  exact_at : ∀ {k}, pool P k ≠ [] → envelope P k = xs

def Obstructed (P : Pat) : Prop :=
  ∀ {k}, pool P k ≠ [] → simultaneous P k = false

theorem sparse_attach (v : Valid P) (l : a ≤ P.length) :
    Sparse P [expansionTag a P.length] :=
  sparse_triples (attach_valid v l) (by
    intro r m
    obtain rfl := List.mem_singleton.mp m
    rfl)

theorem Obstructed.attach (v : Valid P) (l : a ≤ P.length) (b : Obstructed P) :
    Obstructed (RealizeTapePointwise.attach P a) :=
  fun {_} e => (sparse_attach v l).reject v (attach_valid v l)
    (b (pool_prefix e v (List.prefix_append ..)))

theorem envelope_attach (v : Valid P) (l : a ≤ P.length) (e : pool (attach P a) k ≠ []) :
    envelope (attach P a) k = envelope P k ++ [last (select (attach P a) k e)] := by
  have h : (envelope (attach P a) k).take (P.length+2) = envelope P k :=
    (sparse_attach v l).envelope_eq v (attach_valid v l)
  rw [envelope,←List.map_take,List.take_range,min_eq_left (by simp)] at h
  rw [envelope,List.range_succ,List.map_append,List.map_singleton,exact_top e,attach_length]
  rw [h]

theorem base_tight : Tight base [0,1,2,4] := by
  refine ⟨base_sharp,fun {k} e => ?_⟩
  have s := base_sharp.least.1
  have a : low base k 2 ≤ 2 := lower e ((finished s.length).mpr s)
    (by decide : 2 < [0,1,2,4].length)
  have b := low_strict e (by decide : 0 < 1) (by decide)
  have c := low_strict e (by decide : 1 < 2) (by decide)
  have d := exact_top e
  rw [base_sharp.selected e] at d
  change low base k 3 = 4 at d
  change [low base k 0,low base k 1,low base k 2,low base k 3] = _
  rw [show low base k 0 = 0 by omega,show low base k 1 = 1 by omega,
    show low base k 2 = 2 by omega,d]

theorem Tight.extend (p : Tight P xs) (l : a ≤ P.length)
    (h : Sharp (attach P a) (xs ++ [y])) : Tight (attach P a) (xs ++ [y]) := by
  refine ⟨h,fun {k} e => ?_⟩
  have v := p.least.1.valid
  rw [envelope_attach v l e,p.exact_at (pool_prefix e v (List.prefix_append ..)),
    h.selected e,last_attach]

theorem Tight.double (p : Tight P xs) (t : last xs = 2^n) :
    Tight (attach P 0) (xs ++ [2^(n+1)]) :=
  p.extend (Nat.zero_le _) (p.toSharp.double t)

theorem Tight.square (p : Tight P xs) (t : last xs = 2^n) (h : Aligned n) :
    Tight (attach P 1) (xs ++ [2^(n+n)]) := by
  have l := le_trans (show 1 ≤ 2 by decide) p.least.1.valid.base_len
  have a : 1 < 2^n := p.one.symm.trans_lt ((earlier p.least.1 l).trans_eq t)
  have d : Triple 1 (last xs) (last xs * last xs) := by
    rw [t];exact (exact_square_iff a).mpr h
  rw [pow_add,←t]
  exact p.extend l (p.toSharp.square d)

theorem raise_last (h : Admitted P xs) (d : last xs < y) :
    ∃ ys, Admitted P ys ∧ last ys = y ∧ ∀ i ≤ P.length, read ys i = read xs i := by
  obtain ⟨f,c,e⟩ := finite_pair d (Nat.lt_succ_self _)
  have a := image_admitted h (e.trans_lt (Nat.lt_succ_self _))
  refine ⟨_,a,?_,fun i l => ?_⟩
  · rw [←read_last a,read_image (by rw [h.length];omega),read_last h,e]
  rw [read_image (by rw [h.length];omega)]
  exact actN_fix ((earlier h l).trans_eq c.symm)

theorem Tight.competitor (p : Tight P xs) (d : last xs < tower n) :
    ∃ ys, Admitted (attach P 1) ys ∧ last ys = tower (n+1) := by
  obtain ⟨ys,a,h,r⟩ := raise_last p.least.1 d
  have l := le_trans (show 1 ≤ 2 by decide) a.valid.base_len
  refine ⟨ys ++ [tower (n+1)],(attach_iff a.valid l).mpr
    ⟨a,h.trans_lt (tower_lt _),?_⟩,last_attach ..⟩
  rw [h,r _ l,p.one]
  exact jump_tower _

theorem Tight.unaligned (p : Tight P xs) (t : last xs = 2^n) (h : ¬ Aligned n) :
    Obstructed (attach P 1) := by
  intro k e
  have v := p.least.1.valid
  have l := le_trans (show 1 ≤ 2 by decide) v.base_len
  have a : 1 < 2^n := p.one.symm.trans_lt ((earlier p.least.1 l).trans_eq t)
  obtain ⟨r,u⟩ := between_of_unaligned a h
  obtain ⟨ys,w,m⟩ := p.competitor (t.trans_lt u)
  have b := (last_le (selected e).1 w (global e w)).trans_eq m
  apply Bool.eq_false_iff.mpr
  intro g
  have z := (success e g).1.1
  rw [envelope_attach v l e,p.exact_at (pool_prefix e v (List.prefix_append ..))] at z
  obtain ⟨_,q,j⟩ := (attach_iff v l).mp z
  rw [p.one,t] at j
  exact b.not_gt (j.between (t.symm.trans_lt q) r u)

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.raise_last
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Tight.square
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Tight.unaligned
