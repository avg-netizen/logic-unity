import LogicUnity.CrossRepo.RealizeTapePointwiseEngine

/-!
# Building the exact reverse-lexicographic minimum

Appending from zero retains the preceding minimum. Appending from
one first rounds the preceding exponent up to a power of two.
If this changes the exponent then the preceding row started at
zero, so increasing just its final address retains the least
possible earlier prefix.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise.Binary

open LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart

variable {P : Pat} {xs ys : List ℕ} {i x y e k : ℕ}

def Optimal (P : Pat) (xs : List ℕ) : Prop :=
  ∀ ys, Admitted P ys → xs.reverse ≤ ys.reverse

structure Minimum (P : Pat) (xs : List ℕ) (e : ℕ) : Prop extends Engine P e where
  chart : Admitted P xs
  zero : read xs 0 = 0
  one : read xs 1 = 1
  top : last xs = 2^e
  optimal : Optimal P xs
  prior : ∀ k : ℕ, 2^k < e → e < 2^(k+1) →
    ∃ Q, Valid Q ∧ P = attach Q 0 ∧ Optimal Q xs.dropLast

theorem before (p : Admitted P xs) : xs.dropLast ++ [last xs] = xs := by
  cases xs using List.reverseRecOn with
  | nil => have := p.length;simp at this
  | append_singleton xs x => simp [List.dropLast_append_of_ne_nil]

theorem read_prior (p : Admitted P xs) (l : i ≤ P.length) (x : ℕ) :
    read (xs.dropLast ++ [x]) i = read xs i := by
  have u : i < xs.dropLast.length := by rw [List.length_dropLast,p.length];omega
  rw [read_attach u]
  exact (read_attach u (last xs)).symm.trans (by rw [before p])

theorem raise_to (p : Admitted P xs) (l : last xs ≤ x) :
    Admitted P (xs.dropLast ++ [x]) := by
  rcases l.eq_or_lt with rfl|d
  · rwa [before p]
  obtain ⟨ys,t,v,r⟩ := raise_last p d
  have a : ys.dropLast = xs.dropLast := by
    apply List.ext_getElem (by simp [p.length,t.length])
    intro i u w
    have b : i ≤ P.length := by rw [List.length_dropLast,t.length] at u;omega
    rw [←read_pos u,←read_pos w,←read_attach u x,←read_attach w x,read_prior p b,read_prior t b,r i b]
  rwa [←v,←a,before t]

theorem reverse_snoc (l : x ≤ y) (r : x = y → xs.reverse ≤ ys.reverse) :
    (xs ++ [x]).reverse ≤ (ys ++ [y]).reverse := by
  simp only [List.reverse_append,List.reverse_singleton,List.singleton_append]
  rcases l.eq_or_lt with rfl|d
  · exact List.cons_le_cons _ (r rfl)
  exact le_of_lt (List.Lex.rel d)

theorem base_minimum : Minimum base [0,1,2,4] 2 := by
  refine ⟨base_engine,base_sharp.least.1,rfl,rfl,rfl,?_,?_⟩
  · exact fun _ h => pointwise_lex (List.forall₂_reverse_iff.mpr (base_sharp.least.2 _ h))
  intro k l u
  have := exp_lt (j:=1) l
  obtain rfl : k = 0 := by omega
  exact u.false.elim

theorem Minimum.double (m : Minimum P xs e) : Minimum (attach P 0) (xs ++ [2^(e+1)]) (e+1) := by
  have l := m.chart.length
  have d := m.toEngine.double
  refine ⟨d,(attach_iff m.valid (Nat.zero_le _)).mpr ⟨m.chart,?_,?_⟩,?_,?_,
    last_attach ..,?_,?_⟩
  · rw [m.top];exact pow_lt (Nat.lt_succ_self _)
  · rw [m.zero,m.top];exact jump_pow e
  · rw [read_attach (by omega : 0 < xs.length),m.zero]
  · rw [read_attach (by omega : 1 < xs.length),m.one]
  · intro ys h
    have z := (Nat.le_add_left ..).trans (d.lower.absolute h)
    obtain ⟨zs,y,rfl,a,_,_⟩ := attach_cases m.valid (Nat.zero_le _) h
    rw [last_attach] at z
    exact reverse_snoc z (fun _ => m.optimal zs a)
  intro k _ _
  exact ⟨_,m.valid,rfl,by simpa [List.dropLast_append_of_ne_nil] using m.optimal⟩

theorem Minimum.rounded (m : Minimum P xs e) (l : 2^k < e) (u : e ≤ 2^(k+1))
    (t : Admitted P ys) (h : last ys = 2^(2^(k+1))) :
    (xs.dropLast ++ [2^(2^(k+1))]).reverse ≤ ys.reverse := by
  rcases u.eq_or_lt with rfl|d
  · rw [←m.top,before m.chart]
    exact m.optimal _ t
  obtain ⟨Q,v,rfl,p⟩ := m.prior k l d
  obtain ⟨zs,y,rfl,a,_,_⟩ := attach_cases v (Nat.zero_le _) t
  rw [last_attach] at h
  exact reverse_snoc h.ge (fun _ => p _ a)

theorem Minimum.square (m : Minimum P xs e) (l : 2^k < e) (u : e ≤ 2^(k+1)) :
    Minimum (attach P 1) (xs.dropLast ++ [2^(2^(k+1))] ++ [2^(2^(k+2))]) (2^(k+2)) := by
  have s := m.toEngine.square l u
  have h := le_trans (show 1 ≤ 2 by decide) m.valid.base_len
  have a := raise_to m.chart (m.top.trans_le (pow_le u))
  have b := a.length
  refine ⟨s,(attach_iff m.valid h).mpr ⟨a,?_,?_⟩,?_,?_,last_attach ..,?_,?_⟩
  · rw [last_attach];exact tower_lt (k+1)
  · rw [read_prior m.chart h,m.one,last_attach];exact jump_tower (k+1)
  · rw [read_attach (by omega : 0 < (xs.dropLast ++ [2^(2^(k+1))]).length),
      read_prior m.chart (Nat.zero_le _),m.zero]
  · rw [read_attach (by omega : 1 < (xs.dropLast ++ [2^(2^(k+1))]).length),
      read_prior m.chart h,m.one]
  · intro ys t
    have z := (Nat.le_add_left ..).trans (s.lower.absolute t)
    obtain ⟨zs,y,rfl,v,r,q⟩ := attach_cases m.valid h t
    rw [last_attach] at z
    refine reverse_snoc z (fun eq => ?_)
    subst y
    exact m.rounded l u v (m.toEngine.square_eq l u v r q).2
  intro i p q
  have := exp_lt p
  have := exp_lt q
  omega

end LogicUnity.CrossRepo.RealizeTapePointwise.Binary

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.Minimum.double
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.Binary.Minimum.square
