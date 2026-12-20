import LogicUnity.CrossRepo.RealizeTapePointwiseExtension

/-!
# Testing global pointwise leastness of unlabelled tapes

Minimize each coordinate over the local conditions on the prefix
through that coordinate. A successful cap suffices for all the
minimizations, even against charts above it. If the resulting list
passes the original test, it is pointwise least unconditionally.

Under totality of the critical action this test is also necessary.
All the coordinate minima occur on actual full charts. They may
be witnessed by different charts, and the theorem identifies a
failure with a pair admitting no common lower chart.
-/

namespace LogicUnity.CrossRepo.RealizeTapePointwise

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge RawBLPWellFormed
open RealizeTapeRecognition RealizeTapeMinimum RealizeAdmittedChart OmegaLinedSeeds
open AppDyadicCritical (Leveled)

variable {P : Pat} {xs ys : List ℕ} {n m i j : ℕ}

def localCheck (P : Pat) (xs : List ℕ) : Bool :=
  patternSyntax P && decide (xs.length ≤ P.length+2) && decide (xs.Pairwise (· < ·)) &&
    P.all (fun r => decide (pins xs r.1 = []) || (RealizeRowSolver.witness (pins xs r.1) r.2).isSome)

theorem localCheck_iff (P : Pat) (xs : List ℕ) : localCheck P xs = true ↔ Project P xs := by
  simp only [localCheck,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.all_eq_true,
    ← valid_iff_syntax]
  exact ⟨fun h => ⟨h.1.1.1,h.1.1.2,h.1.2,h.2⟩,
    fun h => ⟨⟨⟨h.valid,h.length⟩,h.sorted⟩,h.rows⟩⟩

def parts (P : Pat) (n i : ℕ) : List (List ℕ) :=
  (List.sublistsLen (i+1) (List.range (n+1))).filter (localCheck P)

def best (P : Pat) (n i : ℕ) : List ℕ :=
  if h : parts P n i ≠ [] then (parts P n i).minOn (fun xs => read xs i) h else []

def low (P : Pat) (n i : ℕ) : ℕ := read (best P n i) i

def envelope (P : Pat) (n : ℕ) : List ℕ := (List.range (P.length+2)).map (low P n)

/-- Only the finite cap and tape occur in the test. -/
def simultaneous (P : Pat) (n : ℕ) : Bool := check P (envelope P n)

theorem read_pos (h : i < xs.length) : read xs i = xs[i] := List.getD_eq_getElem _ _ _

theorem read_prefix (s : xs <+: ys) (h : i < xs.length) : read xs i = read ys i := by
  rw [read_pos h,read_pos (h.trans_le s.length_le)]
  exact s.getElem h

theorem read_lt (s : xs.Pairwise (· < ·)) (lt : i < j) (b : j < xs.length) :
    read xs i < read xs j := by
  rw [read_pos (lt.trans b),read_pos b]
  exact List.pairwise_iff_getElem.mp s _ _ _ _ lt

theorem pointwise_iff (l : xs.length = ys.length) :
    List.Forall₂ (· ≤ ·) xs ys ↔ ∀ i, i < xs.length → read xs i ≤ read ys i := by
  rw [List.forall₂_iff_get]
  constructor
  · intro h i b
    have c := b.trans_eq l
    rw [read_pos b,read_pos c]
    exact h.2 i b c
  · refine fun h => ⟨l,fun i b c => ?_⟩
    have d := h i b
    rw [read_pos b,read_pos c] at d
    exact d

theorem in_parts : xs ∈ parts P n i ↔ Project P xs ∧ xs.length = i+1 ∧ read xs i ≤ n := by
  rw [parts,List.mem_filter,List.mem_sublistsLen,localCheck_iff]
  constructor
  · rintro ⟨⟨s,l⟩,a⟩
    refine ⟨a,l,?_⟩
    rw [read_pos (by omega : i < xs.length)]
    exact Nat.le_of_lt_succ (List.mem_range.mp (s.subset (List.getElem_mem _)))
  · rintro ⟨a,l,u⟩
    have s : xs ⊆ List.range (n+1) := by
      intro x h
      obtain ⟨j,b,rfl⟩ := List.mem_iff_getElem.mp h
      rw [List.mem_range,←read_pos b]
      rcases lt_or_eq_of_le (show j ≤ i by omega) with t|rfl
      · exact Nat.lt_succ_of_le ((read_lt a.sorted t (by omega)).le.trans u)
      · exact Nat.lt_succ_of_le u
    exact ⟨⟨List.sublist_of_subperm_of_pairwise (a.sorted.nodup.subperm s) a.sorted
      List.pairwise_lt_range,l⟩,a⟩

theorem take_read (u : i < xs.length) : read (xs.take (i+1)) i = read xs i :=
  read_prefix (List.take_prefix _ _) (by rw [List.length_take_of_le u];omega)

theorem parts_at (p : Project P xs) (a : i < xs.length) (b : read xs i ≤ n) :
    xs.take (i+1) ∈ parts P n i :=
  in_parts.mpr ⟨p.restrict (List.take_prefix _ _),List.length_take_of_le a,(take_read a).trans_le b⟩

theorem populated (e : pool P n ≠ []) (u : i < P.length+2) : parts P n i ≠ [] := by
  obtain ⟨a,b⟩ := selected e
  have l := u.trans_eq a.length.symm
  have d : read (select P n e) i ≤ n := by
    rw [read_pos l]
    exact (le_last a (List.getElem_mem _)).trans b
  exact List.ne_nil_of_mem (parts_at ((finished a.length).mpr a) l d)

theorem best_at (e : pool P n ≠ []) (u : i < P.length+2) :
    Project P (best P n i) ∧ (best P n i).length = i+1 ∧ low P n i ≤ n := by
  apply in_parts.mp
  rw [best,dif_pos (populated e u)]
  exact List.minOn_mem

theorem lower (e : pool P n ≠ []) (p : Project P xs) (a : i < xs.length) :
    low P n i ≤ read xs i := by
  have u := a.trans_le p.length
  rcases le_total n (read xs i) with b|b
  · exact (best_at e u).2.2.trans b
  rw [low,best,dif_pos (populated e u),← take_read a]
  exact List.apply_minOn_le_of_mem (f:=fun ys => read ys i) (parts_at p a b)

theorem low_strict (e : pool P n ≠ []) (lt : i < j) (b : j < P.length+2) :
    low P n i < low P n j := by
  obtain ⟨p,l,_⟩ := best_at e b
  exact (lower e p (by omega : i < (best P n j).length)).trans_lt
    (read_lt p.sorted lt (by omega))

theorem low_independent (e : pool P n ≠ []) (f : pool P m ≠ []) (u : i < P.length+2) :
    low P n i = low P m i := by
  obtain ⟨p,l,_⟩ := best_at e u
  obtain ⟨q,k,_⟩ := best_at f u
  exact le_antisymm (lower e q (by omega)) (lower f p (by omega))

@[simp] theorem envelope_length (P : Pat) (n : ℕ) :
    (envelope P n).length = P.length+2 := by simp [envelope]

theorem read_envelope (u : i < P.length+2) : read (envelope P n) i = low P n i := by
  rw [read_pos (by simpa only [envelope_length] using u : i < (envelope P n).length)]
  simp only [envelope,List.getElem_map,List.getElem_range]

theorem envelope_sorted (e : pool P n ≠ []) : (envelope P n).Pairwise (· < ·) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j a b l
  rw [←read_pos a,←read_pos b]
  rw [envelope_length] at a b
  rw [read_envelope a,read_envelope b]
  exact low_strict e l b

theorem envelope_independent (e : pool P n ≠ []) (f : pool P m ≠ []) :
    envelope P n = envelope P m :=
  List.map_congr_left (fun _ a => low_independent e f (List.mem_range.mp a))

theorem floor (e : pool P n ≠ []) (a : Admitted P xs) :
    List.Forall₂ (· ≤ ·) (envelope P n) xs := by
  rw [pointwise_iff ((envelope_length P n).trans a.length.symm),envelope_length]
  exact fun i u => (read_envelope u).trans_le (lower e ((finished a.length).mpr a)
    (u.trans_eq a.length.symm))

theorem exact_top (e : pool P n ≠ []) : low P n (P.length+1) = last (select P n e) := by
  obtain ⟨p,l,_⟩ := best_at e (Nat.lt_succ_self (P.length+1))
  have b := (finished l).mp p
  have a := (selected e).1
  rw [←read_last a]
  refine le_antisymm (lower e ((finished a.length).mpr a) (by rw [a.length];omega)) ?_
  rw [low,read_last b,read_last a]
  exact last_le a b (global e b)

def Least (P : Pat) (xs : List ℕ) : Prop :=
  Admitted P xs ∧ ∀ ys, Admitted P ys → List.Forall₂ (· ≤ ·) xs ys

theorem success (e : pool P n ≠ []) (s : simultaneous P n = true) :
    Least P (envelope P n) ∧ select P n e = envelope P n := by
  have a := (check_iff _ _).mp s
  exact ⟨⟨a,fun _ => floor e⟩,(pointwise_minimal e a (floor e (selected e).1)).symm⟩

variable (H : Leveled)

include H in
theorem attained (e : pool P n ≠ []) (u : i < P.length+2) :
    ∃ xs, Admitted P xs ∧ read xs i = low P n i := by
  obtain ⟨p,l,_⟩ := best_at e u
  obtain ⟨xs,a,s⟩ := p.extend H
  exact ⟨xs,a,(read_prefix s (by omega : i < (best P n i).length)).symm⟩

include H in
theorem minimum_at (e : pool P n ≠ []) (u : i < P.length+2) :
    IsLeast {k | ∃ xs, Admitted P xs ∧ read xs i = k} (low P n i) := by
  refine ⟨attained H e u,?_⟩
  rintro _ ⟨xs,a,rfl⟩
  exact lower e ((finished a.length).mpr a) (u.trans_eq a.length.symm)

include H in
theorem least_eq (e : pool P n ≠ []) (l : Least P xs) : xs = envelope P n := by
  apply List.ext_getElem (l.1.length.trans (envelope_length P n).symm)
  intro i b g
  rw [←read_pos b,←read_pos g]
  have u := b.trans_eq l.1.length
  rw [read_envelope u]
  obtain ⟨ys,a,t⟩ := attained H e u
  exact le_antisymm (((pointwise_iff (l.1.length.trans a.length.symm)).mp (l.2 _ a) _ b).trans_eq t)
    (lower e ((finished l.1.length).mpr l.1) b)

include H in
theorem simultaneous_iff (e : pool P n ≠ []) :
    simultaneous P n = true ↔ ∃ xs, Least P xs := by
  refine ⟨fun s => ⟨_,(success e s).1⟩,?_⟩
  rintro ⟨xs,l⟩
  exact (check_iff _ _).mpr ((least_eq H e l) ▸ l.1)

include H in
theorem select_iff (e : pool P n ≠ []) :
    Least P (select P n e) ↔ simultaneous P n = true :=
  ⟨fun l => (simultaneous_iff H e).mpr ⟨_,l⟩,fun s => (success e s).2.symm ▸ (success e s).1⟩

include H in
theorem failure (e : pool P n ≠ []) (s : simultaneous P n = false) :
    ∃ ys, Admitted P ys ∧ ¬ ∃ zs, Admitted P zs ∧
      List.Forall₂ (· ≤ ·) zs (select P n e) ∧ List.Forall₂ (· ≤ ·) zs ys := by
  by_contra! h
  have l : Least P (select P n e) := by
    refine ⟨(selected e).1,fun ys a => ?_⟩
    obtain ⟨zs,b,p,q⟩ := h ys a
    rw [pointwise_minimal e b p] at q
    exact q
  exact Bool.noConfusion (s.symm.trans ((select_iff H e).mp l))

include H in
theorem solve_iff {ws : List LTerm} (h : solve H P = some (xs,ws)) :
    Least P xs ↔ simultaneous P (cap H P) = true := by
  rw [solve] at h
  split at h
  · rename_i v
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact select_iff H (exists_pool H (valid_iff_syntax.mpr v))
  · contradiction

end LogicUnity.CrossRepo.RealizeTapePointwise

#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.floor
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.success
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.minimum_at
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.simultaneous_iff
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.failure
#print axioms LogicUnity.CrossRepo.RealizeTapePointwise.solve_iff

