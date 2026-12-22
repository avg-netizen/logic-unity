import LogicUnity.CrossRepo.RealizeCompletionLabels

/-!
# Shortening rows whose sources are the first three or four addresses

Drop the stride from the front and use stride one on the targets.
This leaves the predecessor pointers intact. An active row never
changes, and neither do the requests at any active row.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion.OrbitRows

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge
open AppDyadicCritical (Leveled)
open RawBLPWellFormed RawOrderedCopy RealizeQiTrace RealizeTapeRecognition
open RealizeTapePointwise (read_pos read_lt)
open RoadmapFront (MinimalChart front exact_front)

variable {P : Pat} {r : Row × ℕ} {i j k n : ℕ} {xs ys : List ℕ} {H : Leveled}

def shorten (r : Row × ℕ) : Row × ℕ :=
  let n := r.1.length-r.2
  if 1 < r.2 ∧ (n = 3 ∨ n = 4) ∧ r.1.take n = List.range n then
    (r.1.drop r.2,1)
  else r

def reduce (P : Pat) : Pat := P.map shorten

@[simp] theorem length_reduce : (reduce P).length = P.length := List.length_map _

theorem tail_eq (l : 3 ≤ r.1.length-r.2) (a : 1 ≤ j) (b : j ≤ 3) :
    fromEnd (r.1.drop r.2) j = fromEnd r.1 j := by
  rw [fromEnd,fromEnd,List.getD_eq_getElem _ _ (by rw [List.length_drop];omega),
    List.getD_eq_getElem _ _ (by omega),List.getElem_drop]
  congr 1
  rw [List.length_drop]
  omega

theorem third (r : Row × ℕ) : fromEnd (shorten r).1 3 = fromEnd r.1 3 := by
  unfold shorten
  dsimp only
  split
  · next h => exact tail_eq (by omega) (by decide) le_rfl
  · rfl

theorem at_row (a : RowAt i r) : RowAt i (shorten r) := by
  unfold shorten
  dsimp only
  split
  · next h =>
    have l : 3 ≤ r.1.length - r.2 := by omega
    refine ⟨a.increasing.drop,by simpa using l,
      (tail_eq l (by decide) (by decide)).trans a.own,
      (tail_eq l (by decide) (by decide)).trans a.next,?_⟩
    change StepAllowed (r.1.drop r.2).length 1
    rw [List.length_drop]
    rcases h.2.1 with e|e <;> rw [e] <;> simp [StepAllowed]
  · exact a

theorem valid (v : Valid P) : Valid (reduce P) := by
  have e : base.map shorten = base := by decide
  refine ⟨e ▸ v.starts.map shorten,fun i t => ?_⟩
  simp only [reduce,List.getElem_map]
  exact at_row (v.rows _ _)

theorem prev (P : Pat) (i : ℕ) : predecessor (reduce P) i = predecessor P i := by
  unfold predecessor reduce
  rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_map]
  cases P[i-1]? with
  | none => rfl
  | some r => exact third r

theorem chain (P : Pat) (lo fuel x : ℕ) :
    chainXs (reduce P) lo fuel x = chainXs P lo fuel x := by
  induction fuel generalizing x with
  | zero => rfl
  | succ fuel ih =>
    rw [chainXs,chainXs]
    split
    · change x :: chainXs (reduce P) lo fuel (predecessor (reduce P) x) =
        x :: chainXs P lo fuel (predecessor P x)
      rw [prev,ih]
    · rfl

theorem before_eq (t : r.1.take n = List.range n) (b : n ≤ r.1.length)
    (l : j < n) : r.1.getD j 0 = j := by
  have e := congrArg (fun z : List ℕ => z.getD j 0) t
  simp only [List.getD_eq_getElem _ _ (show j < (r.1.take n).length by simp [b,l]),
    List.getD_eq_getElem _ _ (show j < (List.range n).length by simpa using l),
    List.getElem_take,List.getElem_range] at e
  rwa [List.getD_eq_getElem _ _ (by omega)]

theorem active_eq (s : Step P k) : shorten (P[k]'s.fit) = P[k]'s.fit := by
  let r := P[k]'s.fit
  have z := suitable_size (s.valid.rows k s.fit) s.suit
  change r.1.length = 2*r.2+1 ∧ 2 ≤ r.2 at z
  change shorten r = r
  unfold shorten
  dsimp only
  split
  · next h =>
    obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_pos
      (Nat.pos_of_ne_zero s.nz))
    obtain ⟨a,b⟩ := s.gap.2 _ m
    change r.1.getD (r.2-1) 0 < x at a
    change x < r.1.getD r.2 0 at b
    rw [before_eq h.2.2 (Nat.sub_le ..) (j:=r.2-1) (by omega)] at a
    rw [before_eq h.2.2 (Nat.sub_le ..) (j:=r.2) (by omega)] at b
    omega
  · rfl

theorem keep_of_suitable (a : suitable (shorten r).1 = true) : shorten r = r := by
  unfold shorten at a ⊢
  dsimp only at a ⊢
  split
  · next h =>
    rw [if_pos h] at a
    simp only [suitable,List.length_drop] at a
    rcases h.2.1 with l|l <;> rw [l] at a <;> contradiction
  · rfl

theorem row_same (t : k < P.length) (e : shorten P[k] = P[k]) :
    (reduce P)[k]'(by simpa using t) = P[k] := by
  simp only [reduce,List.getElem_map,e]

theorem request_same (t : k < P.length) (e : shorten P[k] = P[k]) :
    requests (reduce P) k = requests P k := by
  rw [requests,requests,List.getD_eq_getElem _ _ (by simpa using t : k < (reduce P).length),
    List.getD_eq_getElem _ _ t,row_same t e]
  simp only [inserted,chain]

theorem step (v : Valid P) : Step (reduce P) k ↔ Step P k := by
  constructor
  · intro s
    have t : k < P.length := by simpa using s.fit
    have u := s.suit
    simp only [reduce,List.getElem_map] at u
    have e := keep_of_suitable u
    exact ⟨v,t,by rw [e] at u;exact u,by rw [←request_same t e];exact s.active⟩
  · intro s
    refine ⟨valid v,by simpa using s.fit,?_,?_⟩
    · rw [row_same s.fit (active_eq s)];exact s.suit
    · rw [request_same s.fit (active_eq s)];exact s.active

theorem ask_same (s : Step P k) : ask (reduce P) k = ask P k := by
  rw [ask,request_same s.fit (active_eq s)];rfl

end LogicUnity.CrossRepo.RealizeCompletion.OrbitRows

#print axioms LogicUnity.CrossRepo.RealizeCompletion.OrbitRows.valid
#print axioms LogicUnity.CrossRepo.RealizeCompletion.OrbitRows.step
#print axioms LogicUnity.CrossRepo.RealizeCompletion.OrbitRows.ask_same
