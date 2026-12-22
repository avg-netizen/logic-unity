import LogicUnity.CrossRepo.JointPinsFullCriticalDeck

/-!
# Recovering an odd row and every reply from the final completed row

No agreement of the intermediate row labels is required. The final
label alone recovers a witness for the old row and the inserted list.
-/

namespace LogicUnity.CrossRepo.RealizeCompletion

open LogicUnity.TrackA LogicUnity.TrackA.Raw LaverFBridge AppDyadicCritical AppRibbonCopy
open RawBLPWellFormed RawOrderedCopy RawCallOrder AppMixedSuffix ReflectionCompletion
open AppSemanticCompletion RealizeQiSource RealizeQiTrace RealizeLaverLists
open RealizeQiComparison RealizeQiUniversality RealizeAbstractTables
open RealizeTapeRecognition RealizeTapeMinimum RealizeQiLeast
open JointPinsRoom.Full.Critical (deck extend read_load loaded extend_strict)


variable {P : Pat} {k : ℕ} {xs ys zs : List ℕ} {H : Leveled}

variable {α : Type*} [LinearOrder α] [WellFoundedLT α] {E : EmbeddingAlgebra α}

theorem odd_delete {w : E.A} {A B T Y : List α} {z : α}
    (a : 0 < A.length) (b : B.length = A.length) (t : Y.length = T.length)
    (h : RowActs E w ((A++T)++(B++Y)++[z]) (A.length+T.length)) :
    RowActs E w (A++B++[z]) A.length ∧ T.map (E.act w) = Y := by
  let L := A++T
  let R := B++Y
  have p : 0 < L.length := by simp [L]; omega
  have q : R.length = L.length := by simp [R,L,b,t]
  have e : RowActs E w (L++(R++[z])) L.length := by
    simpa only [L,R,List.append_assoc,List.length_append] using h
  have len : (L++(R++[z])).length = 2*L.length+1 := by simp [q]; omega
  have hh := image_head e len p
  rw [List.take_left,List.drop_left,List.dropLast_concat] at hh
  change (A++T).map (E.act w) = B++Y at hh
  rw [List.map_append] at hh
  obtain ⟨ab,ty⟩ := List.append_inj hh (by simp [b])
  have cr : E.crit w = A[0] := by
    have c := e.1.2
    rw [List.getElem_append_left p] at c
    simpa only [L,List.getElem_append_left a] using c
  have last : z = E.act w (E.act w A[0]) := by
    have d := image_last e len p
    rw [List.getElem_append_right (by omega : L.length ≤ 2*L.length),
      List.getElem_append_right (by omega : R.length ≤ 2*L.length-L.length),
      List.getElem_append_left p] at d
    simp only [show 2*L.length-L.length-R.length=0 by omega,List.getElem_cons_zero] at d
    simpa only [L,List.getElem_append_left a] using d
  refine ⟨?_,ty⟩
  rw [←ab,last]
  exact odd_rowActs A a cr

def finalRow (r : Row × ℕ) (i : ℕ) (T : Row) : Row × ℕ :=
  (completedCore r T ++ List.range' (i+1) (T.length+1),r.2+T.length)

def answers (i u : ℕ) (ψ : ℕ → α) := (List.range' (i+1) u).map ψ

theorem old_shape {i : ℕ} {r : Row × ℕ} (row : RowAt i r) (s : suitable r.1 = true) :
    r.1.take r.2 ++ (r.1.drop r.2).dropLast ++ [i+1] = r.1 := by
  have len := (suitable_size row s).1
  have nz : r.1.drop r.2 ≠ [] := by
    intro h
    have u := congrArg List.length h
    simp only [List.length_drop,List.length_nil] at u
    omega
  have d := List.dropLast_append_getLast nz
  rw [List.getLast_drop,List.getLast_eq_getElem] at d
  have ne := row.next
  unfold fromEnd at ne
  rw [List.getD_eq_getElem _ _ (by omega)] at ne
  rw [List.append_assoc,←ne,d,List.take_append_drop]

theorem recover {i : ℕ} {r : Row × ℕ} {T : Row} (row : RowAt i r)
    (s : suitable r.1 = true) (o : Increasing T)
    (g : ∀ x ∈ T, gapLo r < x ∧ x < gapHi r)
    {ψ : ℕ → α} {w : E.A}
    (h : RowActs E w ((finalRow r i T).1.map ψ) (finalRow r i T).2) :
    let θ := ψ ∘ bump i T.length
    RowActs E w (r.1.map θ) r.2 ∧ (T.map θ).map (E.act w) = answers i T.length ψ := by
  let θ := ψ ∘ bump i T.length
  let A := (r.1.take r.2).map θ
  let B := (r.1.drop r.2).dropLast.map θ
  have eq : (completedCore r T).map ψ = (completedCore r T).map θ := by
    apply List.map_congr_left
    intro x hx
    have l := (core_order row s o g).2.1 x hx
    simp only [θ,Function.comp_apply,bump,if_neg (not_lt.mpr l)]
  obtain ⟨sz,pos⟩ := suitable_size row s
  have la : A.length = r.2 := by simp [A,sz];omega
  have lb : B.length = A.length := by simp [B,la,sz];omega
  have ly : (answers i T.length ψ).length = (T.map θ).length := by simp [answers]
  have new : (finalRow r i T).1.map ψ =
      (A++T.map θ)++(B++answers i T.length ψ)++[θ (i+1)] := by
    change (completedCore r T ++ List.range' (i+1) (T.length+1)).map ψ = _
    rw [List.map_append,eq,List.range'_concat]
    have e : θ (i+1) = ψ (i+1+T.length) := by simp [θ,bump]
    simp only [completedCore,List.map_append,List.map_cons,List.map_nil,one_mul,e,
      A,B,answers,List.append_assoc]
  have old : A++B++[θ (i+1)] = r.1.map θ := by
    simpa only [List.map_append,List.map_cons,List.map_nil,A,B] using
      congrArg (List.map θ) (old_shape row s)
  rw [new] at h
  have step : (finalRow r i T).2 = A.length+(T.map θ).length := by simp [finalRow,la]
  rw [step] at h
  obtain ⟨d,f⟩ := odd_delete (by omega) lb ly h
  rw [old,la] at d
  exact ⟨d,f⟩

end LogicUnity.CrossRepo.RealizeCompletion

#print axioms LogicUnity.CrossRepo.RealizeCompletion.odd_delete
#print axioms LogicUnity.CrossRepo.RealizeCompletion.recover
