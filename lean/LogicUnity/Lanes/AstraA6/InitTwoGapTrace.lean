import LogicUnity.Lanes.AstraA6.InitTwoGapMove

/-! The 32 raw steps between the second completion and the next
multirow selection across the old owner span. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification

set_option maxRecDepth 100000
set_option maxHeartbeats 50000000

def twoGapTerms : List (Row × ℕ) := [
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 193, 130),
  (List.range' 133 65++List.range' 199 65, 65),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 51++List.range' 199 65, 65),
  ([255, 256, 257, 261, 262, 263], 3),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 57++List.range' 133 122++[261, 262, 263], 125),
  (List.range' 133 59++List.range' 199 56++[261, 262, 263], 59),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 45++List.range' 199 56++[261, 262, 263], 59),
  ([249, 250, 251, 261, 262, 263], 3),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 51++List.range' 133 116++[261, 262, 263], 119),
  (List.range' 133 53++List.range' 199 50++[261, 262, 263], 53),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 39++List.range' 199 50++[261, 262, 263], 53),
  ([241, 242, 243, 261, 262, 263], 3),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 43++List.range' 133 108++[261, 262, 263], 111),
  (List.range' 133 45++List.range' 199 42++[261, 262, 263], 45),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 31++List.range' 199 42++[261, 262, 263], 45),
  ([231, 232, 233, 261, 262, 263], 3),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 33++List.range' 133 98++[261, 262, 263], 101),
  (List.range' 133 35++List.range' 199 32++[261, 262, 263], 35),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 21++List.range' 199 32++[261, 262, 263], 35),
  ([219, 220, 221, 261, 262, 263], 3),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 21++List.range' 133 86++[261, 262, 263], 89),
  (List.range' 133 23++List.range' 199 20++[261, 262, 263], 23),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 9++List.range' 199 20++[261, 262, 263], 23),
  ([207, 208, 209, 261, 262, 263], 3),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++List.range' 71 9++List.range' 133 74++[261, 262, 263], 77),
  (List.range' 133 11++List.range' 199 8++[261, 262, 263], 11),
  ([0, 1, 2, 3]++List.range' 5 7++List.range' 199 8++[261, 262, 263], 11),
  ([202, 203, 204, 261, 262, 263], 3),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++[71, 72, 73, 74]++List.range' 133 69++[261, 262, 263], 72),
  (List.range' 133 6++[199, 200, 201, 261, 262, 263], 6),
  ([0, 1, 2, 3, 5, 6, 199, 200, 201, 261, 262, 263], 6),
  ([199, 200, 201, 261, 262, 263], 3),
  ([0, 1, 2, 3]++List.range' 5 10++List.range' 16 54++[71]++List.range' 133 66++[261, 262, 263], 69)]

def twoGapTerm (i : ℕ) : Row × ℕ := twoGapTerms.getD i ([],0)

def twoGapBody : Pat := twoGapRefUpper.dropLast

def twoGapState (n i : ℕ) : Pat :=
  twoGapFrame n (twoGapBody++[twoGapTerm i])

private theorem old_term_split : twoGapRefUpper=twoGapBody++[twoGapTerm 0] := by decide

theorem init_two_gap_trace_start (n : ℕ) : initSecondState n=twoGapState n 0 := by
  rw [init_second_two_gap,old_term_split,twoGapState]

private def twoGapCert (i : ℕ) : Prop :=
  let P := twoGapLow++twoGapMiddle++twoGapBody
  let t := twoGapTerm i
  let s := twoGapTerm (i+1)
  let a := fromEnd t.1 (t.2+2)
  let r := P.getD (a-1) ([],0)
  t.2+2≤t.1.length ∧ 0<a ∧ a≤P.length ∧
  fromEnd t.1 (t.2+1)=a+1 ∧ 135≤fromEnd t.1 2 ∧ a+1≠135 ∧ a+1≠71 ∧
  (a<135 → ∀ x∈r.1, x<135) ∧ (a<71 → ∀ x∈r.1, x<71) ∧
  ap r.1 t.1 t.2=some s.1 ∧ s.2=r.2 ∧ Raw.kind (P++[t])=.M ∧
  (∀ z∈P++[s], suitable z.1=true → Local (P++[s]) z)

private instance (i : ℕ) : Decidable (twoGapCert i) := by unfold twoGapCert; infer_instance

private theorem checked_two_gap_cert : ∀ i : Fin 32, twoGapCert i.val := by decide

theorem init_two_gap_step (n i : ℕ) (hi : i < 32) :
    Raw.case (twoGapState n i)=.M ∧ M (twoGapState n i)=some (twoGapState n (i+1)) := by
  have C := checked_two_gap_cert ⟨i,hi⟩
  unfold twoGapCert at C
  dsimp only at C
  obtain ⟨len,pos,up,adj,high,noH,noL,lowH,lowL,app,step,old,stable⟩ := C
  have W := twoGap_move n (B:=twoGapBody)
    (t:=(twoGapTerm i).1) (s:=(twoGapTerm (i+1)).1) (l:=(twoGapTerm i).2)
    len pos up rfl adj high noH noL lowH lowL app old
    (by simpa only [LocallyStable,←step,Prod.eta] using stable)
  simpa only [twoGapState,←step,Prod.eta] using W

theorem init_two_gap_moves (n i r : ℕ) (b : i+r≤32) :
    moves r (twoGapState n i)=some (twoGapState n (i+r)) := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    have step := init_two_gap_step n i (by omega)
    have next := ih (i+1) (by omega)
    have e : i+1+r=i+(r+1) := by omega
    simp only [moves,step.1,if_true,step.2,Option.bind_some,next,e]

theorem init_positive_child_moves_eighty (m : ℕ) :
    moves 80 (firstInitPrefix++initChildRows (m+1))=some (twoGapState (2^(m+1)-2) 32) := by
  have first := init_positive_child_moves_fortyeight m
  rw [init_two_gap_trace_start] at first
  exact moves_append_checked first (init_two_gap_moves _ 0 32 (by decide))

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.init_positive_child_moves_eighty
