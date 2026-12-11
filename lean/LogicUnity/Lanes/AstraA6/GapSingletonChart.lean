import LogicUnity.Lanes.AstraA6.GapCopy

/-! Move certificates that can be transported through any finite
descending sequence of inserted bands. Safety at a lower gap
is preserved when a higher safe gap is inserted. -/
namespace LogicUnity.Lanes.AstraA6.GapCopy

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification

structure SingletonChart (P : Pat) (t s : Row × ℕ) where
  a : ℕ
  length_ok : t.2+2≤t.1.length
  positive : 0<a
  upper : a≤P.length
  first : fromEnd t.1 (t.2+2)=a
  last : fromEnd t.1 (t.2+1)=a+1
  application : ap (P.getD (a-1) ([],0)).1 t.1 t.2=some s.1
  step : s.2=(P.getD (a-1) ([],0)).2
  kind : Raw.kind (P++[t])=.M
  stable : LocallyStable (P++[s])

structure SingletonChart.Safe {P : Pat} {t s : Row × ℕ} (C : SingletonChart P t s) (cut : ℕ) : Prop where
  endHigh : cut≤fromEnd t.1 2
  noCross : C.a+1≠cut
  lowSource : C.a<cut → ∀ x∈(P.getD (C.a-1) ([],0)).1, x<cut

theorem SingletonChart.raw_move {P : Pat} {t s : Row × ℕ} (C : SingletonChart P t s)
    (p2 : 2≤P.length) :
    Raw.case (P++[t])=.M ∧ M (P++[t])=some (P++[s]) := by
  have cp := copied_one (P:=P) C.length_ok (by omega) C.positive C.upper C.first C.last C.application
  rw [←C.step] at cp
  have E : (t.1,t.2)=t := Prod.eta _
  have F : (s.1,s.2)=s := Prod.eta _
  rw [E,F] at cp
  have st := stable_of_local C.stable
  exact ⟨by rw [Raw.case,if_neg (by simp; omega),cp,if_neg (by simp),C.kind],
    M_of_triv cp (fun r hm hs=>by simpa only [List.append_nil] using st [] r hm hs)⟩

/-- Relocate the full one-row move certificate, including its local
completion witnesses. The new selected index is explicit. -/
def SingletonChart.insert {U D B : Pat} {t s : Row × ℕ}
    (C : SingletonChart (U++B) t s) (U2 : 2≤U.length)
    (H : C.Safe (U.length+1)) (ins : LocallyStable (U++D)) :
    SingletonChart (frame U D B) (mapRow (sh (U.length+1) D.length) t)
      (mapRow (sh (U.length+1) D.length) s) := by
  let h := U.length+1
  let f := sh h D.length
  have hp : 0<h := by dsimp [h]; omega
  have ro := frame_get (U:=U) (D:=D) (B:=B) C.positive H.lowSource
  have L := frame_length U D B
  have A : f (C.a+1)=f C.a+1 := by
    have off := H.noCross
    dsimp [f,h,sh]
    split_ifs <;> omega
  have S := certify_shift_append (U:=U) (D:=D) (B:=B++[s]) rfl ins
    (by simpa only [←List.append_assoc] using C.stable)
  change LocallyStable (frame U D (B++[s])) at S
  rw [frame_append,List.map_singleton] at S
  have K :
      Raw.kind (frame U D B++[mapRow f t])=.M := by
    rcases t with ⟨row,l⟩
    have old := C.kind
    rw [kind_concat (by rw [L]; simp; omega)]
    rw [kind_concat (by simp; omega)] at old
    have eq : (row.map f).take 3=[0,1,2] ↔ row.take 3=[0,1,2] :=
      first_three_sh h D.length (by dsimp [h]; omega) row
    simpa only [mapRow,List.length_map,eq] using old
  refine ⟨f C.a,?_,?_,?_,?_,?_,?_,?_,K,S⟩
  · simpa only [mapRow,List.length_map] using C.length_ok
  · have pos := C.positive
    dsimp [f,sh]; split <;> omega
  · rw [L]
    have up := C.upper
    dsimp [f,sh]; split <;> omega
  · change fromEnd (t.1.map f) (t.2+2)=f C.a
    rw [fromEnd_sh hp,C.first]
  · change fromEnd (t.1.map f) (t.2+1)=f C.a+1
    rw [fromEnd_sh hp,C.last]
    exact A
  · change ap ((frame U D B).getD (f C.a-1) ([],0)).1 (t.1.map f) t.2=some (s.1.map f)
    rw [ro]
    change ap (((U++B).getD (C.a-1) ([],0)).1.map f) (t.1.map f) t.2=some (s.1.map f)
    rw [ap_gap hp C.length_ok (C.first.symm ▸ C.positive) H.endHigh
      (by rw [C.first,C.last]) (C.first.symm ▸ H.noCross),C.application]
    rfl
  · change s.2=((frame U D B).getD (f C.a-1) ([],0)).2
    rw [ro]
    exact C.step

theorem SingletonChart.insert_address {U D B : Pat} {t s : Row × ℕ}
    (C : SingletonChart (U++B) t s) (U2 : 2≤U.length)
    (H : C.Safe (U.length+1)) (ins : LocallyStable (U++D)) :
    (C.insert U2 H ins).a=sh (U.length+1) D.length C.a := rfl

theorem SingletonChart.insert_safe_below {U D B : Pat} {t s : Row × ℕ}
    (C : SingletonChart (U++B) t s) (U2 : 2≤U.length)
    (H : C.Safe (U.length+1)) (ins : LocallyStable (U++D))
    {v : ℕ} (vlo : v≤U.length+1) (Hv : C.Safe v) :
    (C.insert U2 H ins).Safe v := by
  let h := U.length+1
  let f := sh h D.length
  have hp : 0<h := by dsimp [h]; omega
  have a := C.insert_address U2 H ins
  have R := frame_get (U:=U) (D:=D) (B:=B) C.positive H.lowSource
  constructor
  · change v≤fromEnd (t.1.map f) 2
    rw [fromEnd_sh hp]
    have lo := Hv.endHigh
    dsimp [f,sh]
    split <;> omega
  · rw [a]
    have bad := Hv.noCross
    change f C.a+1≠v
    dsimp [f,sh]
    split <;> omega
  · rw [a,R]
    intro less x hx
    have ahead : C.a≤sh h D.length C.a := by unfold sh; split <;> omega
    have lo := Hv.lowSource (ahead.trans_lt less)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have yv := lo y hy
    change sh h D.length y<v
    rw [sh,if_pos (by omega)]
    exact yv

def SingletonChart.rebase {P Q : Pat} {t s : Row × ℕ} (C : SingletonChart P t s)
    (e : P=Q) : SingletonChart Q t s :=
  e ▸ C

theorem SingletonChart.rebase_safe {P Q : Pat} {t s : Row × ℕ} (C : SingletonChart P t s)
    (e : P=Q) (h : ℕ) : (C.rebase e).Safe h ↔ C.Safe h := by
  cases e
  rfl

theorem locals_append_even {P D : Pat} (st : LocallyStable P)
    (even : ∀ z∈D, suitable z.1=false) : LocallyStable (P++D) := by
  intro z hz hs
  rcases List.mem_append.mp hz with h|h
  · exact local_append (st z h hs) _
  · rw [even z h] at hs
    contradiction

end LogicUnity.Lanes.AstraA6.GapCopy

#print axioms LogicUnity.Lanes.AstraA6.GapCopy.SingletonChart.insert_safe_below
