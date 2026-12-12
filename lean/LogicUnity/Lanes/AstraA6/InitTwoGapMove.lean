import LogicUnity.Lanes.AstraA6.InitTwoGapStart

/-! Lift a safe one-row copy through both inserted bands. The row-copy
index, application, and all local completion witnesses are transported. -/
namespace LogicUnity.Lanes.AstraA6

open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open BlockAmplification

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem add_even_band {P : Pat} (ps : LocallyStable P) (s : Row) (a n : ℕ)
    (six : s.length=6) : LocallyStable (P++fixedStemRows s 4 a n) := by
  intro z hz hz'
  rcases List.mem_append.mp hz with h|h
  · exact local_append (ps _ h hz') _
  · rw [init_even_band _ _ _ six z h] at hz'
    contradiction

private theorem low_local (n : ℕ) : LocallyStable (twoGapLow++twoGapLowerBand n) :=
  add_even_band (by decide : ∀ r∈twoGapLow, suitable r.1=true → Local twoGapLow r) _ _ _ (by decide)

private theorem high_local (n : ℕ) :
    LocallyStable ((twoGapLow++twoGapMiddle)++twoGapUpperBand n) :=
  add_even_band (by decide : ∀ r∈(twoGapLow++twoGapMiddle), suitable r.1=true → Local (twoGapLow++twoGapMiddle) r)
    _ _ _ (by decide)

private theorem highFrame_split (n : ℕ) (B : Pat) :
    twoGapHighFrame n B=twoGapLow++(twoGapMiddle++twoGapUpperBand n++B.map (mapRow (sh 135 n))) := by
  simp only [twoGapHighFrame,GapCopy.frame,twoGapMid_length,twoGapUpperBand,fixedStemRows_length,
    show (134:ℕ)+1=135 from rfl,List.append_assoc]

theorem twoGapFrame_local (n : ℕ) (B : Pat)
    (hs : LocallyStable (twoGapLow++twoGapMiddle++B)) : LocallyStable (twoGapFrame n B) := by
  have H := certify_shift_append (U:=twoGapLow++twoGapMiddle) (D:=twoGapUpperBand n) (B:=B)
    rfl (high_local n) hs
  change LocallyStable (twoGapHighFrame n B) at H
  rw [highFrame_split] at H
  exact certify_shift_append rfl (low_local n) H

private theorem kind_of_case_M {p : Pat} (h : Raw.case p=.M) : Raw.kind p=.M := by
  unfold Raw.case at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · exact h

theorem twoGap_move (n : ℕ) {B : Pat} {t s : Row} {l a : ℕ}
    (len : l+2≤t.length) (pos : 0<a) (up : a≤(twoGapLow++twoGapMiddle++B).length)
    (lo : fromEnd t (l+2)=a) (hi : fromEnd t (l+1)=a+1)
    (right : 135≤fromEnd t 2) (offH : a+1≠135) (offL : a+1≠71)
    (lowH : a<135 → ∀ x∈((twoGapLow++twoGapMiddle++B).getD (a-1) ([],0)).1, x<135)
    (lowL : a<71 → ∀ x∈((twoGapLow++twoGapMiddle++B).getD (a-1) ([],0)).1, x<71)
    (app : ap ((twoGapLow++twoGapMiddle++B).getD (a-1) ([],0)).1 t l=some s)
    (old : Raw.kind (twoGapLow++twoGapMiddle++B++[(t,l)])=.M)
    (stable : LocallyStable (twoGapLow++twoGapMiddle++B++
       [(s,((twoGapLow++twoGapMiddle++B).getD (a-1) ([],0)).2)])) :
    Raw.case (twoGapFrame n (B++[(t,l)]))=.M ∧
      M (twoGapFrame n (B++[(t,l)]))=
        some (twoGapFrame n (B++[(s,((twoGapLow++twoGapMiddle++B).getD (a-1) ([],0)).2)])) := by
  let U := twoGapLow++twoGapMiddle
  let D := twoGapUpperBand n
  let h := sh 135 n
  let J := twoGapMiddle++D++B.map (mapRow h)
  let P := U++B
  let r := P.getD (a-1) ([],0)
  have hlen : 2≤U.length := by dsimp [U]; rw [twoGapMid_length]; decide
  have adj : fromEnd t (l+1)=fromEnd t (l+2)+1 := by rw [lo,hi]
  have ins := high_local n
  have lift := GapCopy.move (U:=U) (D:=D) (B:=B) hlen len pos up lo hi
    (by simpa only [U,twoGapMid_length] using right)
    (by simpa only [U,twoGapMid_length] using offH)
    (by simpa only [U,twoGapMid_length] using lowH)
    app old ins stable
  have kind := kind_of_case_M lift.1
  change Raw.kind (twoGapHighFrame n (B++[(t,l)]))=.M at kind
  rw [highFrame_split,List.map_append,List.map_singleton] at kind
  simp only [List.append_assoc] at kind
  have kind' : Raw.kind ((twoGapLow++J)++[(t.map h,l)])=.M := by
    simpa only [J,h,mapRow,List.append_assoc] using kind
  have transGet : (twoGapLow++J).getD (h a-1) ([],0)=mapRow h r := by
    rw [←show twoGapHighFrame n B=twoGapLow++J from highFrame_split n B]
    have G := GapCopy.frame_get (U:=U) (D:=D) (B:=B) pos
      (by simpa only [U,twoGapMid_length] using lowH)
    simpa only [twoGapHighFrame,U,D,twoGapMid_length,twoGapUpperBand,fixedStemRows_length,h,r,P] using G
  have len' : l+2≤(t.map h).length := by simpa using len
  have pos' : 0<h a := by dsimp [h,sh]; split <;> omega
  have up' : h a≤(twoGapLow++J).length := by
    change a≤P.length at up
    have L : (twoGapLow++J).length=P.length+n := by
      dsimp only [P,J,U,D,h]
      simp only [twoGapUpperBand,fixedStemRows_length,List.length_append,List.length_map]
      omega
    rw [L]
    dsimp [h,sh]
    split <;> omega
  have lo' : fromEnd (t.map h) (l+2)=h a := by
    rw [GapCopy.fromEnd_sh (by decide : 0<135),lo]
  have hi' : fromEnd (t.map h) (l+1)=h a+1 := by
    rw [GapCopy.fromEnd_sh (by decide : 0<135),hi]
    dsimp [h,sh]; split_ifs <;> omega
  have high' : twoGapLow.length+1≤fromEnd (t.map h) 2 := by
    rw [GapCopy.fromEnd_sh (by decide : 0<135),twoGapLow_length]
    unfold sh
    split <;> omega
  have off' : h a+1≠twoGapLow.length+1 := by
    rw [twoGapLow_length]
    dsimp [h,sh]
    split <;> omega
  have low' : h a<twoGapLow.length+1 →
      ∀ x∈((twoGapLow++J).getD (h a-1) ([],0)).1, x<twoGapLow.length+1 := by
    rw [twoGapLow_length,transGet]
    intro less x hx
    have ahead : a≤h a := by dsimp [h,sh]; split <;> omega
    have raw : a<71 := by omega
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have below := lowL raw y hy
    have E : h y=y := if_pos (by omega)
    omega
  have app' : ap ((twoGapLow++J).getD (h a-1) ([],0)).1 (t.map h) l=some (s.map h) := by
    rw [transGet]
    change ap (r.1.map h) (t.map h) l=some (s.map h)
    rw [GapCopy.ap_gap (by decide : 0<135) len (lo.symm ▸ pos) right adj (lo.symm ▸ offH),app]
    rfl
  have Sa := BlockAmplification.certify_shift_append (U:=U) (D:=D) (B:=B++[(s,r.2)]) rfl ins
    (by simpa only [←List.append_assoc] using stable)
  change LocallyStable (twoGapHighFrame n (B++[(s,r.2)])) at Sa
  rw [highFrame_split,List.map_append,List.map_singleton] at Sa
  have Sb : LocallyStable ((twoGapLow++J)++
      [(s.map h,((twoGapLow++J).getD (h a-1) ([],0)).2)]) := by
    rw [transGet]
    simpa only [J,h,mapRow,List.append_assoc] using Sa
  have W := GapCopy.move (U:=twoGapLow) (D:=twoGapLowerBand n) (B:=J) (by decide)
    len' pos' up' lo' hi' high' off' low' app' kind' (low_local n) Sb
  rw [transGet] at W
  simpa only [twoGapFrame,J,D,h,r,P,U,mapRow,List.map_append,List.map_singleton,List.append_assoc] using W

end LogicUnity.Lanes.AstraA6

#print axioms LogicUnity.Lanes.AstraA6.twoGap_move
