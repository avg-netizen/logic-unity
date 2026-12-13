import LogicUnity.Lanes.AstraA8.HistoryInsertedSpan
import LogicUnity.Lanes.AstraA8.HistorySparseSlice

/-! A read straddling the inserted band sees three literal
pieces: the old tail, the entire inserted band and the new
prefix. The copied suffix adds the band a second time. -/
namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {H I V : Pat} {r : R}

theorem straddling_span_parts (baseH : 2≤H.length)
    (pos : 0<cutLo r) (lo : cutLo r≤H.length) (hi : H.length<cutHi r) :
    let K := H++I
    let f := insertShift H K
    let Old := H.drop (cutLo r-1)
    let New := V.take (cutHi r-(H.length+1))
    spanRows (H++V) r=Old++New ∧
      spanRows (K++V.map (mapRow f)) (mapRow f r)=Old++I++New.map (mapRow f) := by
  intro K f Old New
  have F := inserted_ren (List.prefix_append H I) baseH
  have e1 : cutLo (mapRow f r)=cutLo r :=
    (F.last _ _).trans (if_pos (Nat.lt_succ_of_le lo))
  have e2 : cutHi (mapRow f r)=cutHi r+I.length := by
    change fromEnd (r.1.map f) (r.2+1)=_
    rw [F.last]
    change (if cutHi r<H.length+1 then cutHi r else cutHi r+((H++I).length-H.length))=_
    rw [if_neg (by omega),List.length_append,Nat.add_sub_cancel_left]
  have g1 : (cutHi r-cutLo r)-Old.length=cutHi r-(H.length+1) := by
    unfold Old
    rw [List.length_drop]
    omega
  have g2 : (cutHi r+I.length-cutLo r)-Old.length-I.length=cutHi r-(H.length+1) := by
    unfold Old
    rw [List.length_drop]
    omega
  have oldFit : Old.length≤cutHi r-cutLo r := by
    unfold Old
    rw [List.length_drop]
    omega
  have midFit : I.length≤cutHi r+I.length-cutLo r-Old.length := by omega
  constructor
  · unfold spanRows
    rw [List.drop_append_of_le_length (by omega),List.take_append]
    change Old.take (cutHi r-cutLo r)++V.take ((cutHi r-cutLo r)-Old.length)=_
    rw [List.take_of_length_le oldFit,g1]
  unfold spanRows K
  rw [e1,e2,List.append_assoc,List.drop_append_of_le_length (by omega),List.take_append]
  change Old.take (cutHi r+I.length-cutLo r)++
    (I++V.map (mapRow f)).take (cutHi r+I.length-cutLo r-Old.length)=_
  rw [List.take_of_length_le (by omega : Old.length≤cutHi r+I.length-cutLo r),
    List.take_append,List.take_of_length_le midFit,g2,List.map_take,List.append_assoc]

def insertAgain (H K : Pat) (p x : ℕ) : ℕ :=
  if x<p then insertShift H K x else insertShift H K x+(K.length-H.length)

/-- For rows ahead of the inserted band the coordinate
used by the read has not shifted. This includes the old
tail's last successor marker at the insertion point. -/
theorem act_on_unshifted_donor {i x : ℕ} {K : Pat} (pre : H<+:K)
    (hlen : 2≤H.length) (row : RowAt i r)
    (recv : RowAt (i+(K.length-H.length)) (mapRow (insertShift H K) r))
    (afterOwner : H.length < i) (lower : cutLo r≤H.length) (fit : Dom r x) :
    act (mapRow (insertShift H K) r) x=insertShift H K (act r x) := by
  have F := inserted_ren pre hlen
  have eq : readPlace r (insertShift H K) x=x := by
    unfold readPlace
    split
    · exact if_pos (by omega)
    have keep : insertShift H K (cutLo r)=cutLo r := if_pos (by omega)
    rw [keep]
    omega
  exact (congrArg (act (mapRow (insertShift H K) r)) eq.symm).trans
    (F.act_readPlace row recv afterOwner (by simp) (by simp) fit)

/-- A later donor uses the ambient shifted address. Its
output adds a second shift exactly at the newly emitted
middle band. Old references still receive only one shift. -/
theorem act_on_shifted_donor {i x : ℕ} {K : Pat} (pre : H<+:K)
    (hlen : 2≤H.length) (row : RowAt i r)
    (recv : RowAt (i+(K.length-H.length)) (mapRow (insertShift H K) r))
    (afterOwner : H.length < i) (lower : cutLo r≤H.length) (big : 3≤hd r) (fit : Dom r x) :
    act (mapRow (insertShift H K) r) (insertShift H K x)=
      insertAgain H K (i+(H.length+1-cutLo r)) (act r x) := by
  let p := i+(H.length+1-cutLo r)
  let f := insertShift H K
  have F := inserted_ren pre hlen
  have shiftPos := pre.length_le
  have low : 3≤cutLo r := big.trans (head_le_cut row.increasing row.step_fits)
  have eq : cutLo (mapRow f r)=cutLo r := (F.last _ _).trans
    (show f (cutLo r)=cutLo r from if_pos (Nat.lt_succ_of_le lower))
  change act (mapRow f r) (f x)=insertAgain H K p (act r x)
  by_cases old : x≤H.length
  · have keep : f x=x := if_pos (by omega)
    have below : act r x<p := by
      by_cases before : x<cutLo r
      · have fr := act_ren row big
        have b := fr.low fit (by omega : x≤cutLo r-1)
        unfold p
        omega
      unfold p act
      rw [if_neg before,row.own]
      omega
    rw [keep,insertAgain,if_pos below]
    exact act_on_unshifted_donor pre hlen row recv afterOwner lower fit
  have after : cutLo r≤x := by omega
  have fx : f x=x+(K.length-H.length) := if_neg (by omega)
  have late : p≤act r x := by unfold p act;rw [if_neg (not_lt.mpr after),row.own];omega
  have shOwn : i≤act r x := by unfold act;rw [if_neg (not_lt.mpr after),row.own];omega
  have fAct : f (act r x)=act r x+(K.length-H.length) := if_neg (by omega)
  rw [insertAgain,if_neg (not_lt.mpr late),show insertShift H K (act r x)=_ from fAct]
  unfold act
  rw [eq,fx,if_neg (by omega),recv.own,if_neg (not_lt.mpr after),row.own]
  omega

/-- Exact ordinary output equation. The old copied rows
keep the original ambient placement; the later copied
rows receive a second insertion. Their maps cannot be
merged at the predecessor's successor marker. -/
theorem straddling_copy_two_placements (hlen : 2≤H.length)
    (v : Valid (H++V++[r])) (low : cutLo r≤H.length) (hi : H.length<cutHi r)
    (big : 3≤hd r) (fit : Fits r (spanRows (H++V) r))
    (w : Valid ((H++I)++V.map (mapRow (insertShift H (H++I)))++[mapRow (insertShift H (H++I)) r]))
    (fitK : Fits (mapRow (insertShift H (H++I)) r)
      (spanRows ((H++I)++V.map (mapRow (insertShift H (H++I)))) (mapRow (insertShift H (H++I)) r))) :
    let K := H++I
    let f := insertShift H K
    let q := mapRow f r
    let i := (H++V).length+1
    let p := i+(H.length+1-cutLo r)
    let Old := (H.drop (cutLo r-1)).map (mapRow (act r))
    let New := (V.take (cutHi r-(H.length+1))).map (mapRow (act r))
    copied (K++V.map (mapRow f)++[q])=
      some (K++V.map (mapRow f)++Old.map (mapRow f)++I.map (mapRow (act q))++
        New.map (mapRow (insertAgain H K p))) := by
  intro K f q i p Old New
  have pre : H<+:K := List.prefix_append ..
  have row := rowAt_last v
  have afterOwner : H.length < (H++V).length+1 := by rw [List.length_append];omega
  have targetRow := rowAt_last w
  have l : (K++V.map (mapRow f)).length+1=i+(K.length-H.length) := by
    unfold i
    simp only [List.length_append,List.length_map]
    have := pre.length_le
    omega
  rw [l] at targetRow
  have highQ : 3≤hd q := by
    rw [(inserted_ren pre hlen).head]
    exact (inserted_ren pre hlen).big True.intro big
  have pos : 0<cutLo r := by
    have a : hd r≤cutLo r := head_le_cut row.increasing row.step_fits
    omega
  obtain ⟨native,actual⟩ := straddling_span_parts (I:=I) (V:=V) hlen pos low hi
  have oldImage : (H.drop (cutLo r-1)).map (mapRow (act q))=Old.map (mapRow f) := by
    unfold Old
    rw [List.map_map]
    apply List.map_congr_left
    intro t m
    simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro x mx
    have hit : t∈spanRows (H++V) r := by rw [native];exact List.mem_append_left _ m
    exact act_on_unshifted_donor pre hlen row targetRow afterOwner
      low (fit.dom _ hit _ mx)
  have newImage :
      ((V.take (cutHi r-(H.length+1))).map (mapRow f)).map (mapRow (act q))=
        New.map (mapRow (insertAgain H K p)) := by
    unfold New
    rw [List.map_map,List.map_map]
    apply List.map_congr_left
    intro t m
    simp only [Function.comp_apply,mapRow,List.map_map,Prod.mk.injEq,and_true]
    apply List.map_congr_left
    intro x mx
    have hit : t∈spanRows (H++V) r := by rw [native];exact List.mem_append_right _ m
    exact act_on_shifted_donor pre hlen row targetRow afterOwner
      low big (fit.dom _ hit _ mx)
  change spanRows (K++V.map (mapRow f)) q=_ at actual
  rw [copied_of_fits w highQ fitK,actual,List.map_append,List.map_append,oldImage,newImage]
  simp only [q,f,K,List.append_assoc]

#print axioms straddling_copy_two_placements
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse

namespace LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
open Relation LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawCallOrder RawTransientClosure LogicUnity.Lanes.AstraA8.Wide
variable {H I W Tail : Pat} {q : R} {Γ : List ℕ}

/-- Reuse a genuine certificate for the inserted middle
without demanding a counterpart in the shorter donor.
Its new cut is exactly the position after the copied
old tail. Later donor rows need no assumptions here. -/
theorem Real.pay_straddling_middle_clean
    (tape : Unbounded.Tape (W++[q])) (big : 3≤hd q)
    (atOld : cutLo q≤H.length)
    (fit : Fits q (spanRows W q))
    (read : spanRows W q=H.drop (cutLo q-1)++I++Tail)
    (block : Block Unbounded.Tape Γ (H.length+1) I)
    (named : ∀ x∈Γ,Dom q x)
    (recv : Real Unbounded.Tape (Γ.map (act q))
      (W++(H.drop (cutLo q-1)).map (mapRow (act q)))) :
    let Old := (H.drop (cutLo q-1)).map (mapRow (act q))
    let Middle := I.map (mapRow (act q))
    let Y := W++Old++Middle++Tail.map (mapRow (act q))
    M (W++[q])=some Y ∧ (W++Old++Middle)<+:Y ∧
      Real Unbounded.Tape (Γ.map (act q)) (W++Old++Middle) := by
  intro Old Middle Y
  have row := rowAt_last tape.1
  have b := (cuts row).2
  have ub : cutLo q≤W.length := by have := (cuts row).1;omega
  have c : 3≤cutLo q := big.trans (head_le_cut row.increasing row.step_fits)
  have fr := act_ren row big
  have F : Ren (cutLo q-1) W.length (Dom q) (act q) := by
    change Ren (cutLo q-1) (W.length+1-1) (Dom q) (act q)
    exact fr
  have adjusted := Ren.recut F (j:=H.length) (by omega)
  have sizes : (W++Old).length=H.length+(W.length-(cutLo q-1)) := by
    unfold Old
    rw [List.length_append,List.length_map,List.length_drop]
    omega
  rw [←sizes] at adjusted
  have rows : OnRows (Dom q) I := by
    intro t m x mx
    exact fit.dom _ (by rw [read];exact List.mem_append_left _ (List.mem_append_right _ m)) _ mx
  have mapped := block.map_ren adjusted (by omega) named rows
  have loc : act q (H.length+1)=(W++Old).length+1 := by
    rw [adjusted.shift _ (by omega)]
    have ge := adjusted.le
    omega
  rw [loc] at mapped
  have cW : Clean W := clean_pre tape.2 (List.prefix_append ..)
  have run : M (W++[q])=some Y := by
    unfold Y Old Middle
    rw [m_run tape.1 cW big fit,read,List.map_append,List.map_append]
    simp only [List.append_assoc]
  have full : Unbounded.Tape Y := by
    refine ⟨M_valid tape.1 run,?_⟩
    have out := clean_copied tape.1 cW big fit
    rw [read,List.map_append,List.map_append] at out
    simpa only [Y,Old,Middle,List.append_assoc] using out
  have pre : W++Old++Middle<+:Y := List.prefix_append ..
  have bse : Raw.base<+:W++Old++Middle :=
    List.prefix_of_prefix_length_le full.1.starts pre (by
      change 2≤(W++Old++Middle).length
      rw [List.length_append]
      have := recv.base.1
      omega)
  exact ⟨run,pre,recv.extend Unbounded.policy mapped (Unbounded.closed.pre full pre bse)⟩

#print axioms Real.pay_straddling_middle_clean
end LogicUnity.Lanes.AstraA8.Transform.History.Sparse.Worlds
