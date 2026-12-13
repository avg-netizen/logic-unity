import LogicUnity.Lanes.AstraA7.TwoMap
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure
open RawReplicaSweep RawRelativeClosure
variable {h b c d i j k p n m a N : ℕ} {U V W D E F P Q S T Z B : Pat} {f g : ℕ → ℕ} {r t : R}

open RawReplicaCompletion

def image (V : Pat) (f : ℕ → ℕ) (U : Pat) := V++tr f (U.drop 1)

theorem image_add (l : 1≤U.length) (V f B) :
    image V f (U++B)=image V f U++tr f B := by
  simp only [image,List.drop_append_of_le_length l,tr_add,List.append_assoc]

theorem image_len (l : 1≤U.length) (ad : V.length=d+1) (f) :
    (image V f U).length=U.length+d := by
  rw [image,List.length_append,tr_len,List.length_drop];omega

theorem Assignment.edge (A : Assignment d f) (v : Valid P) (ad : V.length=d+1)
    (l : 2≤ i) (z : i≤P.length) :
    predecessor (image V f P) (f i)=f (predecessor P i) := by
  have e := (v.rows (i-1) (by omega)).nontrivial
  have ix : i-2<(P.drop 1).length := by rw [List.length_drop];omega
  rw [predecessor,image,A.up _ l,List.getD_append_right _ _ _ _ (by omega),
    show i+d-1-V.length=i-2 by omega,tr,List.getD_eq_getElem _ _ (by simpa only [List.length_map] using ix),
    List.getElem_map,List.getElem_drop]
  simp only [show 1+(i-2)=i-1 by omega]
  rw [mapRow,ending _ _ (by decide) e,predecessor,List.getD_eq_getElem _ _ (by omega)]

/-- At a suitable row the lower endpoint is at least 1. No edge out
of address 1 is consumed, even if the chain reaches it. -/
theorem Assignment.gap (A : Assignment d f) (v : Valid P) (ad : V.length=d+1)
    (w : Valid (image V f P)) (u : RowAt i r) (s : suitable r.1=true) (z : i≤P.length) :
    (inserted P (gapLo r) (gapHi r)).map f=
      inserted (image V f P) (gapLo (mapRow f r)) (gapHi (mapRow f r)) := by
  obtain ⟨sz,st⟩ := suitable_size u s
  obtain ⟨lt,hi,_⟩ := gap_bounds u s
  have low : 1≤gapLo r := by
    have a := List.pairwise_iff_getElem.mp u.increasing 0 (r.2-1) (by omega) (by omega) (by omega)
    rw [gapLo,List.getD_eq_getElem _ _ (by omega)];omega
  have b := gap_two u s
  have m := A.mono
  have e : f (gapHi r)≤(image V f P).length := by
    rw [A.up _ b,image_len (by omega) ad];omega
  have l : gapLo (mapRow f r)=f (gapLo r) := mapped r.1 f (i:=r.2-1) (by omega)
  have h : gapHi (mapRow f r)=f (gapHi r) := mapped r.1 f (i:=r.2) (by omega)
  rw [l,h,Band.mirror_iff v w f lt (by omega) (m lt) e]
  intro x hx
  have bd : 2≤x ∧ x≤P.length := by
    rcases List.mem_cons.mp hx with rfl|hx
    · omega
    have := (inserted_desc v (lo:=gapLo r) (hi:=gapHi r) (by omega)).2 _ hx
    omega
  simp only [Band.nextIn,A.edge v ad bd.1 bd.2,m.lt_iff_lt]
  split <;> rfl

theorem Assignment.faceMap (A : Assignment d f) (lo : 2≤ i) (r : R) (L : Row) :
    tr f (Packets.faces r i L)=Packets.faces (mapRow f r) (i+d) (L.map f) := by
  by_cases e : L=[]
  · simp [Packets.faces,e,tr]
  rw [Packets.faces,if_neg e,Packets.faces,if_neg (by simpa),←sort_map f A.mono]
  have ranges (k : ℕ) : (List.range' (i+1) k).map f=List.range' (i+d+1) k := by
    apply WideCompletionRibbon.ranges_map
    intro j _
    rw [A.up _ (by omega)];omega
  simp only [tr,compBlock,List.map_append,List.map_map,List.length_map,List.map_cons,List.map_nil]
  congr 1
  · apply List.map_congr_left
    intro k _
    simp only [Function.comp_apply,mapRow,List.map_append,map_core,List.map_take,ranges]
  · simp only [mapRow,List.map_append,map_core,ranges]

theorem Assignment.later (A : Assignment d f) (lo : 2≤ i) (k) :
    mapRow f ∘ laterRow i k=laterRow (i+d) k ∘ mapRow f := by
  funext r
  simp only [Function.comp_apply,laterRow,mapRow,List.map_map,Prod.mk.injEq,and_true]
  apply List.map_congr_left
  intro x _
  have e : f i=i+d := A.up _ lo
  simp only [Function.comp_apply,bump,←e,A.mono.lt_iff_lt]
  split
  · rw [A.up _ (by omega),A.up x (by omega)];omega
  rfl

theorem Assignment.attach (A : Assignment d f) (lo : 1≤ i) (B : Pat) (p q : ℕ → R → Row)
    (work : ∀ k r,B[k]?=some r → suitable r.1=true →
      (p (i+k) r).map f=q (i+d+k) (mapRow f r)) :
    tr f (Packets.attach p i B)=Packets.attach q (i+d) (tr f B) := by
  induction B generalizing i with
  | nil => rfl
  | cons r B ih =>
    have rest := ih (i:=i+1) (by omega) (by
      intro k t hk su
      simpa only [Nat.add_assoc,Nat.add_comm 1 k,Nat.add_left_comm 1 d] using work (k+1) t hk su)
    have e : (if suitable r.1 then p i r else []).map f=
        if suitable (mapRow f r).1 then q (i+d) (mapRow f r) else [] := by
      rw [show suitable (mapRow f r).1=suitable r.1 by simp [suitable,mapRow]]
      split
      · exact work 0 r rfl (by assumption)
      rfl
    rw [Packets.attach,tr_add,show tr f (r::B)=mapRow f r::tr f B by rfl,Packets.attach,
      ←e,A.faceMap (by omega),show i+1+d=i+d+1 by omega,List.length_map,Nat.add_right_comm i d 1,←rest]
    simp only [tr,List.map_map,A.later (show 2≤ i+1 by omega)]

#print axioms image_add
#print axioms image_len
#print axioms Assignment.edge
#print axioms Assignment.gap
#print axioms Assignment.faceMap
#print axioms Assignment.later
#print axioms Assignment.attach
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two
