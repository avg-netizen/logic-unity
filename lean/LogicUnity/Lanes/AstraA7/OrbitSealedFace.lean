import LogicUnity.Lanes.AstraA7.OrbitSealedSpine

/-! Install the earlier read in the actual first
reflected deck. The seal then survives the countable
sampling and the next saved-face projection. -/
namespace LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.Lanes.AstraA2
open LogicUnity.Lanes.AstraA8
open LogicUnity.CrossRepo RawBLPWellFormed RawOrderedCopy RawMacroLeaves RawAffineTransient
open RawStableFrontier RawCallOrder RawMacroLeaves RawTransientClosure RawThreePairFirst RawStableCopy
open LogicUnity.Lanes.AstraA8.Wide
open LogicUnity.Lanes.AstraA

def earlySpineCapsule : Capsule anchorMarked :=
  ⟨spineMark3,3,exactCapsule,by decide,by decide⟩

noncomputable def sealedDeck13 : Deck :=
  ⟨sample (sealed_per anchorMarked_per) earlySpineCapsule,[],9,12,13,
    by change 6<9;decide,by decide,by decide⟩

noncomputable def sealedMark14 : Mark := ⟨.up sealedDeck13,14,by change 13<14;decide⟩

theorem sealed_anchor13 : AnchorRich (.up sealedDeck13) [spine25[12]] :=
  anchor_rich_from_projected_face (sealed_per anchorMarked_per) spineMark3
    (capsule_forget earlySpineCapsule) (i:=9) (j:=12) (k:=13)
    (by change 6<9;decide) (by decide) (by decide)

theorem sealed_node12 : Block sealedDeck13.M.world sealedDeck13.x 9 12 [rowNode .start 9 12] :=
  ((anchor_mark_view spineMark3).trans ((capsule_forget earlySpineCapsule).trans
    (visit_view (sealed_per anchorMarked_per) earlySpineCapsule []))).block (site_node .start 9 12)

theorem sealed_site13_real : Site.real (.up sealedDeck13) (spine25.take 12) := by
  refine ⟨spine25.take 11,[rowNode .start 9 12],?_,by decide,by decide,sealed_node12,by decide⟩
  exact ⟨spine_mark3_real,spine25.take 2,(spine25.take 11).drop 5,by decide,by decide⟩

theorem sealed_mark14_real : AnchorMark.real sealedMark14 capHistory :=
  ⟨spine25.take 12,[spine25[12]],sealed_site13_real,by decide,by decide,sealed_anchor13,by decide⟩

theorem sealed_mark14_reads_capsule {P : Pat} (real : AnchorMark.real sealedMark14 P) :
    spanRows P capAfterAnchor=exactCapsule := by
  obtain ⟨V,S,site,ad,_,_,pref⟩ := real
  obtain ⟨U,D,old,pin,len,_,win⟩ := site
  have UP : U<+:P := (List.prefix_append U D).trans (win.trans ((List.prefix_append V S).trans pref))
  obtain ⟨T,eq⟩ := win.trans ((List.prefix_append V S).trans pref)
  change Capsule.real earlySpineCapsule U at old
  obtain ⟨baseReal,Y,Z,start,read⟩ := old
  have all : (sealed anchorMarked).real earlySpineCapsule P := by
    refine ⟨anchorMarked_per _ _ _ baseReal UP,
      Y,Z++D++T,start,?_⟩
    rw [←eq,read]
    simp only [List.append_assoc]
  exact Capsule.read all (by decide) (by decide)

/-- The sealed world still admits the actual branch,
but the alternative write made possible by changing
row 4 cannot count as a realization of this capsule. -/
theorem sealed_mark14_preserves_old_read :
    AnchorMark.real sealedMark14 capHistory ∧ ¬AnchorMark.real sealedMark14 capHistoryAlt := by
  refine ⟨sealed_mark14_real,?_⟩
  intro bad
  have m := sealed_mark14_reads_capsule bad
  exact (by decide : altCapsule≠exactCapsule) (by exact m)

theorem sealed_mark14_predecessor {P : Pat} (real : AnchorMark.real sealedMark14 P) :
    predecessor P 13=12 := by
  obtain ⟨V,S,_,pin,aim,rich,pref⟩ := real
  have old : predecessor (V++S) 13=12 := rich.get.anchor.predecessor pin
  have inside : 13-1<(V++S).length := by
    change V.length+1=13 at pin
    change 13+S.length=14 at aim
    simp only [List.length_append]
    omega
  obtain ⟨T,eq⟩ := pref
  unfold predecessor at *
  rw [←eq,List.getD_append _ _ _ _ inside]
  exact old

/-- The actual next wide face now has a uniform
literal write over any stable realization of the
sealed reflected site. The two admissible prior
histories can no longer be conflated. -/
theorem sealed_mark14_wide_face_rule {P : Pat} (real : AnchorMark.real sealedMark14 P)
    (size : P.length=13) (v : Valid (P++[capAfterAnchor])) (st : Stable P) :
    M (P++[capAfterAnchor])=some (P++exactCapWrite) :=
  wide_cap_M_from_sealed_read size v st (sealed_mark14_reads_capsule real) (sealed_mark14_predecessor real)

#print axioms sealed_mark14_real
#print axioms sealed_mark14_reads_capsule
#print axioms sealed_mark14_preserves_old_read
#print axioms sealed_mark14_wide_face_rule
end LogicUnity.Lanes.AstraA7.Resumption.Frames.Saved.Tower.Nest.Activation.Uniform.Two.Param.Orbit
