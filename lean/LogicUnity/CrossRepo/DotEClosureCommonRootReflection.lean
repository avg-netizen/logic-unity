import LogicUnity.CrossRepo.DotEClosurePositiveOriginHeight
import LogicUnity.CrossRepo.JointPinsPointwiseLeast

namespace LogicUnity.CrossRepo.DotEClosureCommonRootReflection
open JointPins JointPinsCoreLocation JointPinsStageOne JointPinsClosure
  JointPinsRoom JointPinsOriginRigidity JointPinsFiniteGapRigidity
open JointPinsCoreHardWalls (reach_trans reach_le reach_refl reach_right_limit)
open JointPinsSlideDemandAndPrefixBridge (exists_covBy_of_noMaxOrder)
open JointPinsSlidingDichotomy
open JointPinsPointwiseLeast (nextSucc covBy_nextSucc nextSucc_le_of_lt)
open DotEClosurePinOriginLimit
open SubtleOmega
universe u
variable {Ω:Type u} [LinearOrder Ω] [WellFoundedLT Ω]

/-- The proper roots of a fixed cap, with their actual well-order. -/
abbrev Root (m:Ω) := {s:Ω // s<m∧Reach s m}

variable {m:Ω}

/-- Native pin relation on the proper common-cap roots, made reflexive.
A pin can always be shortened to the successor of its target. -/
def RP (s z:Root m) : Prop :=
  s=z ∨ (s<z∧∃ h:Ω,DirectPin (s:Ω) (z:Ω) h)

theorem RP.le {s z:Root m} (P:RP s z) : s≤z :=
  P.elim le_of_eq (fun h=>h.1.le)

theorem RP.refl (s:Root m) : RP s s := .inl rfl

theorem RP.down (hreg:OmegaRegular Ω) {a b c:Root m}
    (P:RP a c) (ab:a≤b) (bc:b≤c) : RP a b := by
  classical
  haveI:NoMaxOrder Ω:=hreg.noMaxOrder
  rcases ab.eq_or_lt with eq|ab
  · exact .inl eq
  rcases P with eq|⟨ac,h,Q⟩
  · exact (ab.not_ge (eq ▸ bc)).elim
  obtain ⟨k,K⟩:=exists_covBy_of_noMaxOrder (b:Ω)
  have R:Reach (b:Ω) (c:Ω):=b.property.2.lower bc c.property.1.le
  exact .inr ⟨ab,k,Q.pull R ab K⟩

theorem RP.trans (hreg:OmegaRegular Ω) {a b c:Root m}
    (P:RP a b) (Q:RP b c) : RP a c := by
  classical
  haveI:NoMaxOrder Ω:=hreg.noMaxOrder
  rcases P with rfl|⟨ab,h,P⟩
  · exact Q
  rcases Q with rfl|⟨bc,l,Q⟩
  · exact .inr ⟨ab,h,P⟩
  obtain ⟨k,K⟩:=exists_covBy_of_noMaxOrder (c:Ω)
  exact .inr ⟨ab.trans bc,k,direct_pin_trans P (Q.pull (reach_refl _) bc K) K ab bc⟩

/-- The actual pin relation on the proper roots of a common cap
is itself a positively reflecting, right-downward relation.
The reflection preserves *common-cap membership* by carrying the
pin's target and Reach to it; it does not pretend that arbitrary
finite copies preserve CB rank. -/
theorem RP.reflect (hreg:OmegaRegular Ω) {a c:Root m} (P:RP a c)
    (F:Finset (Root m)) (L:∀ z∈F,z<c) :
    ∃ g:Root m→Root m,
      (∀ z∈F,∀ w∈F,z<w→g z<g w) ∧
      (∀ z∈F,z<a→g z=z) ∧ (∀ z∈F,g z<a) ∧
      (∀ z∈F,∀ w∈F,RP z w→RP (g z) (g w)) := by
  classical
  haveI:NoMaxOrder Ω:=hreg.noMaxOrder
  rcases P with rfl|⟨ac,h,Q⟩
  · exact ⟨id,fun _ _ _ _ l=>l,fun _ _ _=>rfl,L,fun _ _ _ _ P=>P⟩
  let k:=nextSucc (c:Ω)
  have K:(c:Ω)⋖k:=covBy_nextSucc _
  have Short:DirectPin (a:Ω) (c:Ω) k:=Q.pull (reach_refl _) ac K
  let G:Finset Ω:={c.1}∪F.image (fun z=>z.1)∪F.image (fun z=>nextSucc z.1)
  have inc1:∀ z∈F,z.1∈G:=fun z hz=>Finset.mem_union_left _
    (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hz))
  have inc2:∀ z∈F,nextSucc z.1∈G:=fun z hz=>Finset.mem_union_right _
    (Finset.mem_image_of_mem _ hz)
  have cG:c.1∈G:=by simp [G]
  have LG:∀ z∈G,z<k:=by
    intro z hz
    rcases Finset.mem_union.mp hz with h|h
    · rcases Finset.mem_union.mp h with h|h
      · obtain rfl:=Finset.mem_singleton.mp h
        exact K.lt
      obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
      exact (show v.1<c.1 from L v hv).trans K.lt
    obtain ⟨v,hv,rfl⟩:=Finset.mem_image.mp h
    exact (nextSucc_le_of_lt (show v.1<c.1 from L v hv)).trans_lt K.lt
  obtain ⟨f,Q⟩:=Short.respond G LG
  have fc:f c.1=a.1:=Q.pin 0 (by decide) cG
  have below:∀ z∈F,f z.1<a.1:=fun z hz=>
    (Q.mono _ (inc1 z hz) _ cG (L z hz)).trans_eq fc
  have Rootf:∀ z∈F,f z.1<m∧Reach (f z.1) m:=by
    intro z hz
    have R:Reach z.1 c.1:=z.property.2.lower (L z hz).le c.property.1.le
    have R':Reach (f z.1) a.1:=fc ▸ Q.keep 0 _ _ R (fun _ _=>⟨inc1 z hz,cG⟩)
    exact ⟨(below z hz).trans a.property.1,reach_trans R' a.property.2⟩
  let g (z:Root m):Root m:=if hz:z∈F then ⟨f z.1,Rootf z hz⟩ else a
  have gv (z:Root m) (hz:z∈F):(g z).1=f z.1:=by simp [g,hz]
  refine ⟨g,?_ ,?_ ,?_ ,?_⟩
  · intro z hz w hw zw
    change (g z).1<(g w).1
    rw [gv z hz,gv w hw]
    exact Q.mono _ (inc1 z hz) _ (inc1 w hw) zw
  · intro z hz za
    apply Subtype.ext
    rw [gv z hz]
    exact Q.fix _ (inc1 z hz) za
  · intro z hz
    change (g z).1<a.1
    rw [gv z hz]
    exact below z hz
  · intro z hz w hw E
    rcases E with rfl|⟨zw,l,D⟩
    · exact .inl rfl
    have Short':DirectPin z.1 w.1 (nextSucc w.1):=D.pull (reach_refl _) zw (covBy_nextSucc _)
    have PC:PosCopy k a.1 G f:=⟨Q.mono,Q.fix,Q.bound,Q.keep⟩
    have D':DirectPin (f z.1) (f w.1) (f (nextSucc w.1)):=
      Short'.map PC (inc1 z hz) (inc1 w hw) (inc2 w hw)
    right
    refine ⟨?_,f (nextSucc w.1),?_⟩
    · change (g z).1<(g w).1
      rw [gv z hz,gv w hw]
      exact Q.mono _ (inc1 z hz) _ (inc1 w hw) zw
    · rw [gv z hz,gv w hw]
      exact D'

/-- A finite E-positive copy that fixes the cap, loaded with
the immediate pin roofs of the selected roots, induces an
RP-positive copy on the common-cap root order. -/
theorem RP.induced_copy [NoMaxOrder Ω] (hreg:OmegaRegular Ω)
    {F:Finset (Root m)} {G:Finset Ω} {f:Ω→Ω}
    (PC:RoadELeast.PosMap G f) (mG:m∈G) (fm:f m=m)
    (Cover:∀ z∈F,z.1∈G∧nextSucc z.1∈G) :
    ∃ g:Root m→Root m,
      (∀ z∈F,(g z).1=f z.1) ∧
      (∀ z∈F,∀ w∈F,z<w→g z<g w) ∧
      (∀ z∈F,∀ w∈F,RP z w→RP (g z) (g w)) := by
  classical
  haveI:NoMaxOrder Ω:=hreg.noMaxOrder
  have Rootf:∀ z∈F,f z.1<m∧Reach (f z.1) m:=by
    intro z hz
    have R:Reach (f z.1) (f m):=PC.keep 0 _ _ z.property.2 (fun _ _=>⟨(Cover z hz).1,mG⟩)
    rw [fm] at R
    exact ⟨(PC.mono _ (Cover z hz).1 _ mG z.property.1).trans_eq fm,R⟩
  rcases F.eq_empty_or_nonempty with rfl|⟨r,hr⟩
  · exact ⟨id,by simp,by simp,by simp⟩
  let g (z:Root m):Root m:=if hz:z∈F then ⟨f z.1,Rootf z hz⟩ else r
  have gv (z:Root m) (hz:z∈F):(g z).1=f z.1:=by simp [g,hz]
  refine ⟨g,gv,?_ ,?_⟩
  · intro z hz w hw zw
    change (g z).1<(g w).1
    rw [gv z hz,gv w hw]
    exact PC.mono _ (Cover z hz).1 _ (Cover w hw).1 zw
  · intro z hz w hw E
    rcases E with rfl|⟨zw,l,D⟩
    · exact .inl rfl
    have Short':DirectPin z.1 w.1 (nextSucc w.1):=D.pull (reach_refl _) zw (covBy_nextSucc _)
    have D':DirectPin (f z.1) (f w.1) (f (nextSucc w.1)):=
      (PC.keep 1 _ _ Short' (by
        intro i hi
        interval_cases i
        · exact ⟨(Cover z hz).1,(Cover w hw).1⟩
        · exact ⟨(Cover w hw).2,(Cover w hw).2⟩)).congr
          (by intro i hi; interval_cases i <;> rfl)
          (by intro i hi; interval_cases i <;> rfl)
    right
    refine ⟨?_,f (nextSucc w.1),?_⟩
    · change (g z).1<(g w).1
      rw [gv z hz,gv w hw]
      exact PC.mono _ (Cover z hz).1 _ (Cover w hw).1 zw
    · rw [gv z hz,gv w hw]
      exact D'

#print axioms RP.le
#print axioms RP.down
#print axioms RP.trans
#print axioms RP.reflect
#print axioms RP.induced_copy
end LogicUnity.CrossRepo.DotEClosureCommonRootReflection
