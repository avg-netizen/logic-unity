import LogicUnity.CrossRepo.ReflectionCriticalClip

/-! Minimality of the first nonterminal roof forces an immediate
successor source cap, two active sources, and a high-mode witness. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstMovingShape

open Ordinal Order CriticalClip CountableNativeMotion
open Clipping (restrictView_of_room cutFn liftPoint)
abbrev O := Ordinal.{0}

theorem first_shape {c a : O} {xs : List O} {l : ℕ}
    (prior : ∀ z<c, ¬MovingRoof z) (f : Fact xs l)
    (head : xs.head?=some a) (last : xs.getLast?=some c) (wide : l+1<xs.length) :
    2≤l ∧ xs.length=l+2 ∧ ∃ b, a+1<b ∧ c=b+1 ∧ Fact [a,a+1,b,c] 2 := by
  obtain ⟨b,bl,_,ab,bc,_,_⟩ := nonterminal_first_slots f head last wide
  obtain ⟨⟨inc,pos,fit⟩,_,a',e,ha,hs,ec,j,pins⟩ := (fact_iff_candidate last).mp f
  have eq : a'=a := Option.some.inj (ha.symm.trans head)
  subst a'
  let k := xs.length-1-l
  have kp : 0<k := by dsimp [k]; omega
  have kl : k<xs.length := by dsimp [k]; omega
  have h0 : xs[0]?=some a := by rwa [←List.head?_eq_getElem?]
  have xa : xs[0]'(by omega)=a := (List.getElem?_eq_some_iff.mp h0).2
  have xe : xs[k]'kl=e := (List.getElem?_eq_some_iff.mp hs).2
  have ae : a<e := by
    rw [←xa,←xe]
    exact (List.pairwise_iff_getElem.mp inc) _ _ _ _ kp
  change Map Fact e c (l != 1) at j
  have mv : (j.fn ⟨a,ae.le⟩).val=b :=
    pins.row 0 _ _ h0 (by simpa only [Nat.zero_add] using bl)
  have crit : a<(j.fn ⟨a,ae.le⟩).val := mv.symm ▸ ab
  have bL := (critical_limit ae j pins.fixed crit).2
  have gap : a+1<b := by
    have rr := bL.isSuccPrelimit.succ_lt crit
    rwa [succ_eq_add_one,mv] at rr
  let e1 : Point e := ⟨a+1,add_one_le_iff.mpr ae⟩
  have img : b+1=(j.fn e1).val := by
    rw [←mv]; exact successor_map j (show a+1=a+1 from rfl)
  have ep : e=a+1 := by
    apply le_antisymm _ (add_one_le_iff.mpr ae)
    by_contra! room
    let g := restrictView_of_room j e1 (Or.inl room) true
    have first (x : Point e1.val) (h : x.val<a) :
        (g.fn x).val=x.val := pins.fixed (liftPoint e1 x) h
    have hit : (g.fn ⟨a,(lt_add_one a).le⟩).val=b := mv
    obtain ⟨w,we,_,wf⟩ := balanced_clip (show a<e1.val from lt_add_one _) g first
      (show a<(g.fn ⟨a,(lt_add_one a).le⟩).val by rw [hit]; exact ab)
    have wb : w=b := we.trans hit
    have roof : b+1<c := img.trans_lt
      (((Clipping.map_lt j e1 ⟨e,show e≤e from le_rfl⟩).mpr room).trans_eq pins.cap)
    exact prior _ (wb.symm ▸ roof) ⟨[a,a+1,w,w+1],2,rfl,wf,by change 3 < 4; decide⟩
  have k1 : k=1 := by
    by_contra! h
    have big : 1<k := by omega
    have x1l : 1<xs.length := big.trans kl
    have l1 : a<xs[1]'x1l := xa ▸ (List.pairwise_iff_getElem.mp inc) 0 1 (by omega) x1l (by decide)
    have l2 : xs[1]'x1l<e := xe ▸ (List.pairwise_iff_getElem.mp inc) 1 k x1l kl big
    exact (not_lt_of_ge (add_one_le_iff.mpr l1)) (l2.trans_le ep.le)
  have l2 : 2≤l := by
    by_contra! small
    have lo : l=1 := by omega
    have bx : xs[1]?=some b := by simpa [lo] using bl
    have ex : xs[1]?=some e := by
      have hs' : xs[k]?=some e := hs
      rwa [k1] at hs'
    have eb := Option.some.inj (ex.symm.trans bx)
    exact (ne_of_lt gap) (ep.symm.trans eb)
  have len : xs.length=l+2 := by dsimp [k] at k1; omega
  have cev : c=b+1 := by
    have ti : e1=(⟨e,show e≤e from le_rfl⟩ : Point e) := Subtype.ext ep.symm
    rw [ti] at img
    have pc : (j.fn ⟨e,(show e≤e from le_rfl)⟩).val=c := pins.cap
    exact (img.trans pc).symm
  have h : (l != 1)=true := bne_iff_ne.mpr (by omega)
  have cand := (fact_iff_candidate last).mp f
  rw [h] at cand
  obtain ⟨_,_,a',e',ha',hs',_,jj,pp⟩ := cand
  have aeq : a'=a := Option.some.inj (ha'.symm.trans head)
  have eeq : e'=e := Option.some.inj (hs'.symm.trans hs)
  subst a' e'
  change Map Fact e c true at jj
  have b' : b=(jj.fn ⟨a,ae.le⟩).val := (pp.row 0 _ b h0 (by simpa only [Nat.zero_add] using bl)).symm
  obtain ⟨v,vH,_,wf⟩ := balanced_clip ae jj pp.fixed (by simpa only [←b'] using ab)
  have vb : v=b := vH.trans b'.symm
  rw [vb,←cev] at wf
  exact ⟨l2,len,b,gap,cev,wf⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstMovingShape

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.FirstMovingShape.first_shape
