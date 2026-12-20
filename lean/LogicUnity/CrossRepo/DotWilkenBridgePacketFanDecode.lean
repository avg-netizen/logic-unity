import LogicUnity.CrossRepo.DotWilkenBridgePacketDescent
import LogicUnity.CrossRepo.DotWilkenBridgeExactNativeGridFanCut
import LogicUnity.CrossRepo.DotWilkenBridgeNativeGridFanWitness

namespace LogicUnity.CrossRepo.DotWilkenBridgePacketFanDecode
open Ordinal OriginalProblems.Patterns
open scoped Ordinal Classical
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one)
open RnKappaRecursion RnCarlsonRecurrence RnCarlsonIncompressible RnCarlsonRow2Recurrence
open DotWilkenHeight
open DotWilkenBridgeNativeGridFanWitness DotWilkenBridgeNativeCellFold
open DotWilkenBridgeRelativeGridChainTowers DotWilkenBridgeExactNativeGridFanCut
open DotWilkenBridgePacketDescent
open Wilken2021 (IsEps)

noncomputable section
set_option maxHeartbeats 2100000

def LinkedTargets (R : Rows) (r d : O) (n : Nat) :=
  ∃ l : List O, l.length=n ∧
    l.Pairwise (fun x y=>x<y ∧ R 1 x y) ∧ ∀ y∈l, r<y ∧ y≤d ∧ R 2 r y

theorem linked_targets_copy {R : Rows} {r d : O} {n : Nat} {f : O→O}
    (L : LocalIso R r d f) (H : LinkedTargets R r d n) :
    LinkedTargets R (f r) (f d) n := by
  obtain ⟨l,len,P,F⟩ := H
  refine ⟨l.map f,by simpa using len,?_,?_⟩
  · apply List.pairwise_map.2
    exact P.imp_of_mem fun u v UV=>by
      rename_i x y
      have S := L x y (F x u).1.le (F x u).2.1 (F y v).1.le (F y v).2.1
      exact ⟨S.1.2 UV.1,S.2.1.2 UV.2⟩
  · intro y Y
    obtain ⟨x,X,rfl⟩ := List.mem_map.1 Y
    obtain ⟨X1,X2,X3⟩ := F x X
    have P := L r x le_rfl (X1.le.trans X2) X1.le X2
    exact ⟨P.1.2 X1,L.le X1.le X2 le_rfl,P.2.2.2 X3⟩

/-- Translate the actual linked targets of a ν root to their exact
relative grid coordinates; preserve the particular ν index and their
actual worst offset, not merely existence somewhere in the component. -/
theorem decode_linked_nu_targets {R : Rows} (hR : presents (·≤2) false R)
    {a i d : O} (aA : a<A) (E : IsEps a) (K : kappaVal R a=a)
    (I : i≤muVal R a) {n : Nat} (H : LinkedTargets R (nuVal R a i) d n) :
    ∃ l : List O, l.length=n ∧ GridChain a l ∧
      ∀ p∈l, nuVal R a i+p∈blockJBar R a i ∧ nuVal R a i+p≤d := by
  obtain ⟨a1,ai⟩ := admissible_epsilon E
  obtain ⟨l,len,P,F⟩ := H
  let s := nuVal R a i
  let c := fun x : O=>x-s
  have Q (x) (hx : x∈l) := (rowTwo_nuVal_iff_mem_bar_dvd hR a1 aA ai I).1 (F x hx).2.2
  have EQ (x) (hx : x∈l) : s+c x=x := Ordinal.add_sub_cancel_of_le (F x hx).1.le
  have cp (x) (hx : x∈l) : 0<c x := pos_iff_ne_zero.2 (fun Z=>
    (F x hx).1.not_ge (Ordinal.sub_eq_zero_iff_le.1 Z))
  have cd (x) (hx : x∈l) : a∣c x := grid_sub a1.pos
    (K ▸ (Q x hx).2) (K ▸ (nuVal_mem_nuSet hR a1 aA ai I).2.1) (F x hx).1.le
  refine ⟨l.map c,by simp [len],⟨?_,?_⟩,?_⟩
  · apply List.pairwise_map.2
    apply P.imp_of_mem
    intro x y hx hy M
    have lt : c x<c y := (add_lt_add_iff_left _).1 ((EQ x hx).trans_lt (M.1.trans_eq (EQ y hy).symm))
    refine ⟨lt,?_⟩
    obtain ⟨p,qp⟩ := cd x hx
    obtain ⟨j,qj⟩ := cd y hy
    have ip : 0<p := pos_iff_ne_zero.2 (fun Z=>(cp x hx).ne' (by rw [qp,Z,mul_zero]))
    have T : s+kappaVal R a*j+0∈blockJBar R a i := by rw [K,add_zero,←qj,EQ y hy]; exact (Q y hy).1
    have V := (native_grid_to_residual hR aA E I (i:=p) (j:=j) (s:=0) ip
      (native_kappa_gt_one hR aA E).pos T).1.1
    rw [K,add_zero,←qp,←qj,EQ x hx,EQ y hy,show kIndex (0:O)=0 from by simpa using kIndex_nat 0,
      add_zero] at V
    exact V M.2
  · intro y Y
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 Y
    exact ⟨cp x hx,cd x hx⟩
  · intro y Y
    obtain ⟨x,hx,rfl⟩ := List.mem_map.1 Y
    change s+c x∈blockJBar R a i ∧ s+c x≤d
    rw [EQ x hx]
    exact ⟨(Q x hx).1,(F x hx).2.1⟩

/-- Compression of a decorated fan returns a genuine earlier native
donor of the same width and an exact signed copy of its whole payload. -/
theorem decorated_fan_has_earlier_donor {R : Rows} (hR : presents (·≤2) false R)
    {b r x e d : O} (B : b≤nativeChainIndex 1) (D : d<b) {n : Nat}
    (P : Packet R r x e d) (H : LinkedTargets R r d (n+2)) :
    ∃ a<b, IsEps a ∧ GridFanHere R a n ∧ ∃ g : O→O, LocalIso R x e g ∧
      ∀ p, x≤p → p≤e → 0<g p ∧ g p<a := by
  obtain ⟨a,ab,E,i,I,f,g,F,L,FD,G,GB⟩ := packet_descends_with_outer_chart hR B D P
  have A := ab.trans (B.trans_lt (nativeChainIndex_lt_A 1))
  have K := HeightStopsTernaryVeblen.kappa_fixed_of_eps_le_nativeChainIndex_one hR
    (ab.trans_le B).le E
  have H' := linked_targets_copy F H
  rw [L] at H'
  obtain ⟨l,N,T,C⟩ := decode_linked_nu_targets hR A E K I H'
  exact ⟨a,ab,E,⟨i,I,l,N,T,fun p ph=>(C p ph).1⟩,g,G,GB⟩

#print axioms linked_targets_copy
#print axioms decode_linked_nu_targets
#print axioms decorated_fan_has_earlier_donor
end
end LogicUnity.CrossRepo.DotWilkenBridgePacketFanDecode
