import LogicUnity.CrossRepo.DotWalls3EpsilonRoofDepth
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RnGeneralWallShiftKappa
open RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n q:ℕ} {D:PosDemand n q} {x y z:O}

def ContinuedN (R:Rows) (n q:ℕ) (D:PosDemand n q) (d:ℕ) (x y z:O):Prop :=
  Nested R n q D x y∧y+(d:O)≤z∧R 1 x z

theorem ContinuedN.toContinued {d:ℕ} (dp:0<d) (T:ContinuedN R n q D d x y z):Continued R n q D x y z :=
  ⟨T.1,(lt_add_of_pos_right _ (by exact_mod_cast dp)).trans_le T.2.1,T.2.2⟩

theorem append_sat_keep {u:Fin (q+1)→O} (sat:SatPos R n q D u)
    (yz:u (Fin.last q)<z) (T:R 1 (u 0) z) :
    ∃ v:Fin (q+2)→O,SatPos R n (q+1) (appendDemand n q D) v∧v 0=u 0∧v (Fin.last (q+1))=z := by
  let v (i:Fin (q+2)):=if h:i.val<q+1 then u ⟨i.val,h⟩ else z
  refine ⟨v,⟨?_,?_⟩,?_,?_⟩
  · intro i j ij
    have lt:i.val<j.val:=ij
    have hi:i.val<q+1:=by have :=j.2;omega
    by_cases hj:j.val<q+1
    · simp only [v,dif_pos hi,dif_pos hj];exact sat.1 lt
    · simp only [v,dif_pos hi,dif_neg hj]
      exact (sat.1.monotone (Fin.le_last _)).trans_lt yz
  · intro i j r d
    rcases of_decide_eq_true d with ⟨hi,hj,hr⟩|⟨a,b,hi,hj,d⟩
    · simp only [v,hi,hj,hr,show 0<q+1 by omega,dif_pos,lt_irrefl];exact T
    · simp only [v,hi,hj,a.2,b.2,dif_pos];exact sat.2 a b r d
  · simp [v]
  · simp [v]

theorem append_decode_keep (hn:1≤n) {v:Fin (q+2)→O}
    (sat:SatPos R n (q+1) (appendDemand n q D) v) :
    ∃ u:Fin (q+1)→O,SatPos R n q D u∧u 0=v 0∧
      u (Fin.last q)<v (Fin.last (q+1))∧R 1 (u 0) (v (Fin.last (q+1))) := by
  let u (a:Fin (q+1)):=v ⟨a.val,by omega⟩
  refine ⟨u,⟨fun a b ab=>sat.1 (by exact ab),fun a b r d=>sat.2 _ _ r (decide_eq_true (Or.inr ⟨a,b,rfl,rfl,d⟩))⟩,rfl,
    sat.1 (by show q<q+1;omega),?_⟩
  exact sat.2 0 (Fin.last _) ⟨0,hn⟩ (decide_eq_true (Or.inl ⟨rfl,rfl,rfl⟩))

noncomputable def chainDemand (n q:ℕ) (D:PosDemand n q) : (d:ℕ)→PosDemand n (q+d)
  | 0=>D
  | d+1=>appendDemand n (q+d) (chainDemand n q D d)

theorem chain_sat (hR:presents (·≤n) false R) (hn:1≤n) (d:ℕ)
    {u:Fin (q+1)→O} (sat:SatPos R n q D u)
    (gap:u (Fin.last q)+(d:O)≤z) (T:R 1 (u 0) z)
    (zero:d=0→z=u (Fin.last q)) :
    ∃ v:Fin (q+d+1)→O,SatPos R n (q+d) (chainDemand n q D d) v∧v 0=u 0∧v (Fin.last (q+d))=z := by
  induction d generalizing z with
  | zero =>
    exact ⟨u,sat,rfl,(zero rfl).symm⟩
  | succ d ih =>
    let t:=u (Fin.last q)+(d:O)
    have tz:t<z:=by
      have h:t+1≤z:=by simpa [t,Nat.cast_succ,add_assoc] using gap
      exact (lt_add_one _).trans_le h
    have one:R 1 (u 0) t:=(rowsN_laws1 hR hn).between T ((sat.1.monotone (Fin.zero_le _)).trans le_self_add) tz.le
    obtain ⟨v,vs,vu,vlast⟩:=ih (z:=t) le_rfl one (fun e=>by simp [t,e])
    obtain ⟨w,ws,wv,wlast⟩:=append_sat_keep vs (vlast.symm ▸ tz) (vu.symm ▸ T)
    exact ⟨w,ws,wv.trans vu,wlast⟩

theorem chain_decode (hn:1≤n) (d:ℕ) {v:Fin (q+d+1)→O}
    (sat:SatPos R n (q+d) (chainDemand n q D d) v):
    ∃ u:Fin (q+1)→O,SatPos R n q D u∧u 0=v 0∧
      u (Fin.last q)+(d:O)≤v (Fin.last (q+d))∧
      (0<d→R 1 (u 0) (v (Fin.last (q+d)))) := by
  induction d with
  | zero=>exact ⟨v,sat,rfl,by simp,by omega⟩
  | succ d ih =>
    obtain ⟨v',sat',first,last,one⟩:=append_decode_keep hn sat
    obtain ⟨u,us,uf,gap,_⟩:=ih sat'
    refine ⟨u,us,uf.trans first,?_,fun _=>uf.symm ▸ one⟩
    rw [Nat.cast_succ,←add_assoc]
    exact (add_le_add gap (le_rfl : (1:O)≤1)).trans (Order.add_one_le_of_lt last)

noncomputable def continuedDemandN (n q:ℕ) (D:PosDemand n q) (d:ℕ) : PosDemand n (q+2+d) :=
  chainDemand n (q+2) (nestedDemand n q D) d

theorem continuedN_value (hR:presents (·≤n) false R) (hn:2≤n) {d:ℕ} (dp:0<d)
    (H:∃ x y z,ContinuedN R n q D d x y z):
    ∃ v∈PosMinSet R n,(∃ x y,ContinuedN R n q D d x y v)∧∀ x y z,ContinuedN R n q D d x y z→v≤z := by
  let V:Set O:={z|∃ x y,ContinuedN R n q D d x y z}
  have ne:V.Nonempty:=by obtain ⟨x,y,z,h⟩:=H;exact ⟨z,x,y,h⟩
  have least:∀ x y z,ContinuedN R n q D d x y z→sInf V≤z:=fun x y z h=>csInf_le' ⟨x,y,h⟩
  refine ⟨sInf V,⟨q+2+d,continuedDemandN n q D d,?_,?_⟩,csInf_mem ne,least⟩
  · obtain ⟨x,y,nest,gap,one⟩:∃ x y,ContinuedN R n q D d x y (sInf V):=csInf_mem ne
    obtain ⟨u,sat,hx,hy⟩:=nestTuple_sat hn nest
    obtain ⟨v,vs,_,last⟩:=chain_sat hR (by omega) d sat (hy.symm ▸ gap) (hx.symm ▸ one) (by omega)
    exact ⟨v,vs,last⟩
  · intro v sat
    obtain ⟨u,sat',_,gap,one⟩:=chain_decode (by omega) d sat
    exact least _ _ _ ⟨nestTuple_decode hn sat',gap,one dp⟩

#print axioms chain_sat
#print axioms chain_decode
#print axioms continuedN_value
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
