import LogicUnity.CrossRepo.DotWalls3EpsilonRoofFiniteVeblen
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n q p m:ℕ} {D:PosDemand n q} {E:PosDemand n p} {x z t A L H:O}

def ManyNested (R:Rows) (n q:ℕ) (D:PosDemand n q):ℕ→O→O→Prop
  | 0,x,z=>Nested R n q D x z
  | m+1,x,z=>∃ y,ManyNested R n q D m x y∧y < z∧R 2 x z

namespace ManyNested
theorem bounds (T:ManyNested R n q D m x z):x < z:=by
  induction m generalizing z with
  | zero=>
    obtain ⟨_,u,sat,xu,uz⟩:=T
    exact xu.trans_le ((sat.1.monotone (Fin.zero_le _)).trans uz.le)
  | succ m ih=>
    obtain ⟨y,U,yz,_⟩:=T
    exact (ih U).trans yz

theorem two (T:ManyNested R n q D m x z):R 2 x z:=by
  cases m with
  | zero => exact T.1
  | succ m => obtain ⟨_,_,_,rel⟩:=T;exact rel

theorem first_demand (T:ManyNested R n q D m x z):
    ∃ u:Fin (q+1)→O,SatPos R n q D u∧x < u 0∧u (Fin.last q)< z:=by
  induction m generalizing z with
  | zero=>exact T.2
  | succ m ih=>
    obtain ⟨y,V,yz,_⟩:=T
    obtain ⟨u,us,xu,uy⟩:=ih V
    exact ⟨u,us,xu,uy.trans yz⟩

theorem fork (T:ManyNested R n q D m x z):ForkAt R (m+1) x:=by
  have ex:∃ f:Fin (m+1)→O,StrictMono f∧(∀ i,x < f i∧R 2 x (f i))∧f (Fin.last m)=z:=by
    induction m generalizing z with
    | zero=>
      exact ⟨fun _=>z,fun i j ij=>by have hi:=i.isLt;have hj:=j.isLt;change i.val < j.val at ij;omega,fun _=>⟨T.bounds,T.two⟩,rfl⟩
    | succ m ih=>
      obtain ⟨y,U,yz,rel⟩:=T
      obtain ⟨f,fm,fr,fy⟩:=ih U
      let g:Fin (m+1+1)→O:=fun i=>if h:i.val < m+1 then f ⟨i.val,h⟩ else z
      refine ⟨g,?_,?_,by simp [g]⟩
      · intro i j ij
        have il:i.val < m+1:=by have :=j.2;omega
        by_cases jl:j.val < m+1
        · simp only [g,dif_pos il,dif_pos jl];exact fm (by exact ij)
        · simp only [g,dif_pos il,dif_neg jl]
          exact (fm.monotone (Fin.le_last _)).trans_lt (fy ▸ yz)
      · intro i
        by_cases il:i.val < m+1
        · simp only [g,dif_pos il];exact fr _
        · simp only [g,dif_neg il];exact ⟨U.bounds.trans yz,rel⟩
  obtain ⟨f,fm,fr,_⟩:=ex
  exact ⟨f,fm,fr⟩

theorem final_lower (Lpos:0 < L) (T:ManyNested R n q D m x z)
    (only:∀ y,x < y→R 2 x y→∃ k:ℕ,0 < k∧y=x+L*(k:O)):
    x+L*((m+1:ℕ):O)≤z:=by
  induction m generalizing z with
  | zero =>
    obtain ⟨k,kp,eq⟩:=only z T.bounds T.two
    rw [eq]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right (by exact_mod_cast (show 1≤k by omega)) L)
  | succ m ih=>
    obtain ⟨y,U,yz,rel⟩:=T
    obtain ⟨k,kp,eq⟩:=only z (U.bounds.trans yz) rel
    have lt:x+L*((m+1:ℕ):O)< x+L*(k:O):=(ih U).trans_lt (eq ▸ yz)
    have kl:m+1 < k:=by
      have h: (m+1:O)<(k:O):=(mul_lt_mul_iff_right₀ Lpos).1 ((add_lt_add_iff_left _).1 lt)
      exact_mod_cast h
    rw [eq]
    exact (add_le_add_iff_left _).2 (mul_le_mul_right (by exact_mod_cast (show m+1+1≤k by omega)) L)
end ManyNested

noncomputable def manyDemand (n q:ℕ) (D:PosDemand n q): (m:ℕ)→PosDemand n (q+m+2)
  | 0=>nestedDemand n q D
  | m+1=>appendTwoDemand n (q+m+2) (manyDemand n q D m)

theorem manyTuple_sat (hn:2≤n) (T:ManyNested R n q D m x z):
    ∃ u:Fin (q+m+2+1)→O,SatPos R n (q+m+2) (manyDemand n q D m) u∧u 0=x∧u (Fin.last (q+m+2))=z:=by
  induction m generalizing z with
  | zero=>exact nestTuple_sat hn T
  | succ m ih=>
    obtain ⟨y,U,yz,two⟩:=T
    obtain ⟨u,us,ux,uy⟩:=ih U
    obtain ⟨v,vs,vx,vz⟩:=append_two_sat_keep us (uy.symm ▸ yz) (ux.symm ▸ two)
    exact ⟨v,vs,vx.trans ux,vz⟩

theorem manyTuple_decode (hn:2≤n) {u:Fin (q+m+2+1)→O}
    (T:SatPos R n (q+m+2) (manyDemand n q D m) u):
    ManyNested R n q D m (u 0) (u (Fin.last (q+m+2))):=by
  induction m with
  | zero=>exact nestTuple_decode hn T
  | succ m ih=>
    obtain ⟨v,vs,vx,vy,two⟩:=append_two_decode_keep hn T
    exact ⟨v (Fin.last (q+m+2)),vx ▸ ih vs,vy,vx ▸ two⟩

def ManyGlued (R:Rows) (n q p:ℕ) (D:PosDemand n q) (E:PosDemand n p) (m:ℕ) (x z t:O):Prop:=
  ManyNested R n q D m x z∧(∃ u:Fin (p+1)→O,SatPos R n p E u∧u 0=z∧u (Fin.last p)=t)∧R 1 x t
theorem ManyGlued.bounds (T:ManyGlued R n q p D E m x z t):x < z∧z≤t:=by
  obtain ⟨F,⟨u,us,uz,ut⟩,_⟩:=T
  exact ⟨F.bounds,by rw [←uz,←ut];exact us.1.monotone (Fin.zero_le _)⟩

noncomputable def manyGlueDemand (n q p:ℕ) (D:PosDemand n q) (E:PosDemand n p) (m:ℕ):PosDemand n (q+m+2+p):=
  spliceDemand n (q+m) p (manyDemand n q D m) E

theorem many_glueSat (hn:2≤n) (T:ManyGlued R n q p D E m x z t):
    ∃ u:Fin (q+m+2+p+1)→O,SatPos R n (q+m+2+p) (manyGlueDemand n q p D E m) u∧u (Fin.last (q+m+2+p))=t:=by
  obtain ⟨fork,⟨r,rs,rz,rt⟩,one⟩:=T
  obtain ⟨l,ls,lx,lz⟩:=manyTuple_sat hn fork
  obtain ⟨u,us,ut⟩:=splice_sat ls rs (lz.trans rz.symm) (lx.symm ▸ rt.symm ▸ one)
  exact ⟨u,us,ut.trans rt⟩

theorem many_glueDecode (hn:2≤n) {u:Fin (q+m+2+p+1)→O}
    (sat:SatPos R n (q+m+2+p) (manyGlueDemand n q p D E m) u):
    ∃ x z,ManyGlued R n q p D E m x z (u (Fin.last (q+m+2+p))):=by
  obtain ⟨l,r,ls,rs,eq,last,one⟩:=splice_decode (by omega) sat
  exact ⟨l 0,l (Fin.last (q+m+2)),manyTuple_decode hn ls,⟨r,rs,eq.symm,last⟩,last ▸ one⟩

theorem many_glued_value (hn:2≤n) (H:∃ x z t,ManyGlued R n q p D E m x z t):
    ∃ v∈PosMinSet R n,(∃ x z,ManyGlued R n q p D E m x z v)∧∀ x z t,ManyGlued R n q p D E m x z t→v≤t:=by
  let V:Set O:={t|∃ x z,ManyGlued R n q p D E m x z t}
  have ne:V.Nonempty:=by obtain ⟨x,z,t,h⟩:=H;exact ⟨t,x,z,h⟩
  have least:∀ x z t,ManyGlued R n q p D E m x z t→sInf V≤t:=fun x z t h=>csInf_le' ⟨x,z,h⟩
  refine ⟨sInf V,⟨q+m+2+p,manyGlueDemand n q p D E m,?_,?_⟩,csInf_mem ne,least⟩
  · obtain ⟨x,z,T⟩:∃ x z,ManyGlued R n q p D E m x z (sInf V):=csInf_mem ne
    exact many_glueSat hn T
  · intro u sat
    obtain ⟨x,z,T⟩:=many_glueDecode hn sat
    exact least _ _ _ T

#print axioms many_glued_value
#print axioms ManyNested.fork
#print axioms ManyNested.final_lower
#print axioms manyTuple_sat
#print axioms manyTuple_decode
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
