import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostVeblen
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnSignedWallLemma RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n q p m:ℕ} {D:PosDemand n q} {E:PosDemand n p} {x z t A L H:O}

def PostNested (R:Rows) (n q:ℕ) (D:PosDemand n q):ℕ→O→O→Prop
  | 0,x,z=>∃ y,P3Nested R n q D x y z
  | m+1,x,z=>∃ y,PostNested R n q D m x y∧y < z∧R 2 x z

namespace PostNested
theorem bounds (T:PostNested R n q D m x z):x < z:=by
  induction m generalizing z with
  | zero=>
    obtain ⟨y,⟨_,u,sat,xu,uy⟩,yz,_⟩:=T
    exact xu.trans_le ((sat.1.monotone (Fin.zero_le _)).trans (uy.trans yz).le)
  | succ m ih=>
    obtain ⟨y,U,yz,_⟩:=T
    exact (ih U).trans yz

theorem p3 (T:PostNested R n q D m x z):HasP3 R x:=by
  induction m generalizing z with
  | zero=>
    obtain ⟨y,⟨two,u,us,xu,uy⟩,yz,one⟩:=T
    exact ⟨y,z,xu.trans_le ((us.1.monotone (Fin.zero_le _)).trans uy.le),yz,two,one⟩
  | succ m ih=>obtain ⟨y,U,_,_⟩:=T;exact ih U

theorem two (mp:0<m) (T:PostNested R n q D m x z):R 2 x z:=by
  cases m with
  | zero=>omega
  | succ m=>obtain ⟨_,_,_,rel⟩:=T;exact rel

theorem first_demand (T:PostNested R n q D m x z):
    ∃ u:Fin (q+1)→O,SatPos R n q D u∧x < u 0∧u (Fin.last q)< z:=by
  induction m generalizing z with
  | zero=>obtain ⟨y,⟨_,u,sat,xu,uy⟩,yz,_⟩:=T;exact ⟨u,sat,xu,uy.trans yz⟩
  | succ m ih=>
    obtain ⟨y,V,yz,_⟩:=T
    obtain ⟨u,us,xu,uy⟩:=ih V
    exact ⟨u,us,xu,uy.trans yz⟩

theorem postAt (T:PostNested R n q D m x z):PostAt R m x:=by
  have ex:∃ y c,x<y∧y<c∧R 2 x y∧R 1 y c∧
      ∃ f:Fin m→O,StrictMono f∧(∀ i,c<f i∧R 2 x (f i))∧c≤z∧(∀ i,f i≤z):=by
    induction m generalizing z with
    | zero=>
      obtain ⟨y,⟨two,u,us,xu,uy⟩,yz,one⟩:=T
      exact ⟨y,z,xu.trans_le ((us.1.monotone (Fin.zero_le _)).trans uy.le),yz,two,one,
        Fin.elim0,fun i=>Fin.elim0 i,fun i=>Fin.elim0 i,le_rfl,fun i=>Fin.elim0 i⟩
    | succ m ih=>
      obtain ⟨t,U,tz,rel⟩:=T
      obtain ⟨y,c,xy,yc,two,one,f,fm,fr,ct,ft⟩:=ih U
      let g:Fin (m+1)→O:=fun i=>if h:i.val<m then f ⟨i.val,h⟩ else z
      refine ⟨y,c,xy,yc,two,one,g,?_,?_,ct.trans tz.le,?_⟩
      · intro i j ij
        have il:i.val<m:=by have :=j.isLt;omega
        by_cases jl:j.val<m
        · simp only [g,dif_pos il,dif_pos jl];exact fm (by exact ij)
        · simp only [g,dif_pos il,dif_neg jl];exact (ft _).trans_lt tz
      · intro i
        by_cases il:i.val<m
        · simp only [g,dif_pos il];exact fr _
        · simp only [g,dif_neg il];exact ⟨ct.trans_lt tz,rel⟩
      · intro i
        by_cases il:i.val<m
        · simp only [g,dif_pos il];exact (ft _).trans tz.le
        · simp only [g,dif_neg il];exact le_rfl
  obtain ⟨y,c,xy,yc,two,one,f,fm,fr,_,_⟩:=ex
  exact ⟨y,c,xy,yc,two,one,f,fm,fr⟩

theorem final_lower (Lpos:0<L) (T:PostNested R n q D m x z)
    (peak:∀ y c,x<y→y<c→R 2 x y→R 1 y c→c=x+postWidth L 0)
    (only:∀ y,x+postWidth L 0<y→R 2 x y→∃ k:ℕ,0<k∧y=x+postWidth L k):
    x+postWidth L m≤z:=by
  induction m generalizing z with
  | zero=>
    obtain ⟨y,⟨two,u,us,xu,uy⟩,yz,one⟩:=T
    exact (peak y z (xu.trans_le ((us.1.monotone (Fin.zero_le _)).trans uy.le)) yz two one).symm.le
  | succ m ih=>
    obtain ⟨t,U,tz,rel⟩:=T
    have lt:x+postWidth L m<z:=(ih U).trans_lt tz
    obtain ⟨k,kp,eq⟩:=only z (((add_le_add_iff_left _).2 (postWidth_mono L (Nat.zero_le m))).trans_lt lt) rel
    have kl:m<k:=by
      have h:postWidth L m<postWidth L k:=(add_lt_add_iff_left _).1 (eq ▸ lt)
      exact lt_of_not_ge fun no=>h.not_ge (postWidth_mono L no)
    rw [eq]
    exact (add_le_add_iff_left _).2 (postWidth_mono L (by omega))
end PostNested

noncomputable def postDemand (n q:ℕ) (D:PosDemand n q): (m:ℕ)→PosDemand n (q+m+3)
  | 0=>p3Demand n q D
  | m+1=>appendTwoDemand n (q+m+3) (postDemand n q D m)

theorem postTuple_sat (hn:2≤n) (T:PostNested R n q D m x z):
    ∃ u:Fin (q+m+3+1)→O,SatPos R n (q+m+3) (postDemand n q D m) u∧u 0=x∧u (Fin.last (q+m+3))=z:=by
  induction m generalizing z with
  | zero=>obtain ⟨y,U⟩:=T;exact p3Tuple_sat hn U
  | succ m ih=>
    obtain ⟨y,U,yz,two⟩:=T
    obtain ⟨u,us,ux,uy⟩:=ih U
    obtain ⟨v,vs,vx,vz⟩:=append_two_sat_keep us (uy.symm ▸ yz) (ux.symm ▸ two)
    exact ⟨v,vs,vx.trans ux,vz⟩

theorem postTuple_decode (hn:2≤n) {u:Fin (q+m+3+1)→O}
    (T:SatPos R n (q+m+3) (postDemand n q D m) u):
    PostNested R n q D m (u 0) (u (Fin.last (q+m+3))):=by
  induction m with
  | zero=>exact p3Tuple_decode hn T
  | succ m ih=>
    obtain ⟨v,vs,vx,vy,two⟩:=append_two_decode_keep hn T
    exact ⟨v (Fin.last (q+m+3)),vx ▸ ih vs,vy,vx ▸ two⟩

def PostGlued (R:Rows) (n q p:ℕ) (D:PosDemand n q) (E:PosDemand n p) (m:ℕ) (x z t:O):Prop:=
  PostNested R n q D m x z∧(∃ u:Fin (p+1)→O,SatPos R n p E u∧u 0=z∧u (Fin.last p)=t)∧R 1 x t
theorem PostGlued.bounds (T:PostGlued R n q p D E m x z t):x < z∧z≤t:=by
  obtain ⟨F,⟨u,us,uz,ut⟩,_⟩:=T
  exact ⟨F.bounds,by rw [←uz,←ut];exact us.1.monotone (Fin.zero_le _)⟩

noncomputable def postGlueDemand (n q p:ℕ) (D:PosDemand n q) (E:PosDemand n p) (m:ℕ):PosDemand n (q+m+3+p):=
  spliceDemand n (q+m+1) p (postDemand n q D m) E

theorem post_glueSat (hn:2≤n) (T:PostGlued R n q p D E m x z t):
    ∃ u:Fin (q+m+3+p+1)→O,SatPos R n (q+m+3+p) (postGlueDemand n q p D E m) u∧u (Fin.last (q+m+3+p))=t:=by
  obtain ⟨fork,⟨r,rs,rz,rt⟩,one⟩:=T
  obtain ⟨l,ls,lx,lz⟩:=postTuple_sat hn fork
  obtain ⟨u,us,ut⟩:=splice_sat ls rs (lz.trans rz.symm) (lx.symm ▸ rt.symm ▸ one)
  exact ⟨u,us,ut.trans rt⟩

theorem post_glueDecode (hn:2≤n) {u:Fin (q+m+3+p+1)→O}
    (sat:SatPos R n (q+m+3+p) (postGlueDemand n q p D E m) u):
    ∃ x z,PostGlued R n q p D E m x z (u (Fin.last (q+m+3+p))):=by
  obtain ⟨l,r,ls,rs,eq,last,one⟩:=splice_decode (by omega) sat
  exact ⟨l 0,l (Fin.last (q+m+3)),postTuple_decode hn ls,⟨r,rs,eq.symm,last⟩,last ▸ one⟩

theorem post_glued_value (hn:2≤n) (H:∃ x z t,PostGlued R n q p D E m x z t):
    ∃ v∈PosMinSet R n,(∃ x z,PostGlued R n q p D E m x z v)∧∀ x z t,PostGlued R n q p D E m x z t→v≤t:=by
  let V:Set O:={t|∃ x z,PostGlued R n q p D E m x z t}
  have ne:V.Nonempty:=by obtain ⟨x,z,t,h⟩:=H;exact ⟨t,x,z,h⟩
  have least:∀ x z t,PostGlued R n q p D E m x z t→sInf V≤t:=fun x z t h=>csInf_le' ⟨x,z,h⟩
  refine ⟨sInf V,⟨q+m+3+p,postGlueDemand n q p D E m,?_,?_⟩,csInf_mem ne,least⟩
  · obtain ⟨x,z,T⟩:∃ x z,PostGlued R n q p D E m x z (sInf V):=csInf_mem ne
    exact post_glueSat hn T
  · intro u sat
    obtain ⟨x,z,T⟩:=post_glueDecode hn sat
    exact least _ _ _ T

#print axioms post_glued_value
#print axioms PostNested.postAt
#print axioms PostNested.final_lower
#print axioms postTuple_sat
#print axioms postTuple_decode
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
