import LogicUnity.CrossRepo.DotWalls3EpsilonRoofPostGeometry
namespace LogicUnity.CrossRepo.DotWalls3EpsilonRoof
open Ordinal OriginalProblems.Patterns Proofs.N27 Proofs.N61
open RnGeneralCarlsonRecurrence RoadWalls3EpsLaw
open scoped Ordinal
variable {R:Rows} {n m k l:ℕ} {L H A P:O}
def PostAt (R:Rows) (k:ℕ) (x:O):Prop:=
  ∃ y z,x < y∧y < z∧R 2 x y∧R 1 y z∧∃ f:Fin k→O,StrictMono f∧∀ i,z < f i∧R 2 x (f i)

namespace PostAt
theorem mono {x:O} (kl:k≤l) (F:PostAt R l x):PostAt R k x:=by
  obtain ⟨y,z,xy,yz,two,one,f,fm,fr⟩:=F
  exact ⟨y,z,xy,yz,two,one,fun i=>f (Fin.castLE kl i),fun i j ij=>fm (by exact ij),fun i=>fr _⟩
theorem p3 {x:O} (F:PostAt R k x):HasP3 R x:=by
  obtain ⟨y,z,xy,yz,two,one,_⟩:=F;exact ⟨y,z,xy,yz,two,one⟩
theorem down_period (B:StrictPeriod R n L H P) (j:ℕ) {x:O}
    (F:PostAt R k (P*(j:O)+x)):PostAt R k x:=by
  obtain ⟨y,z,xy,yz,two,one,f,fm,fr⟩:=F
  let Z:=P*(j:O)
  have ey:Z+(y-Z)=y:=Ordinal.add_sub_cancel_of_le (le_self_add.trans xy.le)
  have ez:Z+(z-Z)=z:=Ordinal.add_sub_cancel_of_le (le_self_add.trans (xy.trans yz).le)
  have ef:∀ i,Z+(f i-Z)=f i:=fun i=>Ordinal.add_sub_cancel_of_le (le_self_add.trans (xy.trans (yz.trans (fr i).1)).le)
  have xy':x < y-Z:=(add_lt_add_iff_left _).1 (by rwa [ey])
  have yz':y-Z < z-Z:=(add_lt_add_iff_left _).1 (by rwa [ey,ez])
  refine ⟨y-Z,z-Z,xy',yz',(B.shift_mul j xy'.le (by decide) B.base.hn).1 (by rwa [ey]),
    (B.shift_mul j yz'.le le_rfl B.base.n1).1 (by rwa [ey,ez]),
    fun i=>f i-Z,fun i k ik=>(add_lt_add_iff_left _).1 (by rw [ef,ef];exact fm ik),?_⟩
  intro i
  have zf:z-Z < f i-Z:=(add_lt_add_iff_left _).1 (by rw [ez,ef];exact (fr i).1)
  exact ⟨zf,(B.shift_mul j (xy'.trans (yz'.trans zf)).le (by decide) B.base.hn).1 (by rw [ef];exact (fr i).2)⟩
end PostAt

namespace FullPost
theorem p3_fixed (F:FullPost R n L H A m) {y z:O} (ay:A < y) (yz:y < z) (two:R 2 A y) (one:R 1 y z):
    y=A+L*ω∧z=A+postWidth L 0:=by
  have B:=F.geometry.peak
  have ym:y=A+L*ω:=by
    rcases lt_trichotomy y (A+L*ω) with low|eq|high
    · obtain ⟨a,ea⟩:=exists_add_of_le ay.le
      have ap:0 < a:=by simpa [ea] using ay
      have al:a < L*ω:=(add_lt_add_iff_left _).1 (ea ▸ low)
      obtain ⟨k,kp,ee⟩:=B.only_below ap al (ea ▸ two)
      have yk:y=A+L*(k:O):=by rw [ea,ee]
      exact False.elim (B.cap_dead kp (yk ▸ yz) (yk ▸ one))
    · exact eq
    · have yc:A+postWidth L 0≤y:=by simpa [postWidth,←add_assoc] using Order.add_one_le_of_lt high
      rcases yc.lt_or_eq with lt|eq
      · have ycap:y≤A+postWidth L m:=by
          by_contra! no
          obtain ⟨a,ea⟩:=exists_add_of_le ay.le
          have wide:postWidth L m < a:=(add_lt_add_iff_left _).1 (ea ▸ no)
          exact F.full.noafter a wide (ea ▸ two)
        obtain ⟨k,kp,km,ee⟩:=F.geometry.after_targets lt ycap two
        exact False.elim ((F.geometry.stems k km).outside y ay ee.le z (ee ▸ yz) one)
      · have rel:=RnAllRowCore313.strict_row_target_isLimit B.base.hR B.base.hn le_rfl B.base.hn ay two
        rw [←eq] at rel
        exact False.elim (Order.not_isSuccLimit_succ (A+L*ω) (by simpa [postWidth,←add_assoc,Order.succ_eq_add_one] using rel))
  have zc:z=A+postWidth L 0:=by
    have ml:A+L*ω < z:=ym ▸ yz
    refine le_antisymm ?_ (by simpa [postWidth,←add_assoc] using Order.add_one_le_of_lt ml)
    by_contra! high
    exact B.M_sharp (by simpa [postWidth,←add_assoc] using high) (ym ▸ one)
  exact ⟨ym,zc⟩

theorem no_more (F:FullPost R n L H A m):¬PostAt R (m+1) A:=by
  classical
  rintro ⟨y,z,ay,yz,two,one,f,fm,fr⟩
  obtain ⟨ym,zc⟩:=F.p3_fixed ay yz two one
  have ex:∀ i:Fin (m+1),∃ k:ℕ,0 < k∧k≤m∧f i=A+postWidth L k:=by
    intro i
    have cap:f i≤A+postWidth L m:=by
      by_contra! no
      obtain ⟨a,ea⟩:=exists_add_of_le ((ay.trans yz).trans (fr i).1).le
      exact F.full.noafter a ((add_lt_add_iff_left _).1 (ea ▸ no)) (ea ▸ (fr i).2)
    exact F.geometry.after_targets (zc ▸ (fr i).1) cap (fr i).2
  choose k kp km eq using ex
  let g:Fin (m+1)→Fin m:=fun i=>⟨k i-1,by have :=kp i;have :=km i;omega⟩
  have gi:Function.Injective g:=by
    intro i j h
    have e:k i-1=k j-1:=congrArg Fin.val h
    have h':k i=k j:=by have :=kp i;have :=kp j;omega
    exact fm.injective (by rw [eq,eq,h'])
  have con:=Fintype.card_le_of_injective g gi
  simp at con
end FullPost

#print axioms FullPost.p3_fixed
#print axioms FullPost.no_more
end LogicUnity.CrossRepo.DotWalls3EpsilonRoof
