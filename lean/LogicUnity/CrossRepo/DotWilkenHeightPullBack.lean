import LogicUnity.CrossRepo.DotWilkenHeightNativeGeometry
namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one on_grid Pull rel1 rel2)
open RnKappaRecursion RnCarlsonRow2Recurrence RnCarlsonIncompressible
open RnCarlson2016BasicLemmasDeferred
open RnCarlson2016Part1Sec2 (IsRhoClosed)

theorem native_pull_projects {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJ rows α ξ)
    (r : rows 1 (liftChart rows α (nuVal rows α ξ) a) (liftChart rows α (nuVal rows α ξ) b))
    (H : BelowAgreement rows α (nuVal rows α ξ) b)
    {side : O → O → Prop} {nativeSide : O → O → Prop}
    (P : ∀ X Y : Finset O, (∀ x∈X,x<liftChart rows α (nuVal rows α ξ) a) →
        (∀ y∈Y,liftChart rows α (nuVal rows α ξ) a≤y ∧ y<liftChart rows α (nuVal rows α ξ) b) →
        ∃ f : O→O, CoversFixed rows X Y f ∧
          (∀ x∈X,∀ y∈Y,x<f y) ∧ (∀ y∈Y,f y<liftChart rows α (nuVal rows α ξ) a) ∧
          ∀ y∈Y,nativeSide y (f y))
    (transfer : ∀ y z t, a≤y → y<b → 0<z → z<a →
      (α∣y → liftChart rows α (nuVal rows α ξ) z=t) →
      nativeSide (liftChart rows α (nuVal rows α ξ) y) t → side y z) :
    Pull α (rel1 α) (rel2 α) a b side := by
  classical
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let lift := liftChart rows α v
  have m := chart_strictMono (v:=v) hR aa ep
  have vz : lift 0=v := chart_zero rows hR
  have va : v<lift a := vz ▸ m pa
  have vl : v<lift b := va.trans (m ab)
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have ap := zero_lt_one.trans a1
  have vd : k∣v := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have ad : α∣a := native_strict_chart_source hR aa ep ab r vd
  intro X Y xa yb cl
  let T := X∪Y
  have Tb (x : O) (hx : x∈T) : x<b := by
    rcases Finset.mem_union.mp hx with hx|hy
    · exact (xa x hx).trans ab
    · exact (yb x hy).2
  have xaSup : lift (X.sup id)<lift a := m ((Finset.sup_lt_iff pa).mpr xa)
  obtain ⟨q,hq₁,hq₂⟩ := native_grid_cofinal hR aa ep ξμ pa ab bJ r _ xaSup
  let w := v+k*q
  have vc : v≤w := le_self_add
  have wlt : w<lift a := hq₂
  have bcut : lift b=v+k*(b/α)+kappaVal rows (b%α) := rfl
  obtain ⟨Z,F,Zok⟩ := finite_local_completion hR aa ep (Ordinal.mod_lt b ap.ne') vd
    (X:=T.image lift) (by
      intro x hx; obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hx
      exact ⟨chart_base_le rows α v z,(m (Tb z hz)).trans_eq bcut⟩) (vl.trans_eq bcut)
  have ZZ (z : O) (hz : z∈Z) : v≤z ∧ z<lift b :=
    ⟨(Zok z hz).1,(Zok z hz).2.trans_eq bcut.symm⟩
  let lo := insert w (Z.filter (· < lift a))
  let hi := Z.filter (lift a ≤ ·)
  have zz : Z ⊆ lo∪hi := by
    intro z hz
    rcases lt_or_ge z (lift a) with zl|zu
    · exact Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hz,zl⟩))
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hz,zu⟩)
  have zw : ∀ z∈lo, z<lift a := by
    intro z hz
    rcases Finset.mem_insert.mp hz with e|hz
    · exact e ▸ wlt
    · exact (Finset.mem_filter.mp hz).2
  obtain ⟨f,FC,sep,fb,fs⟩ := P lo hi zw
    (fun y hy => ⟨(Finset.mem_filter.mp hy).2,(ZZ y (Finset.mem_filter.mp hy).1).2⟩)
  have ZJ (x : O) (hx : x∈Z) : x∈blockJ rows α ξ := ⟨(ZZ x hx).1,(ZZ x hx).2.le.trans bJ.2⟩
  have fc : IsCovering rows Z f := by
    exact ⟨fun x hx y hy => FC.1.1 x (zz hx) y (zz hy),
      fun x hx y hy => FC.1.2.1 x (zz hx) y (zz hy),
      fun x hx y hy => FC.1.2.2 x (zz hx) y (zz hy)⟩
  have fv : f v=v := FC.2 _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨F.base,va⟩))
  have under (z : O) (hz : z∈Z) : f z<lift a := by
    rcases Finset.mem_union.mp (zz hz) with l|u
    · rw [FC.2 z l]; exact zw z l
    · exact fb z u
  obtain ⟨G,gBound⟩ := project_native_cover hR aa ep ξμ cl Tb H F ZJ fc fv
    (fun z hz => (under z hz).trans (m ab))
  let g := pullRelative rows α v f
  have put (z : O) (hz : z∈T) : lift z∈Z := F.contain (Finset.mem_image_of_mem _ hz)
  have lowFix (z : O) (hz : z∈X) : g z=z := by
    have pos : rhoPin α z≤z := le_self_add.trans_eq (rhoPin_split α z)
    have pin_in := put _ (rhoPin_mem ap cl (Finset.mem_union_left _ hz))
    have fix := FC.2 _ (Finset.mem_insert_of_mem (Finset.mem_filter.mpr
      ⟨pin_in,m (pos.trans_lt (xa z hz))⟩))
    exact relative_project_fixed hR aa ep fix
  have pinY (y : O) (hy : y∈Y) : a≤rhoPin α y := by
    obtain ⟨q,e⟩ := ad
    exact e ▸ (mul_le_mul_iff_right₀ ap).2 ((Ordinal.mul_le_iff_le_div ap.ne').1
      (e ▸ (yb y hy).1))
  have hiY (y : O) (hy : y∈Y) : lift y∈hi :=
    Finset.mem_filter.mpr ⟨put _ (Finset.mem_union_right _ hy),m.monotone (yb y hy).1⟩
  have gy (y : O) (hy : y∈Y) : g y<a :=
    m.lt_iff_lt.mp ((gBound y (Finset.mem_union_right _ hy)).trans_lt (fb _ (hiY y hy)))
  have boundHi (y : O) (hy : y∈Y) : w<lift (g y) := by
    have py := put _ (rhoPin_mem ap cl (Finset.mem_union_right _ hy))
    have pyH : lift (rhoPin α y) ∈ hi := Finset.mem_filter.mpr ⟨py,m.monotone (pinY y hy)⟩
    have force := sep w (Finset.mem_insert_self _ _) _ pyH
    have exactRoot (z : O) (hz : z∈hi) (d : k∣z) :
        k∣f z := by
      have src := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai ξμ).2
        ⟨ZJ z (Finset.mem_filter.mp hz).1,d⟩
      have out := fc.2.2 _ F.base _ (Finset.mem_filter.mp hz).1 src
      rw [fv] at out
      exact dvd_of_rowTwo_dvd hR a1 aa ai vd out
    have er := relative_project_root hR aa ep (f:=f) (x:=rhoPin α y)
      (dvd_mul_right _ _) (vc.trans force.le)
      (exactRoot _ pyH (chart_dvd hR ap vd (dvd_mul_right _ _))) vd
    have le : rhoPin α y ≤ y := le_self_add.trans_eq (rhoPin_split α y)
    have gle := G.2.1.1.monotoneOn (rhoPin_mem ap cl (Finset.mem_union_right _ hy))
      (Finset.mem_union_right _ hy) le
    exact force.trans_le (er.symm ▸ m.monotone gle)
  refine ⟨g,⟨G,lowFix⟩,?_,gy,?_⟩
  · intro x hx y hy
    exact m.lt_iff_lt.mp (((m.monotone (Finset.le_sup (f:=id) hx)).trans_lt hq₁).trans (boundHi y hy))
  · intro y hy
    exact transfer y (g y) (f (lift y)) (yb y hy).1 (yb y hy).2
      (m.lt_iff_lt.mp (((m.monotone zero_le).trans_lt hq₁).trans (boundHi y hy))) (gy y hy)
      (fun d => by
        have hj := hiY y hy
        have py := put _ (Finset.mem_union_right _ hy)
        have R := (rowTwo_nuVal_iff_mem_blockJ_dvd hR a1 aa ai ξμ).2
          ⟨ZJ _ py,chart_dvd hR ap vd d⟩
        have R' := fc.2.2 _ F.base _ py R
        rw [fv] at R'
        exact relative_project_root hR aa ep d
          (vc.trans (sep w (Finset.mem_insert_self _ _) _ hj).le)
          (dvd_of_rowTwo_dvd hR a1 aa ai vd R') vd) (fs _ (hiY y hy))


#print axioms native_pull_projects
end LogicUnity.CrossRepo.DotWilkenHeight
