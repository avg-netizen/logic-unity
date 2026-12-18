import LogicUnity.CrossRepo.DotWilkenHeightUpPrep
import LogicUnity.CrossRepo.RnCarlson2016BasicLemmas

namespace LogicUnity.CrossRepo.DotWilkenHeight
open Ordinal OriginalProblems.Patterns
open scoped Ordinal
open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one grid_mono on_grid)
open RnKappaRecursion RnCarlsonIncompressible RnCarlsonRow2Recurrence
open RnCarlson2016BasicLemmas (CofinalCovers SetCoversFixed)

theorem pin_eq_baseOf {k v x : O} (kp : 0<k) (vd : k∣v) (vx : v≤x) :
    pin v k x=baseOf k x := by
  obtain ⟨i,e⟩ := on_grid kp (dvd_zero _) vd zero_le
  simp only [zero_add] at e
  have H := slot_split (k:=k) vx
  let r := rem v k x
  have j : v+k*slot v k x=k*(i+slot v k x) := by rw [e,mul_add]
  change pin v k x+r=x at H
  change pin v k x=k*(i+slot v k x) at j
  calc
    pin v k x = k*(i+slot v k x) := j
    _ = baseOf k (k*(i+slot v k x)+r) := (baseOf_mul_add kp (i+slot v k x) r (rem_lt (v:=v) (x:=x) kp)).1.symm
    _ = baseOf k x := congrArg (baseOf k) (j ▸ H)

theorem native_grid_limit {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJ rows α ξ)
    (r : rows 1 (liftChart rows α (nuVal rows α ξ) a) (liftChart rows α (nuVal rows α ξ) b)) :
    Order.IsSuccLimit (liftChart rows α (nuVal rows α ξ) a) := by
  let v := nuVal rows α ξ
  let l := liftChart rows α v
  have va : v<l a := (chart_zero rows hR).symm.trans_lt ((chart_strictMono hR aa ep) pa)
  refine Order.isSuccLimit_iff_of_orderBot.2 ⟨(zero_le.trans_lt va).ne',?_⟩
  intro x hx
  obtain ⟨q,lo,hi⟩ := native_grid_cofinal hR aa ep ξμ pa ab bJ r x hx.1
  exact (hx.2 lo hi).elim

/-- Carlson's normalization on a cofinal family of covers of one fixed
native template, already expressed in relative-chart grid coordinates.
The small residual palette is uniform, including for arbitrarily many
different cofinal placements of the moving finite block. -/
theorem native_uniform_envelopes {rows : Rows} (hR : presents (·≤2) false rows)
    {α ξ a b : O} (aa : α<A) (ep : (ω:O)^α=α) (ξμ : ξ≤muVal rows α)
    (pa : 0<a) (ab : a<b) (bJ : liftChart rows α (nuVal rows α ξ) b∈blockJ rows α ξ)
    (r : rows 1 (liftChart rows α (nuVal rows α ξ) a) (liftChart rows α (nuVal rows α ξ) b))
    {X Y : Finset O} (xa : ∀ x∈X,x<liftChart rows α (nuVal rows α ξ) a)
    (cof : CofinalCovers rows X Y (liftChart rows α (nuVal rows α ξ) a)) :
    ∃ W : Finset O, 0∈W ∧ (∀ w∈W,w<kappaVal rows α) ∧
      ∀ u<liftChart rows α (nuVal rows α ξ) a, ∃ M : Finset O,
        M.card≤Y.card ∧
        (∀ p∈M, u<p ∧ nuVal rows α ξ≤p ∧ p<liftChart rows α (nuVal rows α ξ) a ∧
          kappaVal rows α∣p) ∧
        ∃ f : O→O, IsCovering rows (X∪Y) f ∧ (∀ x∈X,f x=x) ∧
          ∀ y∈Y,f y∈rectangle M W := by
  classical
  let v := nuVal rows α ξ
  let k := kappaVal rows α
  let l := liftChart rows α v
  have m := chart_strictMono (v:=v) hR aa ep
  have va : v<l a := (chart_zero rows hR).symm.trans_lt (m pa)
  have al := native_grid_limit hR aa ep ξμ pa ab bJ r
  obtain ⟨a1,ai⟩ := admissible_epsilon ep
  have kp := zero_lt_one.trans (native_kappa_gt_one hR aa ep)
  have vd := (nuVal_mem_nuSet hR a1 aa ai ξμ).2.1
  have sap : 0<l a := zero_le.trans_lt va
  have xs : X.sup id<l a := (Finset.sup_lt_iff sap).2 xa
  let B : Set (Finset O) := {Z | (∀ z∈Z, v≤z ∧ z<l a) ∧ SetCoversFixed rows X Y Z}
  have coB (u : O) (ul : u<l a) : ∃ Z∈B,∀ z∈Z,u≤z := by
    obtain ⟨Z,bd,h⟩ := cof (max u v) (max_lt ul va)
    exact ⟨Z,⟨fun z hz=>⟨(le_max_right _ _).trans (bd z hz).1.le,(bd z hz).2⟩,h⟩,
      fun z hz=>(le_max_left _ _).trans (bd z hz).1.le⟩
  have bcard (Z : Finset O) (hZ : Z∈B) : Z.card=Y.card := by
    obtain ⟨f,hf,rfl⟩ := hZ.2
    exact Alexander313.Carlson.card_image_of_mono _ _
      (fun x hx y hy q=>hf.1.1 _ (Finset.mem_union_right _ hx) _ (Finset.mem_union_right _ hy) q)
  obtain ⟨q,ql,qu⟩ := native_grid_cofinal hR aa ep ξμ pa ab bJ r _ xs
  have qd : k∣v+k*q := dvd_add vd (dvd_mul_right _ _)
  obtain ⟨W,B',_,w0,wk,sub,coB',replace⟩ := lemma_2_3 hR a1 aa ai al qu qd
    (X:=X) (fun x hx=>(Finset.le_sup (f:=id) hx).trans_lt ql) coB bcard
  refine ⟨W,w0,wk,?_⟩
  intro u ul
  obtain ⟨j,jl,ju⟩ := native_grid_cofinal hR aa ep ξμ pa ab bJ r _ (max_lt ul qu)
  let c := v+k*j
  obtain ⟨Z,zB,zlo⟩ := coB' c ju
  let M := baseSet k Z
  have ZB := sub zB
  have pLo (p : O) (hp : p∈M) : c≤p := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    rw [←pin_eq_baseOf kp vd ((ZB.1 z hz).1)]
    exact dvd_le_pin kp vd (dvd_add vd (dvd_mul_right _ _)) le_self_add (zlo z hz)
  have pUpper (p : O) (hp : p∈M) : p<l a := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    exact (baseOf_le k z).trans_lt (ZB.1 z hz).2
  have dV : ∀ p∈M, k∣p := by
    intro p hp
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hp
    exact dvd_mul_right _ _
  refine ⟨M,Finset.card_image_le.trans (bcard Z ZB).le,
    fun p hp=>⟨((le_max_left _ _).trans_lt jl).trans_le (pLo p hp),
      le_self_add.trans (pLo p hp),pUpper p hp,dV p hp⟩,?_⟩
  obtain ⟨f,F,fX,fZ⟩ := replace Z zB
  obtain ⟨g,G,gZ⟩ := ZB.2
  have img : (X∪Y).image g⊆X∪Z := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    rcases Finset.mem_union.mp hx with hx|hy
    · rw [G.2 x hx]
      exact Finset.mem_union_left _ hx
    · exact Finset.mem_union_right _ (gZ ▸ Finset.mem_image_of_mem _ hy)
  refine ⟨f ∘ g,G.1.comp (F.mono_set img),fun x hx=>by simp [G.2 x hx,fX x hx],?_⟩
  intro y hy
  have gz : g y∈Z := gZ ▸ Finset.mem_image_of_mem _ hy
  have qout := fZ _ (Finset.mem_union_right _ gz)
  rcases Finset.mem_union.mp qout with hx|ht
  · have cxy : f (g y)<g y := ((Finset.le_sup (f:=id) hx).trans_lt ql).trans_le
      ((le_max_right _ _).trans (jl.le.trans (zlo _ gz)))
    have bad := F.1 (f (g y)) (Finset.mem_union_left _ hx) (g y) (Finset.mem_union_right _ gz) cxy
    rw [fX _ hx] at bad
    exact False.elim bad.false
  · obtain ⟨p,hp⟩ := Finset.mem_biUnion.mp ht
    obtain ⟨w,hw,e⟩ := Finset.mem_image.mp hp.2
    exact mem_rectangle.mpr ⟨p,hp.1,w,hw,e⟩

set_option pp.fullNames true in
#print axioms native_uniform_envelopes
end LogicUnity.CrossRepo.DotWilkenHeight
