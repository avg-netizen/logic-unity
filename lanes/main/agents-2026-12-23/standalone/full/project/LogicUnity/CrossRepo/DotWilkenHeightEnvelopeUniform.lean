-- Origin: logic-unity, module LogicUnity.CrossRepo.DotWilkenHeightEnvelopeUniform; 81 of 102 lines, cut by cut.py.
-- Author: Dot (by the name of the module), filed by Claude Fable 5.2.
import LogicUnity.CrossRepo.DotWilkenHeightLocal

/-! # DotWilkenHeightEnvelopeUniform

7 of the 7 declarations of the library file are kept. Used by other files, or end theorems, in the namespace LogicUnity.CrossRepo.DotWilkenHeight:
`rectangle`, `mem_rectangle`, `rectangle_card`, `RigidPalette`, `exists_rigid_palette`,
`rigid_union_rectangle`, `rectangle_lt_grid`.
-/

namespace LogicUnity.CrossRepo.DotWilkenHeight

open Ordinal OriginalProblems.Patterns

open scoped Ordinal

open DotAnswerCoreWall (O A admissible_epsilon native_kappa_gt_one grid_mono)

open RnKappaRecursion RnCarlsonIncompressible

noncomputable def rectangle (M W : Finset O) : Finset O :=
  (M.product W).image fun (p : O × O)=>p.1+p.2

theorem mem_rectangle {M W : Finset O} {z : O} :
    z∈rectangle M W ↔ ∃ p∈M,∃ r∈W,p+r=z := by
  simp only [rectangle,Finset.mem_image,Prod.exists]
  constructor
  · rintro ⟨p,r,hp,e⟩
    exact ⟨p,(Finset.mem_product.mp hp).1,r,(Finset.mem_product.mp hp).2,e⟩
  · rintro ⟨p,mp,r,mr,e⟩
    exact ⟨p,r,Finset.mem_product.mpr ⟨mp,mr⟩,e⟩

theorem rectangle_card (M W : Finset O) : (rectangle M W).card ≤ M.card*W.card := by
  rw [←Finset.card_product]
  exact Finset.card_image_le

structure RigidPalette (rows : Rows) (α : O) (R W : Finset O) : Prop where
  zero_mem : 0∈W
  small : ∀ w∈W,w<kappaVal rows α
  witnesses : ∀ r∈R, ∃ T : Finset O, T⊆W ∧ IsIncompressible rows T ∧ r∈T ∧
    kappaVal rows (kIndex r)∈T ∧ ∀ t∈T,kIndex t≤kIndex r ∧ t<kappaVal rows α

theorem exists_rigid_palette {rows : Rows} (hR : presents (·≤2) false rows)
    {α : O} (aa : α<A) {R : Finset O} (bound : ∀ r∈R,r<kappaVal rows α)
    (kp : 0<kappaVal rows α) : ∃ W : Finset O, RigidPalette rows α R W := by
  classical
  choose T hT using fun r (hr : r∈R)=>residue_witness hR aa (bound r hr)
  let W := insert 0 (R.attach.biUnion fun r=>T r.1 r.2)
  refine ⟨W,⟨Finset.mem_insert_self _ _,?_,?_⟩⟩
  · intro w hw
    rcases Finset.mem_insert.mp hw with rfl|m
    · exact kp
    · obtain ⟨r,_,hw⟩ := Finset.mem_biUnion.mp m
      exact ((hT r.1 r.2).2.2.2 _ hw).2
  · intro r hr
    have h := hT r hr
    refine ⟨T r hr,fun x hx=>Finset.mem_insert_of_mem
      (Finset.mem_biUnion.mpr ⟨⟨r,hr⟩,Finset.mem_attach _ _,hx⟩),h.1,h.2.1,h.2.2.1,h.2.2.2⟩

theorem rigid_union_rectangle {rows : Rows} (hR : presents (·≤2) false rows)
    {α v : O} (aa : α<A) (ep : (ω:O)^α=α) (vd : kappaVal rows α∣v)
    {R W Z X Y : Finset O} (P : RigidPalette rows α R W)
    (L : LocallyRigid rows v (kappaVal rows α) Z X) (Yv : ∀ y∈Y,v≤y)
    (Yr : ∀ y∈Y,rem v (kappaVal rows α) y∈R) :
    LocallyRigid rows v (kappaVal rows α)
      (Z∪rectangle (Y.image (pin v (kappaVal rows α))) W) (X∪Y) := by
  classical
  let k := kappaVal rows α
  let p := pin v k
  let T := rectangle (Y.image p) W
  have incl : Z⊆Z∪T := fun z hz=>Finset.mem_union_left _ hz
  have pinY (y : O) (hy : y∈Y) : p y∈T := mem_rectangle.mpr
    ⟨p y,Finset.mem_image_of_mem _ hy,0,P.zero_mem,add_zero _⟩
  have memY (y : O) (hy : y∈Y) : y∈T := by
    obtain ⟨S,sub,_,hr,_,_⟩ := P.witnesses _ (Yr y hy)
    exact mem_rectangle.mpr ⟨p y,Finset.mem_image_of_mem _ hy,_,sub hr,slot_split (Yv y hy)⟩
  refine ⟨incl L.base,?_,?_,?_⟩
  · intro x hx
    exact (Finset.mem_union.mp hx).elim (fun h=>incl (L.contain h))
      (fun h=>Finset.mem_union_right _ (memY x h))
  · intro x hx
    exact (Finset.mem_union.mp hx).elim (fun h=>incl (L.pin_in x h))
      (fun h=>Finset.mem_union_right _ (pinY x h))
  · intro f hfd hd x hx
    rcases Finset.mem_union.mp hx with hx|hy
    · exact L.fixedIndex f (hfd.mono_set incl) (fun _ h=>hd _ (Finset.mem_union_left _ h)) _ hx
    · obtain ⟨S,sub,inc,rm,anchor,bnd⟩ := P.witnesses _ (Yr x hy)
      have sub' : insert (p x) (S.image (p x+·)) ⊆ Z∪T := by
        intro w hw
        apply Finset.mem_union_right _
        rcases Finset.mem_insert.mp hw with rfl|hw
        · exact pinY _ hy
        · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hw
          exact mem_rectangle.mpr ⟨_,Finset.mem_image_of_mem _ hy,t,sub ht,rfl⟩
      have h := residue_witness_rigid hR aa ep inc rm anchor bnd (pin_dvd vd) (hd _ hx) (hfd.mono_set sub')
      rwa [slot_split (Yv x hy)] at h

theorem rectangle_lt_grid {k v q : O} (kp : 0<k) {M W : Finset O}
    (small : ∀ w∈W,w<k) (anchors : ∀ p∈M,∃ j<q,p=v+k*j) :
    ∀ z∈rectangle M W,z<v+k*q := by
  intro z hz
  obtain ⟨p,hp,w,hw,rfl⟩ := mem_rectangle.mp hz
  obtain ⟨i,iq,rfl⟩ := anchors p hp
  have h : v+k*i+w<v+k*(i+1) := by
    rw [mul_add_one,←add_assoc]
    exact (add_lt_add_iff_left _).mpr (small _ hw)
  exact h.trans_le ((grid_mono kp v).monotone (Order.add_one_le_of_lt iq))

end LogicUnity.CrossRepo.DotWilkenHeight
