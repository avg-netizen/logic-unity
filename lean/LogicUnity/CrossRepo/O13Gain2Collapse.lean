import LogicUnity.CrossRepo.O13Gain2Hier

/-! An ordinal-only upper calculus. Reflect every supported strictly smaller
price. The alphabet has old constants and one block of new epsilons. -/
namespace LogicUnity.CrossRepo.O13Gain2
open Ordinal Order O6Gain2
open scoped Ordinal
noncomputable abbrev Ω : O := ω₁
noncomputable def band (i : O) : O := ε_ (Ω+i)
variable {a b t u i x : O}

theorem omegaPow (h : x < Ω) : ω ^ x < Ω := by
  apply Cardinal.lt_omega_iff_card_lt.mpr
  apply (card_opow_le ..).trans_lt
  exact max_lt (Cardinal.lt_aleph_one_iff.mpr le_rfl) (max_lt
    (Cardinal.lt_omega_iff_card_lt.mp omega0_lt_omega_one) (Cardinal.lt_omega_iff_card_lt.mp h))

theorem omegaSucc (h : x < Ω) : x+1 < Ω :=
  isPrincipal_add_omega 1 h (one_lt_omega0.trans omega0_lt_omega_one)

theorem bandNormal : Order.IsNormal band := by
  exact (show Order.IsNormal epsilon from isNormal_veblen _).comp (isNormal_add_right Ω)

theorem bandE (i) : E (band i) := omega0_opow_epsilon _

theorem bandHigh (i) : Ω ≤ band i := le_self_add.trans
  ((show Order.IsNormal epsilon from isNormal_veblen _).strictMono.id_le _)

inductive Hull (a : O) : O → Prop
  | old {x : O} : x < a → Hull a x
  | top : Hull a Ω
  | new {i : O} : i < a → Hull a (band i)
  | add {x y : O} : Hull a x → Hull a y → Hull a (x+y)
  | exp {x : O} : Hull a x → Hull a (ω^x)

theorem Hull.up (d : Hull a t) (h : a ≤ b) : Hull b t := by
  induction d with
  | old l => exact .old (l.trans_le h)
  | top => exact .top
  | new l => exact .new (l.trans_le h)
  | add _ _ r s => exact .add r s
  | exp _ r => exact .exp r

private theorem finiteSupport {f : ℕ → O} (m : Monotone f) (d : Hull (⨆ n, f n) t) :
    ∃ n, Hull (f n) t := by
  induction d with
  | old l => obtain ⟨n,k⟩ := Ordinal.lt_iSup_iff.mp l; exact ⟨n,.old k⟩
  | top => exact ⟨0,.top⟩
  | new l => obtain ⟨n,k⟩ := Ordinal.lt_iSup_iff.mp l; exact ⟨n,.new k⟩
  | add _ _ r s =>
    obtain ⟨j,h⟩ := r; obtain ⟨k,g⟩ := s
    exact ⟨max j k,.add (h.up (m (le_max_left ..))) (g.up (m (le_max_right ..)))⟩
  | exp _ r => obtain ⟨j,h⟩ := r; exact ⟨j,.exp h⟩

private theorem smallHull (h : a < Ω) : Set.Countable {t | Hull a t} := by
  have c : Set.Countable (Set.Iio a) := by
    apply Set.countable_coe_iff.mp
    apply Cardinal.mk_le_aleph0_iff.mp
    rw [Cardinal.mk_Iio_ordinal,Cardinal.lift_le_aleph0]
    exact Cardinal.lt_aleph_one_iff.mp (Cardinal.lt_omega_iff_card_lt.mp h)
  let step (s : Set O) := s ∪ Set.image2 (·+·) s s ∪ (fun z => ω^z) '' s
  let f (n : ℕ) := step^[n] (Set.Iio a ∪ {Ω} ∪ band '' (Set.Iio a))
  have m : Monotone f := by
    apply monotone_nat_of_le_succ; intro n; unfold f; rw [Function.iterate_succ_apply']
    exact fun _ l => Or.inl (Or.inl l)
  have d (n) : (f n).Countable := by
    induction n with
    | zero => exact (c.union (Set.countable_singleton _)).union (c.image _)
    | succ n ih =>
      unfold f; rw [Function.iterate_succ_apply']; exact (ih.union (ih.image2 ih _)).union (ih.image _)
  apply (Set.countable_iUnion d).mono
  intro z hz; apply Set.mem_iUnion.mpr
  change Hull a z at hz
  induction hz with
  | old l => exact ⟨0,Or.inl (Or.inl l)⟩
  | top => exact ⟨0,Or.inl (Or.inr rfl)⟩
  | new l => exact ⟨0,Or.inr ⟨_,l,rfl⟩⟩
  | add _ _ r s =>
    obtain ⟨j,hj⟩ := r; obtain ⟨k,hk⟩ := s
    refine ⟨max j k+1,?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inl (Or.inr ⟨_,m (le_max_left j k) hj,_,m (le_max_right j k) hk,rfl⟩)
  | exp _ r =>
    obtain ⟨j,hj⟩ := r; refine ⟨j+1,?_⟩; unfold f; rw [Function.iterate_succ_apply']
    exact Or.inr ⟨_,hj,rfl⟩

/-- Closure test at cost t. Recursion decreases the candidate cap. -/
def Reflect (a t : O) : Prop := E a ∧ ∀ u < t, Hull a u → ∀ x < a,
  ∃ b, x < b ∧ ∃ _ : b < a, Reflect b u
termination_by a

theorem Reflect.e (r : Reflect a t) : E a := by rw [Reflect] at r; exact r.1

theorem Reflect.down (r : Reflect a t) (h : u ≤ t) : Reflect a u := by
  rw [Reflect] at r ⊢; exact ⟨r.1,fun _ k => r.2 _ (k.trans_le h)⟩

theorem Reflect.sub (r : Reflect a t) (h : u < t) (c : Hull a u) (l : x < a) :
    ∃ b, x < b ∧ b < a ∧ Reflect b u := by
  rw [Reflect] at r; obtain ⟨b,m,n,g⟩ := r.2 u h c x l; exact ⟨b,m,n,g⟩

private theorem existsCap (t : O) (x : O) (l : x < Ω) : ∃ a, x < a ∧ a < Ω ∧ Reflect a t := by
  induction t using WellFoundedLT.induction generalizing x with
  | ind t ih =>
    have step (y : Set.Iio Ω) : ∃ z : Set.Iio Ω, y.val < z.val ∧ ω^y.val ≤ z.val ∧
        ∀ u < t, Hull y.val u → ∃ b, y.val < b ∧ b < z.val ∧ Reflect b u := by
      let s := {u | Hull y.val u ∧ u < t}
      haveI : Countable s := ((smallHull y.2).mono (show s ⊆ _ from fun _ d => d.1)).to_subtype
      choose f hf using fun u : s => ih u.val u.2.2 y.val y.2
      let w := ⨆ u : s, f u+1
      have hw : w < Ω := Ordinal.iSup_lt_omega_one fun u => omegaSucc (hf u).2.1
      refine ⟨⟨max (ω^y.val+1) w,max_lt (omegaSucc (omegaPow y.2)) hw⟩,?_,?_,?_⟩
      · exact ((right_le_opow _ one_lt_omega0).trans_lt (lt_add_one _)).trans_le (le_max_left ..)
      · exact le_self_add.trans (le_max_left ..)
      intro u ut hu; let j : s := ⟨u,hu,ut⟩
      exact ⟨_,(hf j).1,(lt_add_one _).trans_le ((Ordinal.le_iSup (fun k => f k+1) j).trans
        (le_max_right ..)),(hf j).2.2⟩
    choose g hg using step
    let seq (n : ℕ) := g^[n] ⟨x,l⟩
    let f (n : ℕ) := (seq n).val
    have eq (n) : seq (n+1) = g (seq n) := Function.iterate_succ_apply' ..
    have m : StrictMono f := strictMono_nat_of_lt_succ fun n => by
      unfold f; rw [eq]; exact (hg _).1
    have low (n) : f n < ⨆ j, f j := (m (Nat.lt_succ_self n)).trans_le (Ordinal.le_iSup _ _)
    refine ⟨_,low 0,Ordinal.iSup_lt_omega_one (fun n => (seq n).2),?_⟩
    rw [Reflect]; constructor
    · refine le_antisymm ?_ (right_le_opow _ one_lt_omega0)
      rw [Order.IsNormal.map_iSup (isNormal_opow one_lt_omega0) Ordinal.bddAbove_of_small]
      apply Ordinal.iSup_le; intro n
      apply le_trans _ (low (n+1)).le; unfold f; rw [eq]; exact (hg _).2.1
    intro u ut c z za
    obtain ⟨j,r⟩ := finiteSupport m.monotone c
    obtain ⟨k,h⟩ := Ordinal.lt_iSup_iff.mp za
    let n := max j k
    obtain ⟨b,l',b',d⟩ := (hg (seq n)).2.2 u ut (r.up (m.monotone (le_max_left ..)))
    have bn : b < f (n+1) := by unfold f; rw [eq]; exact b'
    exact ⟨b,(h.trans_le (m.monotone (le_max_right ..))).trans l',bn.trans (low _),d⟩

noncomputable def psi (t x : O) := sInf {a | x < a ∧ Reflect a t}

theorem psiSpec (t : O) (l : x < Ω) : x < psi t x ∧ psi t x < Ω ∧ Reflect (psi t x) t := by
  obtain ⟨a,h,k,r⟩ := existsCap t x l
  have m : a ∈ {a | x < a ∧ Reflect a t} := ⟨h,r⟩
  have d := csInf_mem (Set.nonempty_of_mem m)
  exact ⟨d.1,(csInf_le (OrderBot.bddBelow _) m).trans_lt k,d.2⟩

#print axioms omegaPow
#print axioms omegaSucc
#print axioms bandNormal
#print axioms bandE
#print axioms bandHigh
#print axioms Hull.up
#print axioms Reflect.e
#print axioms Reflect.down
#print axioms Reflect.sub
#print axioms psiSpec
end LogicUnity.CrossRepo.O13Gain2
