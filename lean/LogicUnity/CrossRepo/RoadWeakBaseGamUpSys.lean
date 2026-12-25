import LogicUnity.CrossRepo.RoadWeakBaseGamUpBoxTop
import LogicUnity.CrossRepo.RoadWeakBaseGamUpBoxMg
import LogicUnity.CrossRepo.RoadWeakBaseGamUpEnd

/-!
# WEAK BASE, the well-order for the covering of all recognized tapes, upper side: the system of names, from Lemma 5

After `nt-order/PROOF.md`, section 4.
* `Dw 𝔐`: Lemma 5 for the good names, as a statement: W/t is good again, and its value is smaller.
* **`upSys`**: with sets of labels (`LS`) and Lemma 5, each model of RCA₀ has a system of names (`Gup.UpSys`).
* **`Uni.mg_nt_of_down`**: if each model of RCA₀ has sets of labels for which Lemma 5 holds, then RCA₀ derives mgSent ⟹ ntSent. `Uni.nt_iff_mg_of_down`: then both directions.

Not here: the sets of labels, and the proof of Lemma 5.
-/

namespace LogicUnity.CrossRepo.WeakBase.Gup.Box
open RCA0 Ktc
set_option autoImplicit false

/-- **Lemma 5 for the good names.** -/
def Dw (𝔐 : Model.{0}) [RCA0 𝔐] [LS 𝔐] : Prop := ∀ t W : 𝔐.N, Nt t → Q t W ≠ 0 → Nm W → cE (V (qq t W)) (V W) = .lt ∧ Nm (qq t W)
/-- **The system of names**, from Lemma 5. -/
noncomputable def upSys {𝔐 : Model.{0}} [RCA0 𝔐] [LS 𝔐] (d : Dw 𝔐) : Gup.UpSys 𝔐 where
  Nm := Nm
  sig_nm := sig_nm
  In t W := Q t W ≠ 0
  sig_in := by have := fn_Q (𝔐 := 𝔐); simp only [ne_eq]; rdd [this.app2]
  quo := qq
  fn_quo := fn_qq
  val := V
  fn_val := fn_V
  val_mg _ h := mg_V h
  W0 := top
  in_W0 _ h := mem_top h
  mem_quo _ _ _ o hs ht n m e := keep ht hs (o.elim (fun h => h ▸ ok_top) ok_nm) m n e
  first _ h c := nm_first h c
  down _ _ h _ n m := (d _ _ h m n).symm

end LogicUnity.CrossRepo.WeakBase.Gup.Box

namespace LogicUnity.CrossRepo.WeakBase.Uni
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn
set_option autoImplicit false
/-- **If each model of RCA₀ has sets of labels for which Lemma 5 holds, then RCA₀ derives mgSent ⟹ ntSent.** -/
theorem mg_nt_of_down (h : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], ∃ _ : Gup.Box.LS 𝔐, Gup.Box.Dw 𝔐) : Prv RCA (mgSent ⟹ ntSent) :=
  mg_nt_of_sys fun 𝔐 _ => (h 𝔐).elim fun _ d => ⟨Gup.Box.upSys d⟩
/-- With `nt_mg`: both directions. -/
theorem nt_iff_mg_of_down (h : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], ∃ _ : Gup.Box.LS 𝔐, Gup.Box.Dw 𝔐) : Prv RCA (ntSent ⟺ mgSent) :=
  nt_iff_mg_of_sys fun 𝔐 _ => (h 𝔐).elim fun _ d => ⟨Gup.Box.upSys d⟩
end LogicUnity.CrossRepo.WeakBase.Uni
#print axioms LogicUnity.CrossRepo.WeakBase.Uni.nt_iff_mg_of_down
