import LogicUnity.CrossRepo.RoadWeakBaseFinGamHtVal
import LogicUnity.CrossRepo.RoadWeakBaseFinGamCon
import LogicUnity.CrossRepo.RoadWeakBaseGamUpFin

/-!
# WEAK BASE, the finite form for M_Γ: from a bound for the heights of the names to `SzSys`

For `finite-tapes-exact`. In every model of RCA₀.
* `Bw K`: one quotient of a name of `RoadWeakBaseGamUpBoxDef` raises its height at most by the factor K · (number of nodes of the term)².
* **`szSys`**: with `Bw K` the system of names of `RoadWeakBaseGamUpFin` has the bound `SzSys`, with lg W = 4 · hw W + 7.
* `smg_flm_of_bw`: then RCA₀ derives `flmArSent ⟺ smgSent`.

`Bw K` is a hypothesis here.
-/

namespace LogicUnity.CrossRepo.WeakBase.FinTap.Hts
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0
open LogicUnity.CrossRepo.WeakBase.Fnl (flmArSent)
open LogicUnity.CrossRepo.WeakBase.Feq (le_wit)
open LogicUnity.CrossRepo.WeakBase.Ktc (Nt)
open LogicUnity.CrossRepo.WeakBase.Gup.Box (Q qq Ok V top)

set_option autoImplicit false

/-- **The bound for one quotient of a name.** -/
def Bw {𝔐 : Model.{0}} [RCA0 𝔐] (K : 𝔐.N) : Prop :=
  letI := Gup.Rk.theLS 𝔐
  ∀ t W : 𝔐.N, Nt t → Ok W → Q t W ≠ 0 → hw fn_ml (qq t W) ≤ K * (hw fn_ml W + 1) * (wt t * wt t)
/-- The system of names of `RoadWeakBaseGamUpFin`. -/
noncomputable abbrev theSys (𝔐 : Model.{0}) [RCA0 𝔐] : Gup.UpSys 𝔐 := letI := Gup.Rk.theLS 𝔐; Gup.Box.upSys Gup.Box.down_all
/-- **The bound for the names and their values.** -/
noncomputable def szSys {𝔐 : Model.{0}} [RCA0 𝔐] {K : 𝔐.N} (h : Bw K) : SzSys (theSys 𝔐) :=
  letI := Gup.Rk.theLS 𝔐
  { lg := fun W => 4 * hw fn_ml W + 7
    fn_lg := by rdd [(fn_hw (𝔐 := 𝔐) fn_ml).app1]
    C := 4 * K + 7 + (4 * hw fn_ml (top : 𝔐.N) + 7)
    start := le_add_self
    step := fun t W ht hW hin => by
      have o : Ok W := hW.elim (fun e => e ▸ Gup.Box.ok_top) Gup.Box.ok_nm
      have a := h t W ht o hin
      change 4 * hw fn_ml (qq t W) + 7 ≤ _
      generalize hw fn_ml (qq t W) = x at *
      generalize hw fn_ml W = g at *
      generalize hw fn_ml (top : 𝔐.N) = u at *
      generalize wt t = s at *
      refine (add_le_add_left (mul_le _ _ _ _ le_rfl a) 7).trans ?_
      exact le_wit (4 * K * (g + 1) * (2 * s + 1) + 4 * K * (3 * g + 7) * ((s + 1) * (s + 1)) + 7 * (4 * g + 7) * ((s + 1) * (s + 1)) + 7 * (s * s + 2 * s) + (4 * u + 7) * (4 * g + 8) * ((s + 1) * (s + 1))) (by ring)
    size := fun W _ => le_self_add.trans (qs_V fn_ml qs_vl W) }
/-- **If the bound for one quotient holds in each model of RCA₀, then RCA₀ derives `flmArSent ⟺ smgSent`.** -/
theorem smg_flm_of_bw (h : ∀ (𝔐 : Model.{0}) [RCA0 𝔐], ∃ K : 𝔐.N, Bw K) : Prv RCA (flmArSent ⟺ smgSent) :=
  smg_flm_of_sys fun 𝔐 _ => (h 𝔐).elim fun _ b => ⟨theSys 𝔐, ⟨szSys b⟩⟩

end LogicUnity.CrossRepo.WeakBase.FinTap.Hts
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.Hts.szSys
#print axioms LogicUnity.CrossRepo.WeakBase.FinTap.Hts.smg_flm_of_bw
