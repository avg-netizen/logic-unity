import LogicUnity.CrossRepo.RoadWeakBasePitSen
import LogicUnity.CrossRepo.RoadWeakBaseFosCan
import LogicUnity.CrossRepo.RoadWeakBaseNextEpsSen
import LogicUnity.CrossRepo.RoadWeakBaseUnprovCons
namespace LogicUnity.CrossRepo.WeakBase.SepG
open LogicUnity.CrossRepo.WeakBase LogicUnity.CrossRepo.WeakBase.Syn RCA0 LogicUnity.CrossRepo.WeakBase.Skl
open LogicUnity.CrossRepo.WeakBase.Fnf LogicUnity.CrossRepo.WeakBase.Fnf.Pit
noncomputable def a : PfF (n := 0) (k := 0) fun 𝔐 _ _ _ => (thr : 𝔐.N) := by unfold thr; pfr
noncomputable section
def a2 : PfF (n := 0) (k := 0) fun 𝔐 _ _ _ => (thr : 𝔐.N) := by unfold thr; pfr
def a3 {n k : ℕ} : PfF (n := n) (k := k) fun 𝔐 _ _ _ => (thr : 𝔐.N) := by unfold thr; pfr
def a4 {n k : ℕ} : PfF (n := n) (k := k) fun 𝔐 _ _ _ => (thr : 𝔐.N) := by unfold thr; apply PfF.add
def a5 {n k : ℕ} : PfF (n := n) (k := k) fun 𝔐 _ _ _ => (thr : 𝔐.N) := by unfold thr; with_reducible apply PfF.add
