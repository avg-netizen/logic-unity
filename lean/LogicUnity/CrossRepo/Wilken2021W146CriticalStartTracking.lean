import LogicUnity.CrossRepo.Wilken2021W145CriticalAddressPersistence

namespace LogicUnity.CrossRepo.Wilken2021W146CriticalStartTracking
open Ordinal Order Set
open scoped Classical Ordinal
open LogicUnity.CrossRepo.Wilken2021
open LogicUnity.CrossRepo.Wilken2021W48IndexSegmentation
open LogicUnity.CrossRepo.Wilken2021W49UnitsBases
open LogicUnity.CrossRepo.Wilken2021W50CriticalKappa
open LogicUnity.CrossRepo.Wilken2021W51MaximalStep
open LogicUnity.CrossRepo.Wilken2021W52TrackingChain
open LogicUnity.CrossRepo.Wilken2021W62GlobalLambdaEndpoints (IsLimitUpsilonRoot)
open LogicUnity.CrossRepo.Wilken2021W111EpsilonStateAlignment (append_nu_form)
open LogicUnity.CrossRepo.Wilken2021W125MaximalHistoryInvariant
open LogicUnity.CrossRepo.Wilken2021W130CountableMaxplusExistence
open LogicUnity.CrossRepo.Wilken2021W133KappaRootBarrier
open LogicUnity.CrossRepo.Wilken2021W134RootArrivalTrace
open LogicUnity.CrossRepo.Wilken2021W141TrackingMaximalExtension
open LogicUnity.CrossRepo.Wilken2021W142FirstTrackingRejection
open LogicUnity.CrossRepo.Wilken2021W143CriticalRhoTransport
open LogicUnity.CrossRepo.Wilken2021W145CriticalAddressPersistence
noncomputable section

theorem choose_wide_eq_two {n : ℕ} (w : 1 < n) (a b : O) :
    choose n a b=choose 2 a b := by
  simp only [choose,show n ≠ 1 by omega,show (2:ℕ) ≠ 1 by decide,if_false]

theorem critical_last_entry (c : IndexChain) (H : GuardedRegular c) (nz : c.rows ≠ [[0]])
    (T : Tracking c) {p : Pos} (P : CriticalAt c.rows p)
    (lastRow : p.1+1=c.rows.length) (lastCol : p.2+2=(rowAt c.rows c.rows.length).length) :
    ∃ (a : Next) (d : IndexChain), indexOf c=some a ∧ ec c=some d.rows ∧ Tracking d ∧ CriticalAt d.rows p ∧
      (a = .nu (segmentMu (endpoint c.rows (p.1+1) (p.2+2))) ∨
        a = .kappa (rhoExt (baseΩ (endpoint c.rows (p.1+1) (p.2+1))) (endpoint c.rows (p.1+1) (p.2+2))) ∧
        endpoint c.rows (p.1+1) (p.2+1) < endpoint d.rows d.rows.length 1) := by
  let g := c.rows
  let n := g.length
  let r := rowAt g n
  change p.1+1=n at lastRow
  change p.2+2=r.length at lastCol
  let a := endpoint g (p.1+1) (p.2+1)
  let b := endpoint g (p.1+1) (p.2+2)
  have G := good_regular c H.1 nz
  have n1 : 1 ≤ n := List.length_pos_iff.2 c.nonempty
  have J : p.2+1 < r.length := by change p.2+2=r.length at lastCol; omega
  have R : (maxBase g n).value=a := by
    change (baseAt g n r.length).value=_
    rw [base_previous_column _ _ _ (by omega : 1 < r.length),← lastCol]
    simp [a,lastRow]
  have B : lastEnd g n=b := by
    have L : r ≠ [] := c.nonemptyRow _ (List.mem_of_getElem? (row_lookup n1 le_rfl))
    unfold b lastEnd endpoint
    rw [lastRow,nth_current n1 le_rfl (by omega) (by rw [lastCol])]
    rw [List.getLastD_eq_getLast?,List.getLast?_eq_some_getLast L]
    simp [List.getLast_eq_getElem,lastCol.symm]
    rfl
  obtain ⟨u,v,u0,v0,low⟩ := P.1.1
  have e : IsEps a := by
    unfold a
    rw [lastRow]
    exact (edge_current H.1.1 n1 le_rfl (by omega) J).1
  have va : v ≠ 0 := by
    unfold entryAt at v0
    have eq : p.1=n-1 := by omega
    change (g[p.1]?.bind fun s => s[p.2+1]?)=some v at v0
    rw [eq,row_lookup n1 le_rfl,Option.bind_some] at v0
    exact G.pos _ (List.mem_of_getElem? (row_lookup n1 le_rfl)) _ (List.mem_of_getElem? v0)
  have au : a=tEnd u := by
    unfold a endpoint nth
    rw [Nat.add_sub_cancel,Nat.add_sub_cancel,u0]; rfl
  have bv : b=tEnd v := by
    unfold b endpoint nth
    rw [Nat.add_sub_cancel,show p.2+2-1=p.2+1 by omega,v0]; rfl
  have bl : b < segmentMu a := by rw [au,bv]; exact (tEnd_le va).trans_lt low
  have am : ¬ IsLimitUpsilonRoot a := by
    unfold a
    rw [lastRow]
    exact H.2.1 n (p.2+1) n1 le_rfl (by omega) J
  have bi : b < infOp a := bl.trans_le (segmentMu_le_inf e am)
  have bp : IsAddPrincipal b := bv.symm ▸ tEnd_spec va
  have χ : chiExt (baseΩ a) b=1 := P.2.1
  have z₁ : b ≠ 1 := ((one_lt_of_eps e).trans_le (base_le_of_chi ((chiExt_of_ne bi.ne).symm.trans χ))).ne'
  have root : ¬(a < b ∧ b∈range upsilon) := by
    rintro ⟨h,k,t⟩
    rw [← t] at h bi
    exact bi.not_ge (infinity_below_root (.inr e) h)
  have choice (q : Next) (X : choose 2 a b=some q) : indexOf c=some q := by
    change choose r.length (maxBase g n).value (lastEnd g n)=_
    rwa [R,B,choose_wide_eq_two (by omega)]
  have co (q : Next) (S : indexOf c=some q) :
      ec c=some (extendChain c q).rows := by rw [ec,S,extend_rows]; rfl
  by_cases up : a < b ∧ IsEps b
  · have X : choose 2 a b=some (.nu (segmentMu b)) := by
      unfold choose
      rw [if_neg root,if_neg (by decide),if_neg z₁,if_pos up,if_neg (fun F => bl.ne F.1)]
    let q := Next.nu (segmentMu b)
    let d := extendChain c q
    have S := choice q X
    have E := co q S
    have D : CriticalAt d.rows p := (extend_rows c q).symm ▸ critical_step c q S P
    have Td : Tracking d := by
      apply (tracking_step_iff_guard c d H nz T E).2
      intro h h' pp
      let p₀ := g.dropLast
      let r₀ := g.getLast c.nonempty
      have K : g=p₀++[r₀] := (List.dropLast_append_getLast c.nonempty).symm
      have D₀ : d.rows=p₀++[r₀++[segmentMu b]] := by rw [extend_rows]; change append g (.nu (segmentMu b))=_; rw [K,append_nu_form]
      have OLD : r₀=r := by
        have eq : n=p₀.length+1 := by change g.length=_; rw [K]; simp
        change r₀=rowAt g n
        rw [eq]
        conv_rhs => rw [K]
        simp [rowAt]
      have D₁ : rowAt d.rows d.rows.length=r₀++[segmentMu b] := by simp [D₀,rowAt]
      rw [D₁,OLD,List.length_append,List.length_singleton] at h
      omega
    exact ⟨q,d,S,E,Td,D,.inl rfl⟩
  · obtain ⟨X,A,F⟩ := critical_rho_entry (by decide : 1 < (2:ℕ)) e bp bi χ bl up
    let q := Next.kappa (rhoExt (baseΩ a) b)
    let d := extendChain c q
    have S := choice q X
    have E := co q S
    have D : CriticalAt d.rows p := (extend_rows c q).symm ▸ critical_step c q S P
    have endP : endpoint d.rows (p.1+1) (p.2+1)=a := by
      have Q : (p.1,p.2)∈dom c.rows := by change (entryAt _ _ _).isSome=true; simp [u0]
      rw [extend_rows,endpoint,nth,Nat.add_sub_cancel,Nat.add_sub_cancel,(old_cell c q Q).1,u0,au]
      rfl
    have endD : endpoint d.rows d.rows.length 1=tEnd (rhoExt (baseΩ a) b) := by
      rw [extend_rows]
      change endpoint (g++[[rhoExt (baseΩ a) b]]) (g++[[rhoExt (baseΩ a) b]] : Grid).length 1=_
      simp [endpoint,nth,entryAt]
    have Td : Tracking d := by
      apply (tracking_step_iff_guard c d H nz T E).2
      intro _ q Q
      have eq := critical_unique Q D
      rw [eq,endP,endD]
      exact A.ne'
    exact ⟨q,d,S,E,Td,D,.inr ⟨rfl,endD.symm ▸ A⟩⟩
end
end LogicUnity.CrossRepo.Wilken2021W146CriticalStartTracking
open LogicUnity.CrossRepo.Wilken2021W146CriticalStartTracking
#print axioms critical_last_entry
