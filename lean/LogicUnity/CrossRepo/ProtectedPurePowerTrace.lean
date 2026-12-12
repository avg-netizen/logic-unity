import LogicUnity.CrossRepo.OriginalAllOnePartner
import Proofs.Dec8.IV6GrowthMarkers

/-! A protected finite growth trace above a pure power in an epsilon
band. The old proof starts at the epsilon itself; this version starts
higher and takes a lower bound on the image of that starting power.
It therefore applies at a copied square or any finite higher power. -/
namespace LogicUnity.CrossRepo

open Ordinal Order OriginalProblems.Patterns Proofs.Dec8 Proofs.N61 Proofs.N27
open scoped Ordinal

private abbrev O := Ordinal.{0}

private theorem pure_mul_below_next {R : Rows} (hR : presents (· ≤ 1) true R)
    {a k e : O} (kk : k < nextEpsLevel hR a 0) (ea : e < a) :
    (ω : O)^k * ω^e < nextEpsLevel hR a 0 := by
  have n := (nextEpsLevel_isLeast hR a 0).1
  have pr : IsPrincipal (· + ·) (nextEpsLevel hR a 0) :=
    (show (ω : O)^(nextEpsLevel hR a 0)=nextEpsLevel hR a 0 from n.1) ▸
      isPrincipal_add_omega0_opow _
  rw [← opow_add]
  exact ((isNormal_opow one_lt_omega0).strictMono (pr kk (ea.trans n.2))).trans_eq n.1

private theorem pure_power_step_lt (k s r : O) {a z : O} (ea : (ω : O)^a=a)
    (zA : z < a) (ak : a ≤ k) :
    (ω : O)^k * ω^s + z < ω^k * ω^(s+ω^r) := by
  have d : s < s+(ω : O)^r := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
  have W := Order.succ_le_of_lt ((isNormal_opow one_lt_omega0).strictMono d)
  have G := (isNormal_mul_right (opow_pos k omega0_pos)).monotone W
  rw [Order.succ_eq_add_one,mul_add,mul_one] at G
  have zB : z < (ω : O)^k := zA.trans_le
    (ea ▸ (isNormal_opow one_lt_omega0).monotone ak)
  exact ((isNormal_add_right _).strictMono zB).trans_le G

/-- Finite lower-bound witness for a new exponent below the source, with
an arbitrary pure-power start still inside the first epsilon band. -/
theorem finite_protected_pure_power_trace {R : Rows} (hR : presents (· ≤ 1) true R)
    {a k e : O} (ea : (ω : O)^a=a) (ak : a ≤ k)
    (kn : k < nextEpsLevel hR a 0) (eA : e < a) :
    ∃ S : Finset O, a∈S ∧ (ω : O)^k∈S ∧ (ω : O)^k*ω^e∈S ∧
      (∀ x∈S,x≤(ω : O)^k*ω^e+powerTail e) ∧ (∀ x∈S,x < a → x ≤ e) ∧
      ∀ f : O→O, AddCopy R 1 S f → (∀ x∈S,x < a → f x=x) →
        (ω : O)^f a=f a → e < f a →
        ∀ l : O, f a ≤ l → l < nextEpsLevel hR (f a) 0 → (ω : O)^l ≤ f (ω^k) →
          (ω : O)^l*ω^e ≤ f (ω^k*ω^e) := by
  classical
  have aB : a≤(ω : O)^k := ea ▸ (isNormal_opow one_lt_omega0).monotone ak
  obtain ⟨steps,es⟩ := GrowthSteps.represents e
  subst e
  induction steps with
  | nil =>
    simp only [GrowthSteps.value,opow_zero,mul_one]
    refine ⟨{a,ω^k},by simp,by simp,by simp,?_,?_,fun _ _ _ _ _ _ _ _ h=>h⟩
    · intro x hx
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact aB.trans le_self_add
      · exact le_self_add
    · intro x hx hxa
      simp only [Finset.mem_insert,Finset.mem_singleton] at hx
      rcases hx with rfl|rfl
      · exact (lt_irrefl _ hxa).elim
      · exact (hxa.not_ge aB).elim
  | snoc steps r ih =>
    let s := steps.value
    let t := s+ω^r
    let V := (ω : O)^k*ω^s
    let U := (ω : O)^k*ω^t
    change t < a at eA
    have st : s < t := lt_add_of_pos_right _ (opow_pos _ omega0_pos)
    have rt : r ≤ t := (right_le_opow _ one_lt_omega0).trans le_add_self
    have ra : r < a := rt.trans_lt eA
    have sa : s < a := st.trans eA
    obtain ⟨S,aS,bS,vS,old,localOld,force⟩ := ih sa
    change V∈S at vS
    have oldU (x : O) (hx : x∈S) : x < U :=
      (old x hx).trans_lt (pure_power_step_lt k s r ea ((powerTail_le s).trans_lt sa) ak)
    have VU := oldU V vS
    let T := insert r (insert U (insert (U+r) S))
    have inc : S⊆T := fun x hx => Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hx))
    have rT : r∈T := by simp [T]
    have uT : U∈T := by simp [T]
    have urT : U+r∈T := by simp [T]
    refine ⟨T,inc aS,inc bS,uT,?_,?_,?_⟩
    · intro x xt
      change x ≤ U+powerTail t
      rw [show powerTail t=r from powerTail_snoc s r]
      simp only [T,Finset.mem_insert] at xt
      rcases xt with rfl|rfl|rfl|hs
      · exact le_add_self
      · exact le_self_add
      · exact le_rfl
      · exact (oldU _ hs).le.trans le_self_add
    · intro x xt xa
      have aU : a ≤ U := aB.trans (by
        simpa only [mul_one] using (isNormal_mul_right (opow_pos k omega0_pos)).monotone
          (Order.one_le_iff_pos.mpr (opow_pos t omega0_pos)))
      simp only [T,Finset.mem_insert] at xt
      rcases xt with rfl|rfl|rfl|hs
      · exact rt
      · exact (xa.not_ge aU).elim
      · exact (xa.not_ge (aU.trans le_self_add)).elim
      · exact (localOld _ hs xa).trans st.le
    · intro f copy keep de td l dl ln start
      let d := f a
      have Lo : (ω : O)^l*ω^s ≤ f V :=
        force f (copy.restrict inc) (fun x hx xa => keep x (inc hx) xa)
          de (st.trans td) l dl ln start
      have rfix := keep r rT ra
      have Eq : f U+r=f (U+r) := by
        simpa only [rfix] using copy.add U uT r rT (U+r) urT rfl
      change (ω : O)^l*ω^t ≤ f U
      by_cases zero : r=0
      · have source : V+U=U := by
          have form : U=V*ω := by
            dsimp [U,t,V]
            rw [zero,opow_zero,opow_add,opow_one,mul_assoc]
          exact Ordinal.add_eq_right_iff_mul_omega0_le.mpr form.symm.le
        have forced := Ordinal.add_eq_right_iff_mul_omega0_le.mp
          (copy.add V (inc vS) U uT U uT source)
        change (ω : O)^l*ω^(s+ω^r)≤f U
        rw [zero,opow_zero,opow_add,opow_one,←mul_assoc]
        exact (mul_le_mul_left Lo ω).trans forced
      · have form : U=(ω : O)^((k+s)+ω^r) := by dsimp [U,t]; simp only [← opow_add,add_assoc]
        have bound := pure_mul_below_next hR kn eA
        have cap := rowOne_growth_endpoint hR ea (ak.trans le_self_add : a ≤ k+s)
          (show (ω : O)^((k+s)+ω^r)<nextEpsLevel hR a 0 from form ▸ bound)
        have edge : R 1 U (U+r) := ((form ▸ cap).2 _ le_self_add).mpr le_rfl
        have cut : (ω : O)^l*ω^t=(ω : O)^((l+s)+ω^r) := by
          dsimp [t]
          simp only [← opow_add,add_assoc]
        have cutBound : (ω : O)^((l+s)+ω^r)<nextEpsLevel hR d 0 :=
          cut ▸ pure_mul_below_next hR ln td
        have startV : (ω : O)^l*ω^s=(ω : O)^(l+s) := by rw [opow_add]
        rw [cut]
        exact rowOne_growth_forces_lower_bound hR de (dl.trans le_self_add)
          (pos_of_ne_zero zero) cutBound
          (startV ▸ Lo.trans_lt (copy.mono (inc vS) uT VU)) Eq.le
          (copy.row 1 le_rfl U uT (U+r) urT edge)

/-- Cantor sums of the protected pure-power witnesses. Both carried
base powers may change, but only their lower comparison is needed. -/
theorem finite_protected_pure_scale_trace {R : Rows} (hR : presents (· ≤ 1) true R)
    {a k : O} (ae : (ω : O)^a=a) (ak : a ≤ k) (kn : k < nextEpsLevel hR a 0) :
    ∀ m : Ord, 0 < m → m < a →
      ∃ S : Finset Ord, a∈S ∧ (ω : Ord)^k∈S ∧ (ω : Ord)^k*m∈S ∧
        (∀ x∈S,x≤(ω : Ord)^k*m+scaleTail m) ∧ (∀ x∈S,x < a → x ≤ m) ∧
        ∀ f : Ord→Ord, AddCopy R 1 S f → (∀ x∈S,x < a → f x=x) →
          (ω : Ord)^f a=f a → m < f a →
          ∀ l : O, f a ≤ l → l < nextEpsLevel hR (f a) 0 → (ω : O)^l ≤ f (ω^k) →
            (ω : O)^l*m ≤ f (ω^k*m) := by
  classical
  let b := (ω : O)^k
  have bpos : 0 < b := opow_pos _ omega0_pos
  have ab : a ≤ b := ae ▸ (isNormal_opow one_lt_omega0).monotone ak
  intro m
  induction m using WellFoundedLT.induction with
  | ind m ih =>
    intro mp ma
    let e := log ω m
    let K : Ord := ω^e
    have ep : e < a := (log_le_self _ _).trans_lt ma
    have kM : K ≤ m := Ordinal.opow_log_le_self _ mp.ne'
    have kP : 0 < K := opow_pos _ omega0_pos
    obtain ⟨P,ap,bP,kMem,pB,pOld,forceP⟩ := finite_protected_pure_power_trace hR ae ak kn ep
    change b*K∈P at kMem
    rcases eq_or_lt_of_le kM with eq|km
    · refine ⟨P,ap,bP,eq ▸ kMem,?_,?_,?_⟩
      · intro x xP
        have off : scaleTail m=powerTail e := if_pos eq.symm
        simpa only [←off,show (ω : Ord)^e=m from eq] using pB x xP
      · exact fun x xp xa => (pOld x xp xa).trans (log_le_self _ _)
      · intro f copy keep de md l dl ln lb
        have ed : e < f a := (log_le_self _ _).trans_lt md
        simpa only [show (ω : Ord)^e=m from eq] using forceP f copy keep de ed l dl ln lb
    · let r := m%K
      obtain ⟨n,E⟩ := Ordinal.lt_omega0.mp (div_opow_log_lt m one_lt_omega0)
      have decomp : K*(n : Ord)+r=m := by rw [←E]; exact Ordinal.div_add_mod _ _
      have rm : r < m := mod_opow_log_lt_self _ mp.ne'
      have nonzero : 0 < n := by
        have p := div_opow_log_pos ω mp.ne'
        rw [E] at p
        exact_mod_cast p
      have aM : a ≤ b*m := ab.trans (by
        simpa only [mul_one] using
          (Ordinal.isNormal_mul_right bpos).monotone (Order.one_le_iff_pos.mpr mp))
      have addPal : b*K+b ≤ b*m := by
        have H := (Ordinal.isNormal_mul_right bpos).monotone (Order.succ_le_of_lt km)
        rwa [Order.succ_eq_add_one,mul_add,mul_one] at H
      have pSmall (x : Ord) (xP : x∈P) : x ≤ b*m :=
        (pB x xP).trans (((Ordinal.isNormal_add_right _).monotone
          (((powerTail_le e).trans ep.le).trans ab)).trans addPal)
      have first_le (j : ℕ) (jn : j ≤ n) : (b*K)*(j : Ord)≤b*m := by
        rw [mul_assoc]
        apply (Ordinal.isNormal_mul_right bpos).monotone
        exact ((Ordinal.isNormal_mul_right kP).monotone (by exact_mod_cast jn)).trans
          (le_self_add.trans_eq decomp)
      obtain ⟨Q,rMem,qSmall,qOld,forceQ⟩ :
          ∃ Q : Finset Ord, b*r∈Q ∧ (∀ x∈Q,x ≤ b*m) ∧ (∀ x∈Q,x < a → x ≤ m) ∧
            ∀ f : Ord→Ord, AddCopy R 1 Q f → (∀ x∈Q,x < a → f x=x) →
              (ω : Ord)^f a=f a → m < f a → ∀ l : O, f a ≤ l →
                l < nextEpsLevel hR (f a) 0 → (ω : O)^l ≤ f b → (ω : O)^l*r ≤ f (b*r) := by
        by_cases rz : r=0
        · refine ⟨{0},by simp [rz],?_ ,?_,?_⟩
          · intro x hx
            rw [Finset.mem_singleton.mp hx]
            exact zero_le
          · intro x hx _
            rw [Finset.mem_singleton.mp hx]
            exact zero_le
          · intro f _ keep _ _ _ _ _ _
            rw [rz,mul_zero,mul_zero,keep 0 (by simp) (epsilon_pos ae)]
        · obtain ⟨Q,_,_,rQ,bQ,locQ,FQ⟩ := ih r rm (pos_of_ne_zero rz) (rm.trans ma)
          refine ⟨Q,rQ,fun x hx => (bQ x hx).trans ?_,
            fun x hx xa => (locQ x hx xa).trans rm.le,fun f c fixed de md l dl ln lb => FQ f c fixed de (rm.trans md) l dl ln lb⟩
          have H := (Ordinal.isNormal_mul_right bpos).monotone (Order.succ_le_of_lt rm)
          rw [Order.succ_eq_add_one,mul_add,mul_one] at H
          exact ((Ordinal.isNormal_add_right _).monotone (((scaleTail_le r).trans (rm.trans ma).le).trans ab)).trans H
      let N := (Finset.range (n+1)).image (fun j : ℕ => (b*K)*(j : Ord))
      let S := insert (b*m) (P∪(Q∪N))
      have inP : P⊆S := fun x px => Finset.mem_insert_of_mem (Finset.mem_union_left _ px)
      have inQ : Q⊆S := fun x qx => Finset.mem_insert_of_mem
        (Finset.mem_union_right _ (Finset.mem_union_left _ qx))
      have inN (j : ℕ) (jn : j ≤ n) : (b*K)*(j : Ord)∈S := by
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega)))))
      have mS : b*m∈S := Finset.mem_insert_self _ _
      refine ⟨S,inP ap,inP bP,mS,?_,?_,?_⟩
      · intro x hx
        suffices H : x ≤ b*m from H.trans le_self_add
        simp only [S,Finset.mem_insert,Finset.mem_union] at hx
        rcases hx with rfl|px|qx|nx
        · exact le_rfl
        · exact pSmall _ px
        · exact qSmall _ qx
        · obtain ⟨j,jn,rfl⟩ := Finset.mem_image.mp nx
          exact first_le j (Nat.le_of_lt_succ (Finset.mem_range.mp jn))
      · intro x hx xa
        simp only [S,Finset.mem_insert,Finset.mem_union] at hx
        rcases hx with rfl|px|qx|nx
        · exact (xa.not_ge aM).elim
        · exact (pOld _ px xa).trans (log_le_self _ _)
        · exact qOld _ qx xa
        · obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp nx
          cases j with
          | zero => simp
          | succ j =>
            have apow : a ≤ b*K := ab.trans (by
              simpa only [mul_one] using
                (Ordinal.isNormal_mul_right bpos).monotone (Order.one_le_iff_pos.mpr kP))
            have aKp : 0 < b*K := (epsilon_pos ae).trans_le apow
            have le : (1 : Ord) ≤ ((j+1 : ℕ) : Ord) := by exact_mod_cast (by omega : 1 ≤ j+1)
            have X := (Ordinal.isNormal_mul_right aKp).monotone le
            rw [mul_one] at X
            exact (xa.not_ge (apow.trans X)).elim
      · intro f copy keep de md l dl ln lb
        let d := (ω : O)^l
        have lp : d*K ≤ f (b*K) := forceP f (copy.restrict inP) (fun x hx => keep x (inP hx)) de
          ((log_le_self _ _).trans_lt md) l dl ln lb
        have lq := forceQ f (copy.restrict inQ) (fun x hx => keep x (inQ hx)) de md l dl ln lb
        have lem (j : ℕ) (jn : j ≤ n) : (d*K)*(j : Ord)≤f ((b*K)*(j : Ord)) := by
          induction j with
          | zero => exact (by simp : (d*K)*(0 : ℕ)≤f ((b*K)*(0 : ℕ)))
          | succ j ih =>
            have jl : j ≤ n := (Nat.le_succ j).trans jn
            have Eq : (b*K)*(j : Ord) + b*K = (b*K)*((j+1 : ℕ) : Ord) := by
              rw [Nat.cast_succ,mul_add,mul_one]
            have F := copy.add _ (inN j jl) _ (inP kMem) _ (inN (j+1) jn) Eq
            rw [Nat.cast_succ,mul_add,mul_one]
            exact (add_le_add (ih jl) lp).trans_eq F
        have sum : (b*K)*(n : Ord)+b*r=b*m := by rw [mul_assoc,←mul_add,decomp]
        have Dsum : (d*K)*(n : Ord)+d*r=d*m := by rw [mul_assoc,←mul_add,decomp]
        have C := copy.add _ (inN n le_rfl) _ (inQ rMem) _ mS sum
        exact Dsum.symm.trans_le ((add_le_add (lem n le_rfl) lq).trans_eq C)
end LogicUnity.CrossRepo

#print axioms LogicUnity.CrossRepo.finite_protected_pure_power_trace

#print axioms LogicUnity.CrossRepo.finite_protected_pure_scale_trace
