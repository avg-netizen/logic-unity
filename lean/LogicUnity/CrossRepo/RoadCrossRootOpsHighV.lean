import LogicUnity.CrossRepo.RoadCrossRootOpsLiftMain
/-!
# CROSS-ROOT: the laws of tapes that end with a row `V`

For the comparison of what stands above two rows, a row `V` counts as a row `K`: `nc` is the number of a row with this change.
* **`LiftL.suc`**: with `nc` the law `SU` holds on all tapes reached from `pairR b`, also with a row `V`.
* `VStep P Q`: `P` ends with a row `V`; `Q` has the same rows before it, up to parent, kind and level, and at this place a row `K` or `F` that refers to the row before.
* `LiftL.lx_cases`: the order of the rows with `num` and with `nc` differ only for `VStep`.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
open LogicUnity.TrackA hiding S F K
open Ordinal LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open TransfiniteVeblenCodeSem (Diag FixAll sec_zero_coef sec_fix base_fix_of_sec diag_eq_self_iff)
open Mixed.Normal
open Trial
open scoped Ordinal
private abbrev O := Ordinal.{0}

open LogicUnity.CrossRepo.RoadCrossRoot.Walk
local notation "εF" => (fun a : O => ε_ a)
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape
open LogicUnity.TrackA hiding S F K
open LogicUnity.TrackA.Raw
open Kd
open Nest (Cd Mat SL Rl Cu Par Gr Up UMap Lx Rt SU)
variable {g h : ℕ → Kd} {n m a b c p q r s t y z x l i j k W : ℕ} {f : ℕ → ℕ}

/-- The number of a row, a row `V` counted as a row `K`. -/
def nc (W : ℕ) (g : ℕ → Kd) (i : ℕ) : ℕ := min (num W g i) (W+2)
theorem nc_le : nc W g i ≤ W+2 := min_le_right _ _
/-- All rows but a last row `V`. -/
theorem TameL.body (T : TameL W g n) : ∃ k, k ≤ n ∧ n ≤ k+1 ∧ CoreL W g k ∧ (k < n → g n = V) := by
  rcases T with C|⟨m,_,_,_,rfl,C,_,_,_,v,_⟩
  · exact ⟨n,le_rfl,by omega,C,fun h => by omega⟩
  · exact ⟨m+1,by omega,by omega,C,fun _ => v⟩
theorem CoreL.nc_eq (C : CoreL W g k) (a : 1 ≤ i) (b : i ≤ k) : nc W g i = num W g i := min_eq_left (C.num_le a b)
theorem NestL.stdc (T : NestL W g n) : SL (dep g) (nc W g) n := by
  obtain ⟨k,kn,nk,C,_⟩ := T.tame.body
  refine ⟨fun p q a b c d e => ?_,fun p q i a b c d H M gt => ?_⟩
  · have := T.std.sib p q a b c d e; unfold nc; omega
  · have e : ∀ r, 3 ≤ r → r ≤ k → nc W g r = num W g r := fun r u v => C.nc_eq (by omega) v
    have R := T.std.std p q i a b c d ⟨by rw [← e p a (by omega),← e q (by omega) (by omega)]; exact H.num,H.low,H.le,fun r u v w => by
        rw [← e r (by omega) (by omega),← e q (by omega) (by omega)]; exact H.path r u v w⟩
      (fun j u v => by have := M j u v; rwa [e _ (by omega) (by omega),e _ (by omega) (by omega)] at this) gt
    unfold nc; omega
theorem NestL.rtc (T : NestL W g n) : Rt (dep g) (nc W g) n := by
  have R := T.rt
  refine ⟨fun i a b => ?_,fun p c a b d P => ?_⟩
  · rw [← R.zero i a b]; unfold nc; omega
  · have := R.child p c a b (by unfold nc at d; omega) P; unfold nc; omega

/-- **What stands above a row is not larger than what stands above an earlier row of at most its number, a row `V` counted as `K`.** -/
theorem LiftL.suc (T : LiftL W g n) : SU (dep g) (nc W g) n := by
  obtain ⟨k,kn,nk,C,hv⟩ := T.nest.tame.body
  have G := C.good
  have H := T.nest.stdc
  have Gd := T.nest.dp.gr
  have e : ∀ r, 1 ≤ r → r ≤ k → nc W g r = num W g r := fun r u v => C.nc_eq u v
  intro p q p3
  revert p3
  induction q using Nat.strong_induction_on with
  | _ q ih =>
  intro p3 pq qn Cp
  rcases Nat.lt_or_ge k q with kq|qk
  · intro i i1 qi; omega
  rcases Cp.num.eq_or_lt with nq|nq
  · exact H.le p3 pq ⟨nq,Cp.low,Cp.le,fun r u v h => nq ▸ Cp.path r u v h⟩
  have one := Cp.one
  have down : ∀ w, p < w → w < q → (∀ r, w < r → r ≤ q → dep g w < dep g r) → Cu (dep g) (nc W g) p w := fun w a b h =>
    ⟨one,Cp.path w a b h,fun r u v => Cp.low r u (by omega),Cp.low w a b,fun r u v h' => Cp.path r u (by omega) fun r' u' v' => by
      rcases Nat.lt_or_ge w r' with c|c
      · have := h' w v le_rfl; have := h r' c v'; omega
      · exact h' r' u' c⟩
  have large : num W g q = W+2 → Nest.Le (dep g) (nc W g) n p q := fun lq => by
    obtain ⟨w,w2,P,_⟩ := Gd.par (by omega) qn
    have wq := P.1
    have S := H.child Gd (fun i a b => nc_le) w2 P ((e q (by omega) qk).trans lq)
    rcases Nat.lt_trichotomy w p with c|rfl|c
    · exfalso
      have a := P.2.2 p c pq.le; have b := P.2.1; have d := Cp.le
      have := H.sib p q p3 pq qn Cp.low (by omega); omega
    · exact S
    · exact (ih w wq p3 c (by omega) (down w c wq P.2.2)).trans S wq.le
  rw [e p (by omega) (by omega),e q (by omega) qk] at nq
  cases eq : g q with
  | B => have : num W g q = 0 := by unfold num; rw [eq]
         omega
  | R => rw [num_R eq] at nq; omega
  | N a => rw [num_N eq] at nq; rw [e p (by omega) (by omega)] at one; omega
  | V => exact absurd eq (C.noV _ (by omega) qk)
  | K a => exact large (num_K eq)
  | F a => exact large (num_F eq)
  | S t z =>
    obtain ⟨t3,tz,zq,⟨y,ty,nf⟩,o,_⟩ := (law_S eq).mp (G q (by omega) (by omega))
    have ry := ref_K G (by omega) (by omega) ty
    have Dt := dep_ov (g:=g) (st:=t) (m:=q) fun i a b => ⟨by
      rcases b.eq_or_lt with rfl|b
      · rw [pt_S eq]; omega
      · exact o i a (by omega),pt_lt (G i (by omega) (by omega)) (by omega)⟩
    have Dy := C.deep (m:=t) (by omega) (by omega) (z:=y) (by rw [ty]; rfl)
    have dt : dep g t = dep g y+1 := by rw [dep_succ (by rw [pt_K ty]; omega),pt_K ty]
    have D : ∀ r, y < r → r ≤ q → dep g y < dep g r := fun r a b => by
      rcases Nat.lt_or_ge t r with c|c
      · have := Dt r c b; omega
      · exact Dy r a c
    have S : Nest.Le (dep g) (nc W g) n y q := fun i i1 qi N gt => by
      by_cases nv : g (q+1) = V
      · -- the row `V` stands directly above `q`
        have : k < q+1 := by
          by_contra c; exact C.noV (q+1) (by omega) (by omega) nv
        obtain rfl : i = 1 := by omega
        have o1 := Gd.one q (by omega) (by omega)
        have o2 := Gd.one y (by omega) (by omega)
        have o3 := D (y+1) (by omega) (by omega)
        have : nc W g (y+1) = W+2 := by
          rw [e _ (by omega) (by omega)]
          rcases (show y+1 ≤ t by omega).eq_or_lt with c|c
          · rw [c]; exact num_K ty
          · exact num_K (C.kids (by omega) (by omega) ty (by omega) c (by omega))
        have := nc_le (W:=W) (g:=g) (i:=q+1)
        unfold Rl; omega
      · have R := T.hl q t z y i (by omega) i1 qi eq ty nv (fun j u v => by
          have := N j u v; rwa [e _ (by omega) (by omega),e _ (by omega) (by omega)] at this) gt
        unfold Rl at R ⊢; unfold nc; omega
    have pt' : p < t := by
      rcases Nat.lt_trichotomy p t with c|rfl|c
      · exact c
      · have := C.num_le (i:=q) (by omega) qk; rw [num_K ty] at nq; omega
      · have := T.nest.wl q t z (by omega) qn eq p c pq fun r a b => by
          rcases b.eq_or_lt with rfl|b
          · exact Cp.le
          · exact Cp.low r a b
        omega
    have py : p ≤ y := by
      by_contra c
      have := num_K (W:=W) (C.kids (by omega) (by omega) ty (by omega) pt' (by have := Cp.low t pt' (by omega); omega))
      have := C.num_le (i:=q) (by omega) qk; omega
    rcases py.eq_or_lt with rfl|py
    · exact S
    · exact (ih y (by omega) p3 py (by omega) (down y py (by omega) D)).trans S (by omega)

/-- **Maps and the order of the rows**, a row `V` counted as `K`: no condition on rows `V`. -/
theorem LiftL.not_liftc (T : NestL W g n) (T' : LiftL W h m) (H : LiftEmb (tape g n) (tape h m)) : ¬ Lx (dep h) (nc W h) m (dep g) (nc W g) n := by
  obtain ⟨f,M⟩ := (T.lift_iff T'.nest).mp H
  have M' : UMap (dep g) (nc W g) n (dep h) (nc W h) m f := ⟨M.two,M.mono,M.le,fun i a b => by have := M.num i a b; unfold nc; omega,M.anc,fun z i a b P r u v => by
    have := M.gap z i a b P r u v; unfold nc; omega⟩
  exact M'.not_lx T.dp.gr T'.nest.dp.gr T'.nest.stdc T'.suc T.rtc T'.nest.rtc
    ((dep_two T.tame.good T.two).trans (dep_two T'.nest.tame.good T'.nest.two).symm) T'.nest.two

/-! ## The exception -/

/-- `P` ends with a row `V`; `Q` has the same rows before it, up to parent, kind and level, and at this place a row `K` or `F` that refers to the row before. -/
def VStep (P Q : Pat) : Prop := 3 ≤ P.length ∧ P.length ≤ Q.length ∧ (∀ i < P.length, 3 ≤ i → pt (kdAt P) i = pt (kdAt Q) i ∧ kno (kdAt P) i = kno (kdAt Q) i) ∧
  kdAt P P.length = V ∧ kno (kdAt Q) P.length = (1,0) ∧ pt (kdAt Q) P.length = P.length-1
instance : DecidableRel VStep := fun P Q => inferInstanceAs (Decidable (_ ∧ _ ∧ (∀ i < _, _ → _) ∧ _ ∧ _ ∧ _))
/-- The exception on row shapes. -/
def VSt (g : ℕ → Kd) (n : ℕ) (h : ℕ → Kd) (m : ℕ) : Prop := 3 ≤ n ∧ n ≤ m ∧ (∀ i < n, 3 ≤ i → pt g i = pt h i ∧ kno g i = kno h i) ∧ g n = V ∧ kno h n = (1,0) ∧ pt h n = n-1
theorem vstep_iff (G : Good g (n+1)) (H : Good h (m+1)) : VStep (tape g n) (tape h m) ↔ VSt g n h m := by
  have q1 := fun i (a : 3 ≤ i) (b : i ≤ n) => kno_congr G (g':=kdAt (tape g n)) (fun i a b => kdAt_tape G a b) (i:=i) (by omega) b
  have q2 := fun i (a : 3 ≤ i) (b : i ≤ m) => kno_congr H (g':=kdAt (tape h m)) (fun i a b => kdAt_tape H a b) (i:=i) (by omega) b
  unfold VStep VSt; rw [tape_length,tape_length]
  refine and_congr_right fun n3 => and_congr_right fun nm => ?_
  rw [kdAt_tape G (by omega) le_rfl,(q2 n n3 nm).1,(q2 n n3 nm).2]
  refine and_congr_left fun _ => forall_congr' fun i => forall_congr' fun a => forall_congr' fun b => ?_
  rw [(q1 i b a.le).1,(q1 i b a.le).2,(q2 i b (by omega)).1,(q2 i b (by omega)).2]
/-- Depths that agree give references that agree. -/
theorem Dp.pt_eq (D : Dp g n) (D' : Dp h m) (a : 3 ≤ i) (b : i ≤ n) (b' : i ≤ m) (E : ∀ r, 2 ≤ r → r ≤ i → Shape.dep g r = Shape.dep h r) : pt g i = pt h i := by
  have q := D i a b; have P := D.par a b
  refine ((D'.of_par (z:=pt g i) q.1 b' ⟨P.1,?_,fun r u v => ?_⟩).2).symm
  · rw [← E _ q.1 q.2.1.le,← E i (by omega) le_rfl]; exact P.2.1
  · rw [← E _ q.1 q.2.1.le,← E r (by omega) v]; exact P.2.2 r u v
theorem Dp.dep_eq (D : Dp g n) (D' : Dp h m) (e2 : Shape.dep g 2 = Shape.dep h 2) (E : ∀ r, 3 ≤ r → r ≤ k → pt g r = pt h r) (kn : k ≤ n) (km : k ≤ m) : ∀ i, 2 ≤ i → i ≤ k → Shape.dep g i = Shape.dep h i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    intro a b
    rcases a.eq_or_lt with rfl|a
    · exact e2
    · have q := D i a (by omega)
      rw [D.dep a (by omega),D'.dep a (by omega),← E i a b,ih _ q.2.1 q.1 (by omega)]
/-- **The order of the rows and the order with `V` as `K` differ only in the exception.** -/
theorem LiftL.lx_cases (T : NestL W g n) (T' : NestL W h m) (L : Lx (dep h) (num W h) m (dep g) (num W g) n) : Lx (dep h) (nc W h) m (dep g) (nc W g) n ∨ VSt g n h m := by
  obtain ⟨k,k1,kn,E,q⟩ := L
  obtain ⟨kb,kbn,nk,C,hv⟩ := T.tame.body
  have E' : ∀ i, 3 ≤ i → i < k → dep h i = dep g i ∧ nc W h i = nc W g i := fun i a b => by have := E i a b; unfold nc; omega
  by_cases c : m < k ∨ 3 ≤ k ∧ k ≤ m ∧ (dep h k < dep g k ∨ dep h k = dep g k ∧ nc W h k < nc W g k)
  · exact .inl ⟨k,k1,kn,E',c⟩
  right
  have c1 := fun x => c (.inl x)
  obtain ⟨k3,km,q⟩ := q.resolve_left c1
  have c2 := fun x => c (.inr ⟨k3,km,x⟩)
  obtain ⟨d,q⟩ := q.resolve_left fun x => c2 (.inl x)
  have ne : ¬ nc W h k < nc W g k := fun x => c2 (.inr ⟨d,x⟩)
  have B := T.bd; have B' := T'.bd
  have e2 : dep g 2 = dep h 2 := (dep_two T.tame.good T.two).trans (dep_two T'.tame.good T'.two).symm
  have gk : kb < k := by
    by_contra x
    have := C.num_le (i:=k) (by omega) (by omega); unfold nc at ne; omega
  obtain rfl : k = n := by omega
  have gv := hv gk
  have nv : num W g k = W+3 := num_V gv
  have pg : pt g k = k-1 := pt_V gv
  have D : ∀ r, 2 ≤ r → r ≤ k → dep g r = dep h r := fun r a b => by
    rcases a.eq_or_lt with rfl|a
    · exact e2
    · rcases b.eq_or_lt with rfl|b
      · exact d.symm
      · exact (E r a b).1.symm
  refine ⟨k3,km,fun i a b => ⟨T.dp.pt_eq T'.dp b a.le (by omega) fun r u v => D r u (by omega),(num_eq_iff (B i b a.le) (B' i b (by omega))).mp (E i b a).2.symm⟩,gv,?_,?_⟩
  · have h2 : num W h k = W+2 := by unfold nc at ne; omega
    have nk := num_kno (W:=W) (g:=h) (i:=k)
    rcases kno_sh (g:=h) (i:=k) with c|c|c
    · have := B' k k3 km c; rw [if_pos c] at nk; omega
    · exact c
    · rw [c] at nk; simp at nk; omega
  · rw [← T.dp.pt_eq T'.dp k3 le_rfl km D]; exact pg
theorem VSt.lx (T : NestL W g n) (T' : NestL W h m) (H : VSt g n h m) : Lx (dep h) (num W h) m (dep g) (num W g) n := by
  obtain ⟨n3,nm,E,v,c,p⟩ := H
  have B := T.bd; have B' := T'.bd
  have e2 : dep g 2 = dep h 2 := (dep_two T.tame.good T.two).trans (dep_two T'.tame.good T'.two).symm
  have D := T.dp.dep_eq (k:=n) T'.dp e2 (fun r a b => by
    rcases b.eq_or_lt with rfl|b
    · rw [pt_V v,p]
    · exact (E r b a).1) le_rfl nm
  refine ⟨n,by omega,le_rfl,fun i a b => ⟨(D i (by omega) b.le).symm,((num_eq_iff (B i a b.le) (B' i a (by omega))).mpr (E i b a).2).symm⟩,.inr ⟨n3,nm,.inr ⟨(D n (by omega) le_rfl).symm,?_⟩⟩⟩
  rw [num_V v,num_kno,c]; simp
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Shape.LiftL.suc
