import LogicUnity.CrossRepo.TowerEval
import LogicUnity.CrossRepo.TowerShift

/-! Extending an interval of epsilon atoms when the prescribed cap
tails themselves move by hereditary substitution. -/
namespace LogicUnity.CrossRepo
open Ordinal Proofs.N61 Proofs.Dec8
open scoped Ordinal Classical
private abbrev O := Ordinal.{0}

theorem liftEps_opow {H : EpsilonAtom → O} (hm : StrictMono H)
    (he : ∀ i,(ω:O)^H i=H i) (l : O) :
    liftEps H ((ω:O)^l) = (ω:O)^(liftEps H l) := by
  by_cases fixed : (ω:O)^l=l
  · have eq : liftEps H l = H ⟨l,fixed⟩ := liftEps_atom H ⟨l,fixed⟩
    rw [fixed,eq,he]
  have vm : StrictMono (Subtype.val : EpsilonAtom → O) := fun _ _ h => h
  have ve (i : EpsilonAtom) : (ω:O)^i.val=i.val := i.property
  let t := EpsTerm.node (EpsTerm.code l) 1 .zero
  have valid : t.Valid Subtype.val := by
    refine ⟨EpsTerm.code_valid l,trivial,Nat.one_pos,opow_pos _ omega0_pos,?_⟩
    intro bad
    have e := (EpsTerm.isAtom_iff_epsilon ve _ (EpsTerm.code_valid l)).mp bad.1
    exact fixed (by simpa only [EpsTerm.val_code] using e)
  have eq := liftEps_eval hm he (g:=H) (r:=t.val Subtype.val) vm ve valid
    (fun _ _ => rfl) (fun _ h => EpsTerm.atom_le_val t valid h)
  simpa only [liftEps,t,EpsTerm.val,EpsTerm.val_code,Nat.cast_one,mul_one,add_zero] using eq.symm

/-- Match the prescribed endpoint and the entire open interval below it.
Each source tail is bounded by l and mapped by the same substitution. -/
theorem moving_step {x r s a l : O} {H : EpsilonAtom → O} (hm : StrictMono H)
    (he : ∀ i,(ω:O)^H i=H i) (xe : ε_ x=x) (rx : r<x)
    (re : (ω:O)^r=r) (se : (ω:O)^s=s) (sa : s<a) (lx : l<x)
    (al : ShortAtom (liftEps H l) a) :
    ∃ (t : O) (G : O → O), r < t ∧ t < x ∧ (ω:O)^t = t ∧ G t = a ∧
      StrictMonoOn G {i | (ω:O)^i = i ∧ r < i ∧ i ≤ t} ∧
      ∀ i, (ω:O)^i = i → r < i → i ≤ t → s < G i ∧ (ω:O)^(G i) = G i ∧
        ∃ k ≤ l, ShortAtom k i ∧ ShortAtom (liftEps H k) (G i) := by
  have lm := liftEps_mono hm he
  obtain ⟨R,hR⟩ := epsilon_in_range re
  obtain ⟨S,hS⟩ := epsilon_in_range se
  obtain ⟨A,Ap,hA,hl⟩ := al
  have em : StrictMono (veblen (1:O)) := (isNormal_veblen 1).strictMono
  let B : O := ω^l
  have Bp : 0 < B := opow_pos _ omega0_pos
  have SB : S+liftEps H B ≤ A := by
    rw [show liftEps H B = (ω:O)^(liftEps H l) from liftEps_opow hm he l]
    exact add_power_le_of_trailing (em.lt_iff_lt.mp (hS.trans_lt (sa.trans_eq hA.symm))) hl
  have ex : (ω:O)^x = x := by simpa only [xe] using omega0_opow_epsilon x
  have Rx : R < x := em.lt_iff_lt.mp (hR.trans_lt (rx.trans_eq xe.symm))
  have Bx : B < x :=
    ((isNormal_opow one_lt_omega0).strictMono lx).trans_eq ex
  have addx : IsPrincipal (· + ·) x := ex ▸ isPrincipal_add_omega0_opow x
  let F : O → O := fun d => ε_ (R+d)
  have fm : StrictMono F := em.comp (isNormal_add_right R).strictMono
  have F0 : F 0 = r := by simp only [F,add_zero,hR]
  let t := F B
  have rt : r < t := F0.symm.trans_lt (fm Bp)
  have tx : t < x := (em (addx Rx Bx)).trans_eq xe
  let D := Function.invFun F
  have coord (i : O) (ie : (ω:O)^i = i) (ri : r < i) : F (D i) = i := by
    obtain ⟨I,hI⟩ := epsilon_in_range ie
    have RI := em.lt_iff_lt.mp (hR.trans_lt (ri.trans_eq hI.symm))
    apply Function.invFun_eq
    exact ⟨I-R,by simp only [F,Ordinal.add_sub_cancel_of_le RI.le,hI]⟩
  let G := fun i : O => if i < t then ε_ (S+liftEps H (D i)) else a
  have Gt : G t = a := if_neg (lt_irrefl _)
  have interior (i : O) (ie : (ω:O)^i = i) (ri : r < i) (it : i < t) :
      0 < D i ∧ D i < B ∧ G i < a := by
    have eq := coord i ie ri
    have pos := fm.lt_iff_lt.mp (F0.trans_lt (ri.trans_eq eq.symm))
    have lt : D i < B := fm.lt_iff_lt.mp (eq.trans_lt it)
    refine ⟨pos,lt,?_⟩
    rw [show G i = (ε_ (S+liftEps H (D i))) from if_pos it]
    exact (em (((isNormal_add_right S).strictMono (lm lt)).trans_le SB)).trans_eq hA
  refine ⟨t,G,rt,tx,omega0_opow_epsilon _,Gt,?_,?_⟩
  · intro i hi j hj ij
    have it := ij.trans_le hj.2.2
    rcases hj.2.2.eq_or_lt with e | jt
    · rw [e,Gt]
      exact (interior i hi.1 hi.2.1 it).2.2
    have dij := fm.lt_iff_lt.mp ((coord i hi.1 hi.2.1).trans_lt
      (ij.trans_eq (coord j hj.1 hj.2.1).symm))
    simp only [G,if_pos it,if_pos jt]
    exact em ((isNormal_add_right S).strictMono (lm dij))
  · intro i ie ri it
    rcases it.eq_or_lt with e | lt
    · rw [e,Gt]
      refine ⟨sa,by rw [← hA,omega0_opow_epsilon],l,le_rfl,
        ⟨R+B,Bp.trans_le le_add_self,rfl,?_⟩,⟨A,Ap,hA,hl⟩⟩
      rw [trailing_add_pos R Bp]
      simpa only [Nat.cast_one,mul_one] using trailingPower_of_pure_term l (Nat.zero_lt_one)
    obtain ⟨pos,db,_⟩ := interior i ie ri lt
    rw [show G i = (ε_ (S+liftEps H (D i))) from if_pos lt]
    have moved : 0 < liftEps H (D i) := zero_le.trans_lt (lm pos)
    exact ⟨hS.symm.trans_lt (em (lt_add_of_pos_right S moved)),omega0_opow_epsilon _,
      trailingPower (D i),(trailing_below pos db).le,
      ⟨R+D i,pos.trans_le le_add_self,coord i ie ri,trailing_add_pos R pos⟩,
      ⟨S+liftEps H (D i),moved.trans_le le_add_self,rfl,
        (trailing_add_pos S moved).trans (liftEps_trailing hm he pos).symm⟩⟩

end LogicUnity.CrossRepo
