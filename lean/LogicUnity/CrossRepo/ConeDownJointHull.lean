import LogicUnity.CrossRepo.ConeDownJointHullCuts

/-!
# Interpolation between arbitrary comparable finite Buchholz hulls

The two base parameters need only be positive epsilon numbers in the
specified order. No upper bound on the expression indices is required.
The proof descends through the lower expression, retaining all remainders.
In the collapse case an upper term above the desired epsilon has some
single summand or atom at least that large. Only atoms at the same
collapse index require comparison of the arguments.
-/

namespace LogicUnity.CrossRepo.ConeDownJointHull
open Ordinal
open O6Gain2 (E ep plus pow)
open ConeBuchholzNCardinal
open ConeDownCrossLevelBridge (constN_E_and_ge fsN_E_and_ge)
open ConeDownUniformLower (mem_fsN_exists psiN_mono)
open scoped Ordinal Cardinal

private abbrev O := Ordinal.{0}

variable {N i k : ℕ} {a b u v x y : O}

theorem separate {j l : ℕ} (h : j < l) (N : ℕ) (x y : O) :
    psiN N j x < psiN N l y := by
  have e : ΩN l = baseN l := by cases l with
    | zero => omega
    | succ => rfl
  exact (psiN_spec N j x).2.1.trans_le
    (((omegaN_strictMono.monotone h).trans_eq e).trans (psiN_spec N l y).1.le)

theorem collapse {j : ℕ} (hi : i ≤ k) (hk : k < N) (ea : E a) (eb : E b)
    (ij : i < j) (jn : j < N) (hx : GenHull [baseN N] (fsN N i) a x) (ix : Cut N i k a b x) :
    Meet N i k a b (psiN N j x) := by
  have u : GenHull [baseN N] (fsN N i) a (psiN N j x) := .app (psiN_mem_fsN ij jn) hx
  have h := psiN_E N j x
  intro v hv l
  induction hv with
  | old p => exact ⟨_,le_rfl,l,u,.old (l.trans_lt p)⟩
  | c t => exact ⟨_,l,le_rfl,.c t,.c t⟩
  | @exp y _ ih =>
    have d : psiN N j x ≤ y := le_of_not_gt fun e => l.not_gt (pow h e)
    obtain ⟨z,p,q,m,n⟩ := ih d
    exact ⟨z,p,q.trans (right_le_opow _ one_lt_omega0),m,n⟩
  | @add y z _ _ iy iz =>
    rcases le_or_gt (psiN N j x) y with t|t
    · obtain ⟨w,p,q,m,n⟩ := iy t
      exact ⟨w,p,q.trans le_self_add,m,n⟩
    have g : psiN N j x ≤ z := le_of_not_gt fun e => l.not_gt (plus h t e)
    obtain ⟨w,p,q,m,n⟩ := iz g
    exact ⟨w,p,q.trans le_add_self,m,n⟩
  | @app f y hf hy _ =>
    obtain ⟨r,kr,rn,rfl⟩ := mem_fsN_exists hk hf
    rcases lt_trichotomy j r with d|rfl|d
    · exact ⟨psiN N r 0,(separate d _ _ _).le,psiN_mono _ _ zero_le,
        .app (psiN_mem_fsN (hi.trans_lt kr) rn) (.old (ep ea)),
        .app (psiN_mem_fsN kr rn) (.old (ep eb))⟩
    · rcases l.eq_or_lt with t|t
      · exact ⟨_,t.le,le_rfl,t ▸ u,.app hf hy⟩
      have xy : x ≤ y := le_of_not_gt fun g => t.not_ge (psiN_mono _ _ g.le)
      obtain ⟨z,xz,zy,za,zb⟩ := ix.all hy xy
      exact ⟨_,psiN_mono _ _ xz,psiN_mono _ _ zy,
        .app (psiN_mem_fsN ij jn) za,.app hf zb⟩
    · exact (l.not_gt (separate d _ _ _)).elim

theorem remainders (hi : i ≤ k) (hk : k < N) (ea : E a) (eb : E b) (ab : a ≤ b)
    (hu : GenHull [baseN N] (fsN N i) a u) : Cut N i k a b u := by
  induction hu with
  | old p =>
    intro d
    have e := (Ordinal.sub_le_self _ d).trans_lt p
    exact both (.old e) (.old (e.trans_le ab))
  | @c z h =>
    have e := (constN_E_and_ge hk h).1
    have r : Meet N i k a b z := both (.c h) (.c h)
    have l : ω ^ z = z := e
    rw [←l] at r ⊢
    exact power_cut ea eb r
  | add _ _ ix iy => exact ix.add hk eb iy
  | exp _ ix => exact ix.exp hk ea eb
  | @app f z hf hz ih =>
    obtain ⟨j,ij,jn,rfl⟩ := mem_fsN_exists (hi.trans_lt hk) hf
    have r := collapse hi hk ea eb ij jn hz ih
    have e : ω ^ psiN N j z = psiN N j z := psiN_E N j z
    rw [←e] at r ⊢
    exact power_cut ea eb r

theorem interpolate (hi : i ≤ k) (hk : k < N) {a b : O} (ea : E a) (eb : E b) (ab : a ≤ b)
    {u v : O} (hu : GenHull [baseN N] (fsN N i) a u)
    (hv : GenHull [baseN N] (fsN N k) b v) (h : u ≤ v) :
    ∃ y, u ≤ y ∧ y ≤ v ∧ GenHull [baseN N] (fsN N i) a y ∧
      GenHull [baseN N] (fsN N k) b y :=
  (remainders hi hk ea eb ab hu).all hv h


end LogicUnity.CrossRepo.ConeDownJointHull

#print axioms LogicUnity.CrossRepo.ConeDownJointHull.separate
#print axioms LogicUnity.CrossRepo.ConeDownJointHull.collapse
#print axioms LogicUnity.CrossRepo.ConeDownJointHull.remainders
#print axioms LogicUnity.CrossRepo.ConeDownJointHull.interpolate

