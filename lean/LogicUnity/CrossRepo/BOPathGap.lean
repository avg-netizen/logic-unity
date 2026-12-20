import LogicUnity.CrossRepo.BOPathSize
import LogicUnity.CrossRepo.BOPathNoDeletion

/-!
# Strict prefix and limit comparison without a leaf hypothesis

Every row lost along a live address costs at least one successor if
deletion is unavailable. Comparing successive expansions now gives
a whole omega of room above each individual child.
-/

namespace LogicUnity.CrossRepo.BOPath
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2 LogicUnity.Lanes.AstraA7
open RawBLPWellFormed RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open scoped Ordinal
private abbrev O := Ordinal.{0}
variable {P Q R U D : Pat} {i m n k : ℕ} {x y a b : O}

open DotConeDescent (E_prefix_at)

theorem short_rank (v : Valid P) (p : NoDel P) (r : HasRankRaw P a) (t : HasRankRaw Q b)
    (e : rawStep P i = some Q) (h : Q.length < P.length) :
    Q.length+1 = P.length ∧ a = b+1 := by
  have d := (short_call v e h).resolve_right p.here
  have y : i=0 ∧ P.dropLast=Q := by simpa [rawStep,d] using e
  obtain ⟨_,rfl⟩ := y
  refine ⟨by rw [List.length_dropLast];omega,hasRankRaw_unique r (.succ d t)⟩

theorem length_charge (v : Valid P) (p : NoDel P) (r : HasRankRaw P a)
    (t : HasRankRaw Q b) (w : Reaches P Q) :
    b + ((P.length-Q.length : ℕ) : O) ≤ a := by
  induction w generalizing a with
  | refl => simp [hasRankRaw_unique t r]
  | @tail X Y w step ih =>
    obtain ⟨d,l,k⟩ := rank_below_call r step
    obtain ⟨i,e⟩ := step
    have u := ih (raw_call_valid v e) (p.child e) k
    rcases lt_or_ge X.length Y.length with h|h
    · obtain ⟨sz,eq⟩ := short_rank v p r k e h
      rw [eq]
      refine le_trans ?_ (add_le_add u (le_refl (1 : O)))
      rw [add_assoc,←Nat.cast_succ]
      exact add_le_add_right (by exact_mod_cast (show Y.length-Q.length ≤ X.length-Q.length+1 by omega)) _
    · exact le_trans (add_le_add_right
        (by exact_mod_cast (show Y.length-Q.length ≤ X.length-Q.length by omega)) _) (u.trans l)

theorem prefix_charge (v : Valid P) (s : Stable P) (p : NoDel P) (r : HasRankRaw P a)
    (t : HasRankRaw Q b) (pre : Q <+: P) (l : 2 ≤ Q.length) :
    b + ((P.length-Q.length : ℕ) : O) ≤ a := by
  have w := RawStablePrefixAccess.complete_prefix_reached v s ⟨_,r⟩ l pre.length_le
  have d : P.take Q.length = Q := by
    obtain ⟨D,eq⟩ := pre
    rw [←eq,List.take_left]
  rw [d] at w
  exact length_charge v p r t w

theorem prefix_gap (v : Valid P) (s : Stable P) (p : NoDel P) (r : HasRankRaw P a)
    (t : HasRankRaw Q b) (pre : Q <+: P) (l : 2 ≤ Q.length) (h : Q.length < P.length) :
    b + 1 ≤ a := by
  have u := prefix_charge v s p r t pre l
  exact le_trans (add_le_add_right
    (by exact_mod_cast (show 1 ≤ P.length-Q.length by omega)) b) u

theorem limit_gap (v : Valid P) (s : Stable P) (p : NoDel P) (r : HasRankRaw P a)
    (t : HasRankRaw Q b) (tag : Raw.case P = .limit)
    (e : E P (i+1) = some Q) : b + ω ≤ a := by
  cases r with
  | zero c | del c _ | succ c _ | trans c _ _ => rw [tag] at c; cases c
  | lim f qs _ es rs =>
    have d := Option.some.inj ((es i).symm.trans e)
    subst Q
    have eq : b = f i := hasRankRaw_unique t (rs i)
    have step (j : ℕ) : f j + 1 ≤ f (j+1) := by
      have g : rawStep P (j+1) = some (qs (j+1)) := by simp [rawStep,tag,es]
      have w : rawStep P j = some (qs j) := by simp [rawStep,tag,es]
      exact prefix_gap (raw_call_valid v g) (raw_stable v s ⟨_,g⟩) (p.child g)
        (rs (j+1)) (rs j) (E_prefix_at (Nat.le_succ _) (es j) (es (j+1)))
        (raw_call_valid v w).base_len (longer v tag (es j) (es (j+1)))
    have many (k : ℕ) : f i+(k:O)≤f (i+k) := by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [Nat.cast_succ,←add_assoc]
        exact (add_le_add ih le_rfl).trans (step (i+k))
    rw [eq,←iSup_natCast,Ordinal.add_iSup]
    exact Ordinal.iSup_le fun k=>(many k).trans (Ordinal.le_iSup f (i+k))


end LogicUnity.CrossRepo.BOPath

#print axioms LogicUnity.CrossRepo.BOPath.short_rank
#print axioms LogicUnity.CrossRepo.BOPath.length_charge
#print axioms LogicUnity.CrossRepo.BOPath.prefix_charge
#print axioms LogicUnity.CrossRepo.BOPath.prefix_gap
#print axioms LogicUnity.CrossRepo.BOPath.limit_gap

