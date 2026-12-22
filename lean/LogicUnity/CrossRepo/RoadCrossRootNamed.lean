import LogicUnity.CrossRepo.RoadCrossRootIndices

/-!
# Initial witnesses for all Mixed ranks and exact reindexing in a common band

The first result is existential. The second specifies the rebased
tape by a finite list of block repetitions and leaves a stub over it.
-/

namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc
open Ordinal LogicUnity.TrackA LogicUnity.TrackA.Raw RawBLPWellFormed RawPointerWords
open LogicUnity.Lanes.AstraA LogicUnity.Lanes.AstraA2
open RawStableFrontier RawCallOrder RawLiteralReach RawRankCutCertificates
open RawMacroLeaves (Ranked)
open BOPath BOPath.Above BOPath.Above.Words BOPath.Above.Product PointerCover.Stack
open BOPath.Successor
open BOPath.Notation (pathOf number path_number)
open Alexander313.Carlson (coreBound)
open Order (IsNormal)
open scoped Ordinal
private abbrev O := Ordinal.{0}

variable {T : ℕ → Pat} {F : O → O} {P U V W X : Pat} {a b z : O}
open LogicUnity.Lanes.AstraA6.BlockAmplification
open RawTransientClosure RawReplicaSweep
open BOGainMultiplication (stub)
variable {A B C D L R Y Z : Pat} {t : Row × ℕ}
variable {x y α β γ ξ η δ : O} {i j k m n p d : ℕ} {H G : O → O}

def ceilingRows (T : ℕ → Pat) (n : ℕ) :=
  factorRows ++ largeRows (lifted T n) (slot factorRows)

theorem power_name (g : Jumps T F) (l : (ω:O)^ξ < ceilingAt (stage F n)) :
    ∃ X c, Block X ((ω:O)^ξ) ∧ InPlace (ceilingRows T n) (initial X) ∧
      nameChild T (n,c)=some (stem++X) ∧ accepts T (n,c)=true ∧ denotes T (n,c) ((ω:O)^ξ) := by
  have t := ceiling_block (support g n)
  obtain ⟨X,h,d⟩ := carries t l
  obtain ⟨r,_⟩ := InPlace.under (pivot:=0) unit d t (by rw [lay_nil];exact t.root)
  rw [lay_nil,lay_nil] at r
  obtain ⟨xs,w⟩ := reach_walk r
  have p : stem++X <+: stem++initial X :=
    (List.prefix_append_right_inj _).mpr (List.prefix_append ..)
  obtain ⟨c,k⟩ := located_at g (n:=n) w (k:=(stem++X).length)
    (by simp;omega) (by simp [initial])
  rw [←List.prefix_iff_eq_take.mp p] at k
  obtain ⟨v,_,y,e,m,_⟩ := nameChild_sound g k
  rw [hasRankRaw_unique e h.rank] at m
  exact ⟨_,_,h,d,k,v,m⟩

theorem mixed_carried (g : Jumps T F) (u : Mixed) (v : u.legal) :
    ∃ X n c, Block X (u.rank F) ∧ InPlace (ceilingRows T n) (initial X) ∧
      nameChild T (n,c) = some (stem++X) ∧ accepts T (n,c)=true ∧ denotes T (n,c) (u.rank F) := by
  have e := (Mixed.exact g u v).eps
  obtain ⟨n,l⟩ := Ordinal.lt_iSup_iff.mp (Mixed.below_height g u)
  obtain ⟨X,c,h⟩ := power_name g (n:=n) (ξ:=u.rank F) (by rwa [e])
  rw [e] at h
  exact ⟨X,n,c,h⟩

theorem indices_named (g : Jumps T F) {p q : Mixed} {kids : Fin d → Mixed}
    {w : Word} (h : (Mixed.move p q d kids w).legal) (lo : zr F n ≤ p.rank F)
    (ha : p.rank F < zr F (n+1)) (hb : q.rank F < zr F (n+1))
    (hk : ∀ i, (kids i).rank F < zr F (n+1)) :
    ∃ V W ds c, let I := windowTape T (pb T n) V W ds
      Block V (p.rank F) ∧ Block W (q.rank F) ∧ Block I ((Mixed.move p q d kids w).rank F) ∧
      InPlace (pb T (n+1)) (ready I) ∧ nameChild T (0,c) = some (stem++I) ∧
      accepts T (0,c) = true ∧ denotes T (0,c) ((Mixed.move p q d kids w).rank F) := by
  obtain ⟨V,W,ds,u,v,k,i⟩ := mixed_indices g h lo ha hb hk
  obtain ⟨c,t⟩ := named_ready g k i
  exact ⟨_,_,_,_,u,v,k,i,t⟩

theorem seed_indices (g : Jumps T F) {w : Word} (h : Allowed (lower d w)) :
    ∃ V W ds c, nameChild T (0,c) = some (stem++windowTape T (pb T 0) V W ds) ∧
      accepts T (0,c) = true ∧ denotes T (0,c)
        ((Mixed.move .seed .seed d (fun _=>.seed) w).rank F) := by
  have a : Mixed.seed.rank F = zr F 0 := seed_rank g
  have b := a.trans_lt (zr_lt g 0)
  obtain ⟨V,W,ds,c,_,_,_,_,t⟩ := indices_named g (p:=.seed) (q:=.seed)
    (kids:=fun _ : Fin d=>.seed) (w:=w) ⟨trivial,trivial,fun _=>trivial,h⟩ a.ge b b (fun _=>b)
  exact ⟨V,W,ds,c,t⟩

end LogicUnity.CrossRepo.RoadCrossRoot.Calc

#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.power_name
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.mixed_carried
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.indices_named
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.seed_indices
