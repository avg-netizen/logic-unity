import LogicUnity.CrossRepo.RoadCrossRootTailFinds
import LogicUnity.CrossRepo.RoadCrossRootWqoEComp
/-!
# CROSS-ROOT: tails of rows (h,j,·,·)/1, 6: the order for `OrdG`

* **`orderG`**: one partial recursive relation on tapes: it is decided on all pairs from `OrdG`, it is a well-quasi-order on `OrdG`, and a yes is right for the rank, on every pair.

It compares the two stand-ins by `covE` (`orderE`). So it is read from the stand-ins and not from the rows of the two tapes.
-/
namespace LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail
open LogicUnity.TrackA LogicUnity.TrackA.Raw LogicUnity.CrossRepo.RawCallOrder LogicUnity.CrossRepo.RoadCrossRoot.Comp

theorem orderG : ∃ le : Pat × Pat →. Bool, Partrec le ∧ (∀ P Q, OrdG P → OrdG Q → (le (P,Q)).Dom) ∧
    (∀ f : ℕ → Pat, (∀ n, OrdG (f n)) → ∃ i j, i < j ∧ true ∈ le (f i,f j)) ∧
    ∀ P Q (x y : Ordinal.{0}), true ∈ le (P,Q) → HasRankRaw P x → HasRankRaw Q y → x ≤ y := by
  obtain ⟨f,c,s,d⟩ := right_ordG.named
  obtain ⟨e1,e2,e3,e4⟩ := orderE
  have hit : ∀ P, OrdG P → ∃ P', P' ∈ f P := fun P h => Part.dom_iff_mem.mp (d P h)
  refine ⟨fun q => (f q.1).bind fun a => (f q.2).bind fun b => prE (a,b),?_,fun P Q p q => ?_,fun g h => ?_,fun P Q x y h hx hy => ?_⟩
  · exact (c.comp .fst).bind ((c.comp (Computable.snd.comp .fst)).bind (e1.comp ((Computable.snd.comp .fst).pair .snd)).to₂).to₂
  · obtain ⟨P',a⟩ := hit P p
    obtain ⟨Q',b⟩ := hit Q q
    obtain ⟨t,m⟩ := Part.dom_iff_mem.mp (e2 P' Q' (s P P' a).1 (s Q Q' b).1)
    exact Part.dom_iff_mem.mpr ⟨t,Part.mem_bind a (Part.mem_bind b m)⟩
  · choose k hk using fun n => hit (g n) (h n)
    obtain ⟨i,j,l,m⟩ := e3 k fun n => (s _ _ (hk n)).1
    exact ⟨i,j,l,Part.mem_bind (hk i) (Part.mem_bind (hk j) m)⟩
  · obtain ⟨P',a,h⟩ := Part.mem_bind_iff.mp h
    obtain ⟨Q',b,h⟩ := Part.mem_bind_iff.mp h
    obtain ⟨_,⟨x',r,r'⟩,_⟩ := s P P' a
    obtain ⟨_,⟨y',q,q'⟩,_⟩ := s Q Q' b
    rw [hasRankRaw_unique hx r,hasRankRaw_unique hy q]
    exact e4 P' Q' x' y' h r' q'
end LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail
#print axioms LogicUnity.CrossRepo.RoadCrossRoot.Calc.Gen.Tail.orderG
