import LogicUnity.CrossRepo.ReflectionCountableNativeMotion

/-! Native disjoint moving rows occur beyond every countable
initial prefix, with no large-cardinal hypothesis. -/
namespace LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UnboundedNativeMotion

open Ordinal Order Set
open CountableNativeCuts (Ω)
open CountableNativeMotion
open DiagramVirtual (induced induced_canonical closed_downward fact_iso pullback)
abbrev O := Ordinal.{0}

theorem ordinal_prefix_le {p o : O} {B : Set O} (pre : Set.Iic p⊆B)
    (f : B ≃o Set.Iio o) (z : Point p) :
    z.val≤(f ⟨z.val,pre (Set.mem_Iic.mpr z.prop)⟩).val := by
  let v (x : Point p) : O := (f ⟨x.val,pre (Set.mem_Iic.mpr x.prop)⟩).val
  have strict : StrictMono v := by
    intro x y xy
    exact f.strictMono (show (⟨x.val,pre (Set.mem_Iic.mpr x.prop)⟩ : B) <
      ⟨y.val,pre (Set.mem_Iic.mpr y.prop)⟩ from xy)
  have ext : ∀ x : O, ∀ xp : x≤p, x≤v ⟨x,xp⟩ := by
    intro x
    induction x using (wellFounded_lt (α:=O)).induction with
    | h x ih =>
      intro xp
      by_contra! bad
      let y := v ⟨x,xp⟩
      have yp := bad.le.trans xp
      have vt := strict (show (⟨y,yp⟩ : Point p)<⟨x,xp⟩ from bad)
      exact (not_lt_of_ge (ih y bad yp)) vt
  exact ext z.val z.prop

theorem native_anchored_ordinal {p : O} {B : Set O} [Countable B]
    (pre : Set.Iic p⊆B) {xs : List B} {l : ℕ} (h : Fact xs l) (nonempty : xs ≠ [])
    (above : ∀ x∈xs, p<x.val) :
    ∃ zs : List O, zs.length=xs.length ∧ Fact zs l ∧
      (∀ z∈zs, p<z) ∧ ∃ c<Ω, zs.getLast?=some c := by
  obtain ⟨o,oΩ,⟨e⟩⟩ := ordinal_chart (X:=B)
  have q : DiagramVirtual.Fact (xs.map e) l := by
    have hh : DiagramVirtual.Fact (Ω:=B) xs l := (DiagramVirtual.fact_eq (Ω:=B)).symm ▸ h
    have er : pullback e DiagramVirtual.Fact xs l := (fact_iso e).symm ▸ hh
    exact er
  have init : induced (DiagramVirtual.Fact (Ω:=O)) (Set.Iio o) = DiagramVirtual.Fact :=
    induced_canonical (closed_downward (DiagramVirtual.Fact (Ω:=O))
      (fun _ hx _ lt => lt.trans hx))
  let zs := xs.map (fun x => (e x).val)
  have v : DiagramVirtual.Fact zs l := by
    have ff : induced (DiagramVirtual.Fact (Ω:=O)) (Set.Iio o) (xs.map e) l := init.symm ▸ q
    simpa only [induced,List.map_map,Function.comp_def] using ff
  obtain ⟨z,zl⟩ : ∃ z, xs.getLast?=some z := Option.isSome_iff_exists.mp (by simpa using nonempty)
  have last : zs.getLast?=some (e z).val := by simp only [zs,List.getLast?_map,zl,Option.map_some]
  have cz := (e z).prop.trans oΩ
  refine ⟨zs,by simp [zs],(local_native_iff cz last _).mp v,?_,(e z).val,cz,last⟩
  intro z hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  have pB := pre (Set.mem_Iic.mpr (show p≤p from le_rfl))
  have pt : (⟨p,pB⟩ : B)<t := above t ht
  exact (ordinal_prefix_le pre e ⟨p,show p≤p from le_rfl⟩).trans_lt (e.strictMono pt)

theorem unbounded_disjoint_charts (p : O) (pb : p<Ω) (l : ℕ) (wide : 2≤l) :
    ∃ xs : List O, xs.length=2*l ∧ Fact xs l ∧ (∀ z∈xs, p<z) ∧
      ∃ c<Ω, xs.getLast?=some c := by
  obtain ⟨B,bc,pre,L,R,ll,rr,_,above,f⟩ :=
    DiagramVirtual.exists_anchored_even_fact_omega p pb (l-1) (by omega)
  letI := bc
  have eq : l-1+1=l := by omega
  rw [eq] at f ll rr
  have sz : (L++R).length=2*l := by rw [List.length_append,ll,rr]; omega
  have ne : L++R ≠ [] := by intro e; rw [e,List.length_nil] at sz; omega
  obtain ⟨xs,len,fx,px,roof⟩ := native_anchored_ordinal pre f ne above
  exact ⟨xs,len.trans sz,fx,px,roof⟩

/-- The critical heads, not merely roofs, of actual native moving
rows are cofinal in the first uncountable ordinal. -/
theorem unbounded_critical_heads (p : O) (pb : p<Ω) :
    ∃ a x b c : O, p<a ∧ c<Ω ∧ Fact [a,x,b,c] 2 := by
  obtain ⟨xs,len,f,px,z,zc,last⟩ := unbounded_disjoint_charts p pb 2 (by decide)
  rcases xs with _|⟨a,_|⟨x,_|⟨b,_|⟨c,rest⟩⟩⟩⟩
  all_goals try (simp at len)
  have emp : rest=[] := by apply List.length_eq_zero_iff.mp; simpa using len
  subst rest
  have eq : c=z := Option.some.inj last
  exact ⟨a,x,b,c,px a (by simp),eq.trans_lt zc,f⟩

end LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UnboundedNativeMotion

#print axioms LogicUnity.CrossRepo.ReflectionCertificates.DiagramRecursion.UnboundedNativeMotion.unbounded_critical_heads
