import Balance

/-! Split the finite calculation to keep the kernel's memory use modest. -/
namespace TernaryReturn

theorem combine {es : List Edge} {ps qs : List Key}
    (a : checkBins es ps = true) (b : checkBins es qs = true) :
    checkBins es (ps ++ qs) = true := by
  unfold checkBins at *
  rw [List.all_append, a, b]
  rfl

theorem chunk {es : List Edge} {ps : List Key} (n k : ℕ)
    (a : checkBins es ((ps.drop n).take k) = true)
    (b : checkBins es (ps.drop (n+k)) = true) :
    checkBins es (ps.drop n) = true := by
  rw [← List.drop_drop] at b
  simpa only [List.take_append_drop] using combine a b

variable {A : Type*} [AddCommMonoid A]

theorem cost_congr (side : Edge → Word) {f g : Word → A} {es : List Edge}
    (hfg : ∀ e ∈ es, f (side e) = g (side e)) :
    cost side f es = cost side g es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    rw [cost, cost, hfg e List.mem_cons_self, ih (fun x hx => hfg x (List.mem_cons_of_mem _ hx))]

variable [LinearOrder A] [IsOrderedCancelAddMonoid A]

/-- The score formula only has to hold on the tested endpoints. -/
theorem restricted {ks : List Key} {es : List Edge} {k : ℕ}
    (ne : es ≠ []) (ok : es.all (valid k) = true) (hc : checkBins es ks = true)
    (inScope : Word → Bool)
    (h : es.all (fun e => inScope e.src && inScope e.dst) = true)
    {f g : Word → A} (hg : Score ks g)
    (hfg : ∀ w : Word, inScope w = true → f w = g w) : ¬ Descends f := by
  intro hd
  have strict := strict_cost hd (g := f) (fun _ _ => rfl) ne ok
  have scope (e) (he : e ∈ es) := Bool.and_eq_true_iff.mp (List.all_eq_true.mp h e he)
  have hs := cost_congr Edge.src (es := es) (f := f) (g := g)
    (fun e he => hfg _ (scope e he).1)
  have ht := cost_congr Edge.dst (es := es) (f := f) (g := g)
    (fun e he => hfg _ (scope e he).2)
  exact strict.ne (ht.trans ((cost_eq hc hg).symm.trans hs.symm))

end TernaryReturn
