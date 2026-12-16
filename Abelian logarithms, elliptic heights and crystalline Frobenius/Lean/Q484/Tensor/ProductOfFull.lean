import Q484.Tensor.ProductComparison

namespace Q484.Tensor
open Q484.Spectral
open scoped Classical

theorem productOfFull {Γ : Type*} {Δ : Set (ℝ × ℝ) → ℝ} {G : Γ → WholePlane Δ}
    (h : fullComparison G) : productComparison G := by
  intro S _ p hp ap D _ J _ support hs A _ hA read
  let anchor : ∀ j, ↥(support j) := fun j => ⟨(hs j).choose,(hs j).choose_spec⟩
  refine h S p hp ap D (∀ i, D i) (Equiv.refl _) J support anchor A hA read _ ?_
  intro x
  by_cases hex : ∃ a : ∀ j, A j, ∀ i j (hi : i ∈ support j), read i (x i) j hi = a j
  · rw [ite_eq_left hex, Complex.ofReal_one]
    obtain ⟨a,ha⟩ := hex
    symm
    apply Finset.prod_eq_one
    intro j _
    exact ite_eq_left (fun i hi => (ha i j hi).trans (ha _ j (anchor j).property).symm)
  · rw [ite_eq_right hex, Complex.ofReal_zero]
    symm
    by_contra hne
    apply hex
    refine ⟨fun j => read (anchor j).val (x (anchor j).val) j (anchor j).property, ?_⟩
    intro i j hi
    by_contra hij
    apply hne
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    exact ite_eq_right (fun h' => hij (h' i hi))

end Q484.Tensor

