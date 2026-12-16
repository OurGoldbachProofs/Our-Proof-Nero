import Mathlib

namespace Q484.Readout

/-- Lines 1331–1333. Enumerate the occurrences of each variable once,
independently of the commutative monoid in which the monomial is evaluated. -/
theorem exists_monomial_word {σ : Type*} {k : ℕ} (d : σ →₀ ℕ) (hd : d.degree = k) :
    ∃ w : Fin k → σ, ∀ (K : Type) [CommMonoid K] (z : σ → K),
      d.prod (fun i n => z i ^ n) = ∏ i, z (w i) := by
  classical
  have hcard : Fintype.card (Σ i : ↥d.support, Fin (d i.val)) = k := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    change (∑ i ∈ d.support.attach, d i.val) = k
    rw [Finset.sum_attach d.support (fun i => d i)]
    exact hd
  let e := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun j => (e j).1.val, ?_⟩
  intro K _ z
  rw [e.prod_comp (fun i => z i.1.val), Fintype.prod_sigma]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact (Finset.prod_attach d.support (fun i => z i ^ d i)).symm

end Q484.Readout
