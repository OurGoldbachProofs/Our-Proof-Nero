import Q484.Stopping.Frequency

namespace Q484.Stopping

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

theorem lattice_frequency_tests (s : Finset ℤ) (C : ℤ → Submodule ℤ (κ → ℤ))
    (hC : ∀ l ∈ s, ∀ v : κ → ℤ, l • v ∈ C l)
    (d : κ → ℤ) (e : κ) {q N : ℤ}
    (ht : ∀ v : κ → ℤ, q ∣ v e → (∀ l ∈ s, v ∈ C l) → N ∣ ∑ i, d i * v i) :
    N ∣ q * (∏ l ∈ s, l) * d e ∧
    ∀ i, i ≠ e → N ∣ (∏ l ∈ s, l) * d i := by
  have test (i : κ) (a : ℤ) (ha : (∏ l ∈ s, l) ∣ a) (he : i = e → q ∣ a) :
      N ∣ a * d i := by
    let v : κ → ℤ := fun j => if j = i then 1 else 0
    have hq : q ∣ (a • v) e := by
      by_cases h : e = i
      · simpa [Pi.smul_apply, v, h] using he h.symm
      · simp [Pi.smul_apply, v, h]
    have hc : ∀ l ∈ s, a • v ∈ C l := by
      intro l hl
      have hl' : l ∣ ∏ t ∈ s, t := Finset.dvd_prod_of_mem (fun t : ℤ => t) hl
      obtain ⟨r, hr⟩ := hl'.trans ha
      rw [hr, mul_smul]
      exact hC l hl _
    simpa [Pi.smul_apply, v, mul_ite, ite_mul, mul_comm] using ht (a • v) hq hc
  refine ⟨test e _ (dvd_mul_left _ _) (fun _ => dvd_mul_right _ _), ?_⟩
  intro i hi
  exact test i _ (dvd_refl _) (fun h => (hi h).elim)

theorem lattice_frequency_coordinates (s : Finset ℤ) (C : ℤ → Submodule ℤ (κ → ℤ))
    (hC : ∀ l ∈ s, ∀ v : κ → ℤ, l • v ∈ C l)
    (d : κ → ℤ) (e : κ) {q N : ℤ} (hN : 0 < N) (hq : 0 < q)
    (hs : 0 < ∏ l ∈ s, l) (hd : ∀ i, |d i| < N)
    (ht : ∀ v : κ → ℤ, q ∣ v e → (∀ l ∈ s, v ∈ C l) → N ∣ ∑ i, d i * v i) :
    ∃ (j : ℤ) (f : κ → ℤ), |j| < q * (∏ l ∈ s, l) ∧ f e = 0 ∧
      (∀ i, |f i| < ∏ l ∈ s, l) ∧
      ∀ i, q * (∏ l ∈ s, l) * d i = N * ((if i = e then j else 0) + q * f i) := by
  obtain ⟨he, ho⟩ := lattice_frequency_tests s C hC d e ht
  exact frequency_coordinates e hN hq hs d hd he ho

end Q484.Stopping

