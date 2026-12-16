import Q484.Stopping.Frequency

namespace Q484.Stopping

/-- L1234. For every integral form that vanishes on the stopped lattice,
the congruence tests force every small coefficient to be zero.
The preimage of a complementary subspace is represented by C l. -/
theorem integral_frequency_zero {V ι : Type*} [AddCommGroup V]
    (s : Finset ℤ) (C : ℤ → Submodule ℤ V) (W : Submodule ℤ V)
    (e : ι → V) (E D F : V →ₗ[ℤ] ℤ) (q N : ℤ)
    (hN : N ≠ 0) (hpos : ∀ l ∈ s, 0 < l)
    (hp : Set.Pairwise (↑s : Set ℤ) (fun a b => IsCoprime a b))
    (hq : ∀ l ∈ s, IsCoprime l q)
    (hC : ∀ l ∈ s, ∀ v, l • v ∈ C l)
    (hsum : ∀ l ∈ s, W ⊔ C l = ⊤)
    (hw : ∀ v ∈ W, F v = 0)
    (hD : ∀ v, (∏ l ∈ s, l) * D v = N * F v)
    (ht : ∀ v, q ∣ E v → (∀ t ∈ s, v ∈ C t) → N ∣ D v)
    (hb : ∀ i, |F (e i)| < ∏ l ∈ s, l) :
    (fun i => F (e i)) = 0 := by
  refine frequency_integral_exclusion s hp _ hb ?_
  intro i l hl
  have hmem : e i ∈ W ⊔ C l := by rw [hsum l hl]; exact Submodule.mem_top
  obtain ⟨w, hw', c, hc, he⟩ := Submodule.mem_sup.mp hmem
  have hr : (∏ t ∈ s.erase l, t) ≠ 0 := Finset.prod_ne_zero_iff.mpr
    (fun t ht' => (hpos t (Finset.mem_of_mem_erase ht')).ne')
  have hd : ∀ v, l * (∏ t ∈ s.erase l, t) * D v = N * F v := by
    intro v
    rw [Finset.mul_prod_erase s (fun t : ℤ => t) hl]
    exact hD v
  exact frequency_complement_test F (z := 0) hN hr (hq l hl)
    (by simpa only [smul_zero, add_zero] using he.symm) (hw w hw') D hd
    (frequency_scaled_test s C hC E D hc ht)

end Q484.Stopping

