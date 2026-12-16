import Q484.ExtensionsFull.IntegerGlobal
import Q484.Upper.PhysicalModel

namespace Q484.ExtensionsFull
open Q484.General Q484.Upper Q484.Compression Q484.Criterion Q484.Tensor
open Q484.Smooth Q484.Readout Matrix MvPolynomial NumberField

theorem actual_letter_bound {F X W Ξ : Type} [Field F] [NumberField F]
    [Fintype X] [DecidableEq X] {m s m₂ size : ℕ}
    (places : Finset (Ideal (𝓞 F)))
    (letters : Ideal (𝓞 F) → Ξ → Matrix X X (MvPolynomial W F))
    (k d : ℕ) (coeffMass : ℝ)
    (hk : 0 < k)
    (encode : Fin (m*s) × Bool → ((Fin k → ℤ) ⊕ Finset (Fin k)) → Ξ)
    (hfamily : ∀ v ∈ places, ∀ (L₀ : List Ξ), L₀.length ≤ k * (3 * 2^k) →
      (∃ t, ∀ q ∈ L₀, ∃ l, boundedLetter m₂ l ∧ encode t l = q) → ∀ i j,
      let p := (L₀.map (letters v)).prod i j
      p.totalDegree ≤ d ∧ ∀ τ : F →ₐ[ℚ] ℂ, ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤ coeffMass)
    (grid : Ideal (𝓞 F) → W → Fin size → ℤ) (gridBound : ℝ)
    (hgrid : ∀ v ∈ places, ∀ i j, |(grid v i j : ℝ)| ≤ gridBound)
    (v : Ideal (𝓞 F)) (hv : v ∈ places) (node : W → Fin size) (φ : F →ₐ[ℚ] ℂ) :
    ∀ t l, boundedLetter m₂ l → ∀ i j,
      ‖((letters v (encode t l)).map (eval (fun i => (grid v i (node i) : F)))).map
        φ.toRingHom i j‖ ≤ coeffMass * (max 1 gridBound)^d := by
  intro t l hl i j
  have h := hfamily v hv [encode t l] (by change 0 < k * (3 * 2^k); positivity)
    ⟨t,by intro q hq; simp only [List.mem_singleton] at hq; subst q; exact ⟨l,hl,rfl⟩⟩ i j
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one] at h
  exact integer_grid_eval φ.toRingHom (grid v) gridBound (hgrid v hv) node
    (letters v (encode t l) i j) h.1 (h.2 φ)

end Q484.ExtensionsFull


