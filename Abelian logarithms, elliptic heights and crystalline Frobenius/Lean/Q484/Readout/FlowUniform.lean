import Q484.Smooth.SimplexMass

namespace Q484.Readout
open MvPolynomial Q484.Smooth

theorem flowUniform {K ρ : Type} [Field K] [NumberField K] [Finite ρ] {n : ℕ}
    (P : Fin n → ρ → MvPolynomial ρ K) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ σ : K →+* ℂ, ∀ i j, simplexMass (MvPolynomial.map σ (P i j)) ≤ B := by
  classical
  let f := fun t : (K →+* ℂ) × Fin n × ρ =>
    simplexMass (MvPolynomial.map t.1 (P t.2.1 t.2.2))
  obtain ⟨B,hB⟩ := (Set.finite_range f).bddAbove
  refine ⟨max 1 B, le_max_left _ _, ?_⟩
  intro σ i j
  exact le_trans (hB (show f (σ,i,j) ∈ Set.range f from ⟨_, rfl⟩)) (le_max_right _ _)

theorem flowEval {K R L ρ : Type} [Field K] [CommRing R] [Field L]
    [Algebra K R] [Algebra K L] (ev : R →+* L)
    (he : ∀ x : K, ev (algebraMap K R x) = algebraMap K L x)
    (ψ : L →+* ℂ) (x : ρ → R) (p : MvPolynomial ρ K) :
    ψ (ev (aeval x p)) = eval (fun i => ψ (ev (x i)))
      (MvPolynomial.map (ψ.comp (algebraMap K L)) p) := by
  have h : (ψ.comp ev).comp (aeval x : MvPolynomial ρ K →ₐ[K] R).toRingHom =
      (eval (fun i => ψ (ev (x i)))).comp (MvPolynomial.map (ψ.comp (algebraMap K L))) := by
    ext <;> simp [he]
  exact DFunLike.congr_fun h p

end Q484.Readout

