import Q484.Division.MarkedPlace
import Q484.Division.ReceivePadic

namespace Q484.Division
open NumberField IsDedekindDomain

theorem intPrime_isMaximal {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).IsMaximal := by
  let v : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime (by exact_mod_cast hp.ne_zero)).mpr
      (Nat.prime_iff_prime_int.mp hp), by simp [hp.ne_zero]⟩
  exact v.isMaximal

theorem markedPlace_above {Base F C : Type} [Field Base] [NumberField Base]
    [Field F] [NumberField F] [Algebra Base F] [NormedField C] [IsUltrametricDist C]
    (φ : Base →+* C) (ψ : F →+* C) (h : ∀ x, ψ (algebraMap Base F x) = φ x) :
    (markedPlace ψ).LiesOver (markedPlace φ) := by
  rw [Ideal.liesOver_iff, Ideal.under_def]
  ext a
  rw [Ideal.mem_comap, mem_markedPlace, mem_markedPlace,
    ← IsScalarTower.algebraMap_apply (𝓞 Base) (𝓞 F) F,
    IsScalarTower.algebraMap_apply (𝓞 Base) Base F, h]

theorem markedPlace_mem {Base F C : Type} [Field Base] [NumberField Base]
    [Field F] [NumberField F] [Algebra Base F] [NormedField C] [IsUltrametricDist C]
    (φ : Base →+* C) (ψ : F →+* C) (h : ∀ x, ψ (algebraMap Base F x) = φ x)
    {p : ℕ} (hp : p.Prime) (hn : ‖(p : C)‖ = (p : ℝ)⁻¹) :
    markedPlace ψ ∈ primesOverFinset (markedPlace φ) (𝓞 F) := by
  have : (markedPlace φ).IsMaximal := markedPlace_isMaximal φ hp hn
  exact (mem_primesOverFinset_iff (markedPlace_ne_bot φ hp hn) _).mpr
    ⟨markedPlace_isPrime ψ, markedPlace_above φ ψ h⟩

end Q484.Division
