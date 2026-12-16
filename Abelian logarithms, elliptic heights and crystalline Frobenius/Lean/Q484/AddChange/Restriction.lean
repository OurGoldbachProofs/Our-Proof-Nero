import Q484.Division.ValuedCompletion

namespace Q484.AddChange
open NumberField Q484.Division

variable (K : Type) [Field K] [NumberField K] {F : Type} [Field F]
    [NumberField F] [Algebra K F] (v : FinitePlace F)

/-- In the ideal-norm normalization, the exponent on restriction is ef. -/
theorem finiteRestriction :
    ∃ w : FinitePlace K, ∃ t : ℝ, 0 < t ∧
      ∀ z : K, v (algebraMap K F z) = (w z) ^ t := by
  let q := v.maximalIdeal
  let p : IsDedekindDomain.HeightOneSpectrum (𝓞 K) :=
    ⟨q.asIdeal.under (𝓞 K), inferInstance, Ideal.under_ne_bot (𝓞 K) q.ne_bot⟩
  letI : q.asIdeal.LiesOver p.asIdeal := by
    change q.asIdeal.LiesOver (q.asIdeal.under (𝓞 K))
    infer_instance
  let n := q.asIdeal.ramificationIdx (𝓞 K) * q.asIdeal.inertiaDeg (𝓞 K)
  have hn : 0 < n := mul_pos (q.asIdeal.ramificationIdx_pos (𝓞 K))
    (q.asIdeal.inertiaDeg_pos (𝓞 K))
  refine ⟨FinitePlace.equivHeightOneSpectrum.symm p, n, by exact_mod_cast hn, ?_⟩
  intro z
  rw [Real.rpow_natCast]
  have he : FinitePlace.equivHeightOneSpectrum.symm q = v :=
    FinitePlace.mk_maximalIdeal v
  exact (congrArg (fun u : FinitePlace F => u (algebraMap K F z)) he.symm).trans
    (FinitePlace.equivHeightOneSpectrum_symm_apply_algebraMap p q z)

theorem finiteRealization :
    ∃ (L : Type) (_ : NormedField L) (_ : IsUltrametricDist L)
      (_ : Algebra K L) (σ : F →ₐ[K] L), ∀ z : F, ‖σ z‖ = v z := by
  let L := ValuedCompletion v.val
  letI : IsUltrametricDist L := valuedCompletion_ultra v.val (fun x y => v.add_le x y)
  letI : Algebra K L := ((algebraMap F L).comp (algebraMap K F)).toAlgebra
  let σ : F →ₐ[K] L := { algebraMap F L with commutes' := fun _ => rfl }
  exact ⟨L, inferInstance, inferInstance, inferInstance, σ, norm_valuedCompletion v.val⟩

/-- Simultaneous input for the finite branch of division_bounds. -/
theorem finiteExtension :
    ∃ (w : FinitePlace K) (t : ℝ), 0 < t ∧
      ∃ (L : Type) (_ : NormedField L) (_ : IsUltrametricDist L)
        (_ : Algebra K L) (σ : F →ₐ[K] L),
        (∀ z : F, ‖σ z‖ = v z) ∧ (∀ z : K, ‖algebraMap K L z‖ = (w z) ^ t) := by
  obtain ⟨w, t, ht, hw⟩ := finiteRestriction K v
  obtain ⟨L, hL, hu, ha, σ, hσ⟩ := finiteRealization K v
  refine ⟨w, t, ht, L, hL, hu, ha, σ, hσ, ?_⟩
  intro z
  rw [← σ.commutes z, hσ, hw]

end Q484.AddChange
