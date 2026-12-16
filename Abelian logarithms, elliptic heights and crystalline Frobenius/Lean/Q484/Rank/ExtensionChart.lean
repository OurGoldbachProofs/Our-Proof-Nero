import Q484.Geometry.Bost
import Q484.Geometry.GlobalCover
import Q484.Spread.ChartGood

namespace Q484.Rank
open Q484.Geometry Q484.Geometry.VectorExtension Q484.Spread
variable {K : Type} [Field K] {A : AbelianVariety K}

theorem extension_chart (E : VectorExtension A) :
    ∃ n : ℕ, ∃ C : E.parameters (Fin n), E.goodParameters C := by
  obtain ⟨_, D, hD⟩ := A.exists_goodParameters
  obtain ⟨n, C, _, _, hC, _⟩ := E.adapted_chart D hD
  exact ⟨n, C, hC⟩

theorem extension_chart_dimension (E : VectorExtension A) {n : ℕ}
    (C : E.parameters (Fin n)) (hC : E.goodParameters C) :
    n = Module.finrank K (lieSpace E.total E.origin) := by
  rw [(LinearEquiv.ofBijective (chartDerivative C) hC.2).finrank_eq,
    Module.finrank_pi, Fintype.card_fin]

theorem universal_chart (A : AbelianVariety K) (h : BostClassification A) :
    ∃ E : VectorExtension A, E.universal ∧
      ∃ n : ℕ, ∃ C : E.parameters (Fin n), E.goodParameters C := by
  obtain ⟨E, hu⟩ := exists_universal_of_classification h
  exact ⟨E, hu, extension_chart E⟩

theorem universal_of_realization {d : ℕ}
    (cl : ∀ E : VectorExtension A, (Fin d → K) →ₗ[K] E.kernelCoordinates)
    (realize : ∀ (n : ℕ) (c : (Fin d → K) →ₗ[K] (Fin n → K)), ∃ (E : VectorExtension A)
      (j : (Fin n → K) ≃ₗ[K] E.kernelCoordinates), cl E = j.toLinearMap.comp c)
    (arrowsClass : ∀ E F : VectorExtension A, Nonempty (arrows E F ≃ classMaps cl E F)) :
    ∃ E : VectorExtension A, E.universal ∧ E.degree = d := by
  obtain ⟨E,e,he⟩ := realize d LinearMap.id
  have hid : cl E = e.toLinearMap := by simpa using he
  refine ⟨E, universal_of_unique_arrows E ?_, ?_⟩
  · intro F
    obtain ⟨a⟩ := arrowsClass E F
    obtain ⟨u,hu⟩ := unique_classMap_of_equiv cl E F e hid
    refine ⟨a.symm u, fun g => a.injective ?_⟩
    rw [a.apply_symm_apply]
    exact hu _
  · simpa only [kernelCoordinates, Module.finrank_pi, Fintype.card_fin] using e.finrank_eq.symm

end Q484.Rank
