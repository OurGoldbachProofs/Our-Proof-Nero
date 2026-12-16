import Q484.Rank.KernelTangent
import Q484.Rank.ExtensionDerivative
import Q484.Rank.ExtensionChart

namespace Q484.Rank
open CategoryTheory Q484.Geometry Q484.Local Q484.Spread
variable {K : Type} [Field K] {A : AbelianVariety K} (E : VectorExtension A)

theorem extension_lie_dimension :
    Module.finrank K (lieSpace E.total E.origin) =
      E.degree + Module.finrank K (lieSpace A.variety A.origin) := by
  have := E.tangent_finite
  obtain ⟨f,hf⟩ := kernel_tangent_linear E
  have hi : Function.Injective f := by
    intro c b h
    apply kernelDual_injective E
    rw [← hf, ← hf, h]
  have hk : LinearMap.ker (extensionDerivative E) = LinearMap.range f := by
    ext v
    rw [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro h
      have hp := extensionDerivative_point E v
      rw [h, tangentPoint_zero_vector] at hp
      obtain ⟨c,hc⟩ := (kernelDual_iff E _ (tangentPoint_base v)).mpr
        ⟨tangentPoint_zero v, hp.symm⟩
      exact ⟨c, tangentPoint_injective ((hf c).trans hc)⟩
    · rintro ⟨c,rfl⟩
      apply tangentPoint_injective
      rw [extensionDerivative_point, tangentPoint_zero_vector, hf]
      exact ((kernelDual_iff E _ (kernelDual_base E c)).mp ⟨c,rfl⟩).2
  rw [← (extensionDerivative E).finrank_range_add_finrank_ker, hk,
    LinearMap.range_eq_top.mpr (extensionDerivative_surjective E),
    finrank_top, LinearMap.finrank_range_of_inj hi, Module.finrank_pi, Fintype.card_fin, add_comm]

theorem extension_parameter_dimension {n : ℕ} (C : E.parameters (Fin n)) (hC : E.goodParameters C) :
    n = E.degree + Module.finrank K (lieSpace A.variety A.origin) :=
  (extension_chart_dimension E C hC).trans (extension_lie_dimension E)

theorem extension_parameter_double {n : ℕ} (C : E.parameters (Fin n)) (hC : E.goodParameters C)
    (hd : E.degree = Module.finrank K (lieSpace A.variety A.origin)) :
    n = 2 * Module.finrank K (lieSpace A.variety A.origin) := by
  rw [extension_parameter_dimension E C hC, hd, two_mul]

end Q484.Rank
