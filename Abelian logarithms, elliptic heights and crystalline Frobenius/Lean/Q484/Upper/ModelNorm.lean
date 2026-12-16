import Q484.Upper.ChainData
import Q484.Upper.SignedSum

namespace Q484.Upper
open Q484.Spectral Q484.Quant

variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {s d : ℕ}
    {τ : K →ₐ[ℚ] ℂ} {g : K ≃ₐ[F] K} {base : Entry s d → K} {P B : ℝ}

theorem ChainData.modelNorm_le {model : Entry s d → ℂ} (cert : ChainData τ g base model P)
    (hP : 0 ≤ P) (hB : arrayNorm (fun j => orbitEmbedding τ g (base j)) + 1 ≤ B) :
    arrayNorm model ≤ B := by
  let T := fun j => orbitEmbedding τ g (base j)
  have he : arrayNorm (T - model) ≤ 1 :=
    cert.bound.trans (Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (neg_nonpos.mpr hP))
  have rev : arrayNorm (model - T) = arrayNorm (T - model) := by
    unfold arrayNorm arraySq
    simp only [Pi.sub_apply, norm_sub_rev (model _) (T _)]
  have ht := arrayNorm_add_le T (model - T)
  rw [show T + (model - T) = model by abel, rev] at ht
  exact ht.trans ((add_le_add le_rfl he).trans hB)

theorem ChainData.modelNorm {model : Entry s d → ℂ} (cert : ChainData τ g base model P)
    (hP : 0 ≤ P) (hB : arrayNorm (fun j => orbitEmbedding τ g (base j)) + 1 ≤ B) :
    arrayNorm model + 1 ≤ B + 1 :=
  add_le_add (cert.modelNorm_le hP hB) le_rfl

theorem signedModelNorm {model : (K ≃ₐ[F] K) → Entry s d → ℂ}
    (bad : Finset (K ≃ₐ[F] K)) (hP : 0 ≤ P)
    (hB : ∀ v : K →ₐ[ℚ] ℂ, arrayNorm (fun j => v (base j)) + 1 ≤ B)
    (hcert : ∀ g ∈ bad, Nonempty (ChainData τ g base (model g) P))
    (u : ↥bad × Bool) :
    arrayNorm (signedArrays model bad u) + 1 ≤ B + 1 := by
  obtain ⟨cert⟩ := hcert u.1.val u.1.property
  have h := cert.modelNorm hP (hB (orbitEmbedding τ u.1.val))
  unfold signedArrays
  split
  · exact h
  · simpa [arrayNorm, arraySq] using h

end Q484.Upper
