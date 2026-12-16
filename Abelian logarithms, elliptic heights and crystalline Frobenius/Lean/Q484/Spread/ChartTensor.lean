import Q484.Geometry.ChooseChart

open Module
open scoped TensorProduct
namespace Q484.Spread

variable {F K : Type} [Field F] [Field K] [Algebra F K]
  {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
  {ι : Type} [Fintype ι]

theorem dual_basis_tensor_equiv (K : Type) [Field K] [Algebra F K] (b : Basis ι F (Dual F V)) :
    ∃ T : (K ⊗[F] V) ≃ₗ[K] (ι → K), ∀ v i, T (1 ⊗ₜ[F] v) i = algebraMap F K (b i v) := by
  classical
  let P : (K ⊗[F] V) →ₗ[K] (ι → K) := LinearMap.pi fun i => Dual.baseChange K (b i)
  have he (v : V) (i : ι) : P (1 ⊗ₜ[F] v) i = algebraMap F K (b i v) := by
    change Dual.baseChange K (b i) (1 ⊗ₜ[F] v) = _
    simp [Dual.baseChange, Algebra.smul_def]
  have hb := Q484.Geometry.dual_coordinates_bijective b
  let f : V →ₗ[F] (ι → F) := LinearMap.pi fun i => b i
  have hd : finrank K (K ⊗[F] V) = finrank K (ι → K) := by
    calc
      _ = finrank F V := Module.finrank_baseChange
      _ = finrank F (ι → F) := (LinearEquiv.ofBijective f hb).finrank_eq
      _ = _ := by simp only [Module.finrank_pi_fintype, Module.finrank_self]
  have hs : Function.Surjective P := by
    intro z
    choose v hv using fun i : ι => hb.2 (fun j => if i = j then 1 else 0)
    have hx (i j : ι) : b j (v i) = if i = j then 1 else 0 := congrFun (hv i) j
    refine ⟨∑ i, z i • ((1 : K) ⊗ₜ[F] v i), ?_⟩
    funext j
    simp [map_sum, he, hx, Finset.sum_apply, mul_ite]
  exact ⟨LinearEquiv.ofBijective P
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := P) hd).mpr hs, hs⟩, he⟩

end Q484.Spread
