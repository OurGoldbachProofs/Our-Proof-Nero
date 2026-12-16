import Q484.Curve.StollPolarMaximal
import Q484.Rank.Upper

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Module MvPolynomial
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {k K : Type} [Field k] [Infinite k] [Field K] [Algebra k K]

theorem stoll_tangent_rank {n : ℕ} (U : Submodule k (Fin n → k))
    (W : Submodule K (Fin n → K))
    (inc : ∀ v ∈ U, algebraMap k K ∘ v ∈ W) :
    finrank k U ≤ finrank K W := by
  let b := Module.finBasis k U
  let B : Matrix (Fin n) (Fin (finrank k U)) k := Matrix.of fun i j => (b j).val i
  let x : Empty → K := Empty.elim
  let y : Empty → k := Empty.elim
  have hx : AlgebraicIndependent k x := algebraicIndependent_empty_type
  have hy : AlgebraicIndependent k y := algebraicIndependent_empty_type
  let M : Matrix (Fin n) (Fin (finrank k U)) (MvPolynomial Empty k) := B.map C
  have hK : M.map (aeval x) = B.map (algebraMap k K) := by ext i j; simp [M]
  have hk : M.map (aeval y) = B := by ext i j; simp [M]
  have h := generic_rank_eq M hx hy
  rw [hK,hk,Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols] at h
  have e : Submodule.span k (Set.range B.col) = U := by
    change Submodule.span k (Set.range (U.subtype ∘ b)) = U
    rw [Set.range_comp,← Submodule.map_span,b.span_eq,Submodule.map_top,Submodule.range_subtype]
  rw [e] at h
  rw [← h]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨j,rfl⟩
  exact inc _ (b j).property

theorem stoll_quotient_codimension {n : ℕ} (A H Y : AbelianVariety k)
    (i : H.variety ⟶ A.variety) [IsMonHom i] (π : A.variety ⟶ Y.variety) [IsMonHom π]
    (C : A.parameters (Fin n)) (good : A.goodParameters C)
    (eq : LinearMap.ker (factorDifferential Y A π) = LinearMap.range (factorDifferential A H i))
    (codim : finrank k (subgroupLie H A i C) + 2 ≤ n) :
    1 < finrank k (lieSpace Y.variety Y.origin) := by
  obtain ⟨m,D,hD⟩ := Y.exists_goodParameters
  letI : FiniteDimensional k (lieSpace Y.variety Y.origin) :=
    FiniteDimensional.of_injective (lieParameterEquiv Y D hD).toLinearMap (lieParameterEquiv Y D hD).injective
  letI : FiniteDimensional k (lieSpace A.variety A.origin) :=
    FiniteDimensional.of_injective (lieParameterEquiv A C good).toLinearMap (lieParameterEquiv A C good).injective
  have dim := (factorDifferential Y A π).finrank_range_add_finrank_ker
  have bound := Submodule.finrank_le (LinearMap.range (factorDifferential Y A π))
  have sz := card_eq_lie_finrank A C good
  rw [Fintype.card_fin] at sz
  rw [subgroupLie_eq,LinearMap.range_comp,← eq] at codim
  let U := LinearMap.ker (factorDifferential Y A π)
  let F := (Q484.Spread.chartDerivative C).comp U.subtype
  have inj : Function.Injective F := good.2.1.comp U.subtype_injective
  have e := LinearMap.finrank_range_of_inj inj
  unfold F at e
  rw [LinearMap.range_comp,Submodule.range_subtype] at e
  unfold U at e
  rw [e] at codim
  omega

end Q484.Curve
