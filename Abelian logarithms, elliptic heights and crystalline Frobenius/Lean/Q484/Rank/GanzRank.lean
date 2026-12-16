import Q484.Rank.PowerTopology
import Q484.Rank.AlgebraicPower
import Q484.Rank.Milne
import Q484.Rank.Tensor
import Q484.Rank.PadicChart
import Q484.Rank.LogChart

namespace Q484.Rank
open Module Q484.Geometry TopologicalSpace
open scoped Classical CategoryTheory.MonObj
noncomputable section

/-- §11. A non-dense cyclic subgroup would give a nonzero row with torsion value. -/
theorem ganz_chart_of_allPlaces (p : ℕ) [Fact p.Prime]
    {K E : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [NontriviallyNormedField E] [CharZero E] [NormedAlgebra ℚ_[p] E]
    [CompleteSpace E] [IsAlgClosed E] [Algebra K E]
    (main : allPlacesAbelianLogarithm) (hd : Dense {z : E | IsAlgebraic ℚ_[p] z})
    (A : AbelianVariety ℚ) (B : AbelianVariety K)
    {D ι₁ ρ : Type} [DivisionRing D] [Algebra ℚ D] [CharZero D]
    [Fintype ι₁] [DecidableEq ι₁] [Fintype ρ]
    [Module D (TensorProduct ℤ ℚ A.points)]
    [IsScalarTower ℚ D (TensorProduct ℤ ℚ A.points)]
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ A.points)]
    [Module D (ρ → ℚ)] [IsScalarTower ℚ D (ρ → ℚ)]
    [TopologicalSpace (A.pointsOver ℚ_[p])] [IsTopologicalAddGroup (A.pointsOver ℚ_[p])]
    [CompactSpace (A.pointsOver ℚ_[p])]
    (b : Basis ι₁ D (TensorProduct ℤ ℚ A.points))
    (T₀ : D → (ρ → ℚ) →ₗ[ℚ] (ρ → ℚ))
    (T₁ : D → (ρ → ℚ_[p]) →ₗ[ℚ_[p]] (ρ → ℚ_[p]))
    (hT : ∀ (d : D) (v : ρ → ℚ), T₀ d v = d • v)
    (hext : ∀ d (v : ρ → ℚ), T₁ d (fun i => algebraMap ℚ ℚ_[p] (v i)) =
      fun i => algebraMap ℚ ℚ_[p] (T₀ d v i))
    (L : (TensorProduct ℤ ℚ A.points) →ₗ[ℚ] (ρ → ℚ_[p])) (hfun : ∀ (d : D) (v : (TensorProduct ℤ ℚ A.points)), L (d • v) = T₁ d (L v))
    {V : Type*} [AddCommGroup V] [Module D V]
    (equiv : B.points ≃+ (ι₁ → A.pointsOver K)) (x : ι₁ → A.pointsOver K)
    (r : (A.pointsOver K) →+ V) (j : (TensorProduct ℤ ℚ A.points) →ₗ[D] V) (hj : Function.Injective j) (hb : ∀ i, r (x i) = j (b i))
    (maps : AddSubgroup ((ι₁ → (A.pointsOver K)) →+ (A.pointsOver K)))
    (components : ∀ f ∈ maps, ∀ i, ∃ d : D,
      (rowComponent f i ≠ 0 → d ≠ 0) ∧ ∀ z, r (rowComponent f i z) = d • r z)
    (hdetect : letI := powerTopology B equiv
               ¬ Dense (AddSubgroup.zmultiples x : Set (ι₁ → A.pointsOver K)) →
                 ∃ f ∈ maps, f ≠ 0 ∧ ∃ m : ℕ, 0 < m ∧ m • f x = 0)
    {g : ℕ} (C : B.parameters (Fin g)) (hc : B.goodParameters C)
    (f : B.points →+ (Fin g → E)) (hn : B.normalizedLog p C f)
    (sel : ι₁ × ρ ≃ Fin g)
    (hz : ∀ i : ι₁ × ρ, f (equiv.symm x) (sel i) =
      algebraMap ℚ_[p] E (L (b i.1) i.2))
    (log : A.pointsOver ℚ_[p] →+ (ρ → ℚ_[p])) (hlog : Continuous log)
    (he : ∀ x, log (A.extend ℚ_[p] x) = L (rationalTensor A.points x))
    (Γ : AddSubgroup A.points) (U : AddSubgroup (A.pointsOver ℚ_[p]))
    (hU : IsOpen (U : Set (A.pointsOver ℚ_[p]))) :
    ∃ S : Submodule ℚ_[p] (ρ → ℚ_[p]),
      finrank ℚ_[p] S = min (Fintype.card ρ) (finrank ℤ Γ) ∧
      log '' (closure ((Γ.map (A.extend ℚ_[p]) : AddSubgroup (A.pointsOver ℚ_[p])) : Set (A.pointsOver ℚ_[p])) ∩ (U : Set (A.pointsOver ℚ_[p]))) ⊆ (S : Set (ρ → ℚ_[p])) ∧
      IsOpen {y : S | (y : ρ → ℚ_[p]) ∈ log '' (closure ((Γ.map (A.extend ℚ_[p]) : AddSubgroup (A.pointsOver ℚ_[p])) : Set (A.pointsOver ℚ_[p])) ∩ (U : Set (A.pointsOver ℚ_[p])))} := by
  have hi : LinearIndependent D (fun i => r (x i)) := by
    simp only [hb]
    exact b.linearIndependent.map' j (LinearMap.ker_eq_bot.mpr hj)
  have hx : B.cyclicDense (equiv.symm x) := by
    apply powerDenseTransfer B equiv x
    letI := powerTopology B equiv
    by_contra h
    obtain ⟨u, hu, hne, m, hm, heq⟩ := hdetect h
    obtain ⟨c, hc', heval⟩ := row_of_components r _ components u hu hne
    have hr := congrArg r heq
    rw [map_nsmul, heval, map_zero] at hr
    exact hc' (independent_row_of_multiple hi hm hr)
  have hcoord := joint_of_allPlaces main hd B C hc f hn _ hx sel
    (fun i => L (b i.1) i.2) hz
  obtain ⟨n, v, hind, hgen⟩ := exists_rational_generators Γ (rationalTensor A.points)
    (fun y => (rationalTensor_eq_zero_iff y).mp)
  have hA : ∀ (d : D) (w : ρ → ℚ) i, (d • w : ρ → ℚ) i = ∑ s, rationalMatrix (T₀ d) i s * w s := by
    intro d w i
    rw [← hT]
    exact rationalMatrix_apply (T₀ d) w i
  have hr := local_log_dimension b (fun d => rationalMatrix (T₀ d)) hA L
    (log_matrix_action T₀ T₁ hext L hfun) hcoord (rationalTensor A.points)
    (A.extend ℚ_[p]) log hlog he Γ U hU v hind hgen
  rw [integral_finrank_eq Γ (rationalTensor A.points) v hind hgen] at hr
  obtain ⟨H, hclosed, heq⟩ := closed_chart_subgroup (Γ.map (A.extend ℚ_[p])) U hU log hlog
  rw [← heq] at hr ⊢
  exact ⟨Submodule.span ℚ_[p] (H : Set (ρ → ℚ_[p])), hr, Submodule.subset_span,
    open_in_padic_span p H hclosed⟩

end
end Q484.Rank




