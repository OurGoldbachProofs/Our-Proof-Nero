import Q484.Curve.StollCodimension
import Q484.Curve.LogSpanActual

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Spread Q484.Local Module
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem stoll_dense_log {k K : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Algebra k K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (A Y : AbelianVariety k) (π : A.variety ⟶ Y.variety)
    [IsMonHom π] [LocallyOfFiniteType π.left] [Surjective π.left]
    (Γ : AddSubgroup A.points) (fg : ∃ S : Finset A.points, AddSubgroup.closure (S : Set A.points) = Γ)
    (dense : Dense (Γ : Set A.points))
    {d : ℕ} (C : Y.parameters (Fin d)) (good : Y.goodParameters C)
    (log : Y.points →+ (Fin d → K)) (hn : Y.normalizedLog p C log)
    (zero : ∀ x ∈ Γ, log (mapPoints A Y π x) = 0) :
    ∀ y, log y = 0 := by
  classical
  obtain ⟨S,rfl⟩ := fg
  let q := mapPoints A Y π
  have tor (x : S) : ∃ m : ℕ, 0 < m ∧ m • q x = 0 :=
    (extensionLog_zero_iff_torsion Y.trivialExtension p C (Y.trivial_goodParameters C good)
      log hn (q x)).mp (zero x (AddSubgroup.subset_closure x.property))
  choose m pos kill using tor
  let N := ∏ x : S, m x
  have hp : 0 < N := Finset.prod_pos (fun i _ => pos i)
  let g := N • q
  have sub : AddSubgroup.closure (S : Set A.points) ≤ g.ker := by
    rw [AddSubgroup.closure_le]
    intro x hx
    let z : S := ⟨x,hx⟩
    obtain ⟨b,hb⟩ := Finset.dvd_prod_of_mem m (Finset.mem_univ z)
    change N • q z = 0
    rw [show N = m z * b from hb,mul_comm,mul_smul,kill,smul_zero]
  have cont : Continuous g := (Y.continuous_nsmul N).comp
    (show Continuous q from pointZariski_continuous A.variety Y.variety π)
  letI := stoll_points_t1 Y
  have cl : IsClosed (g.ker : Set A.points) := isClosed_singleton.preimage cont
  intro y
  obtain ⟨x,rfl⟩ := quotient_points_surjective A Y π y
  have e : N • q x = 0 := closure_minimal (show (AddSubgroup.closure (S : Set A.points) : Set A.points) ⊆
    (g.ker : Set A.points) from sub) cl (dense x)
  have h := congrArg log e
  rw [map_nsmul,map_zero,← Nat.cast_smul_eq_nsmul K] at h
  exact (smul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr hp.ne')

variable {k K : Type} [Field k] [CharZero k] [IsAlgClosed k]
    [Algebra.IsAlgebraic ℚ k] [NontriviallyNormedField K] [CharZero K] [CompleteSpace K]
    [Algebra k K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]

theorem stoll_dense_threshold (A H Y : AbelianVariety k)
    (i : H.variety ⟶ A.variety) [IsMonHom i]
    (π : A.variety ⟶ Y.variety) [IsMonHom π] [LocallyOfFiniteType π.left] [Surjective π.left]
    (Γ : AddSubgroup A.points) (fg : ∃ S : Finset A.points, AddSubgroup.closure (S : Set A.points) = Γ)
    (dense : Dense (Γ : Set A.points))
    {n : ℕ} (C : A.parameters (Fin n)) (good : A.goodParameters C)
    (L : A.points →+ (Fin n → K)) (hn : A.normalizedLog p C L)
    (proper : finrank K (Submodule.span K (L '' (Γ : Set A.points))) < n)
    (inside : ∀ v ∈ subgroupLie H A i C, algebraMap k K ∘ v ∈ Submodule.span K (L '' (Γ : Set A.points)))
    (eq : LinearMap.ker (factorDifferential Y A π) = LinearMap.range (factorDifferential A H i)) :
    finrank k (subgroupLie H A i C) + 2 ≤ n := by
  let W := Submodule.span K (L '' (Γ : Set A.points))
  let U := subgroupLie H A i C
  have le : finrank k U ≤ finrank K W := stoll_tangent_rank U W inside
  change finrank K W < n at proper
  change finrank k U + 2 ≤ n
  by_contra! small
  have e : finrank k U = finrank K W := by omega
  obtain ⟨d,D,hD⟩ := Y.exists_goodParameters
  obtain ⟨log,hl,_⟩ := Y.exists_unique_normalizedLog (L := K) p D hD
  let M := A.trivialExtension.coordinateMatrix C (A.trivial_goodParameters C good)
    (D.pull π (MonObj.one_comp (X := fieldSource k) π))
  let F := Matrix.toLin' (M.map (algebraMap k K))
  let V := Submodule.span K ((fun v : Fin n → k => algebraMap k K ∘ v) '' (U : Set (Fin n → k)))
  have VW : V ≤ W := Submodule.span_le.mpr (by rintro _ ⟨x,hx,rfl⟩; exact inside x hx)
  have hV := stoll_tangent_rank U V (fun v hv => Submodule.subset_span ⟨v,hv,rfl⟩)
  have WV : W ≤ V := (Submodule.eq_of_le_of_finrank_le VW (e.ge.trans hV)).ge
  have he : M = LinearMap.toMatrix' ((chartDerivative D).comp
      ((factorDifferential Y A π).comp (lieParameterEquiv A C good).symm.toLinearMap)) := by
    ext r j
    let v := A.trivialExtension.coordinateVector C (A.trivial_goodParameters C good) j
    have hj : (lieParameterEquiv A C good).symm (Pi.single j 1) = v := by
      apply (lieParameterEquiv A C good).injective
      rw [LinearEquiv.apply_symm_apply]
      exact (A.trivialExtension.coordinateVector_spec C (A.trivial_goodParameters C good) j).symm
    obtain ⟨w,hw,hc⟩ := mono_push A Y π D v
    have hw' : factorDifferential Y A π v = w := tangentPoint_injective
      ((TraceTangent.projected_exists Y.variety A.variety Y.origin A.origin π
        (MonObj.one_comp (X := fieldSource k) π) v).choose_spec.trans hw.symm)
    change chartDerivative (D.pull π (MonObj.one_comp (X := fieldSource k) π)) v r =
      chartDerivative D (factorDifferential Y A π ((lieParameterEquiv A C good).symm (Pi.single j 1))) r
    rw [hj,hw',hc]
  have zero : V ≤ LinearMap.ker F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨v,hv,rfl⟩
    have mv : Matrix.toLin' M v = 0 := by
      rw [he,Matrix.toLin'_toMatrix']
      unfold U at hv
      rw [subgroupLie_eq,LinearMap.range_comp,← eq] at hv
      obtain ⟨z,hz,rfl⟩ := hv
      change chartDerivative D (factorDifferential Y A π
        ((lieParameterEquiv A C good).symm (lieParameterEquiv A C good z))) = 0
      rw [LinearEquiv.symm_apply_apply,LinearMap.mem_ker.mp hz,map_zero]
    apply LinearMap.mem_ker.mpr
    funext r
    simpa [F,Matrix.toLin'_apply,Matrix.mulVec,dotProduct] using
      congrArg (algebraMap k K) (congrFun mv r)
  have all := stoll_dense_log p A Y π Γ fg dense D hD log hl (by
    intro x hx
    change log (Additive.ofMul (x.toMul ≫ π)) = 0
    rw [A.normalizedLog_natural Y π C good D hD p L hn log hl x]
    exact LinearMap.mem_ker.mp (zero (WV (Submodule.subset_span ⟨x,hx,rfl⟩))))
  have total : W = ⊤ := by
    rw [← log_span_actual A p C good L hn]
    apply le_antisymm (Submodule.span_mono (Set.image_subset_range _ _))
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    refine quotient_kernel_extend M W ?_ ?_
    · intro v hv
      rw [he,Matrix.toLin'_toMatrix'] at hv
      apply inside
      rw [subgroupLie_eq,LinearMap.range_comp,← eq]
      exact ⟨(lieParameterEquiv A C good).symm v,LinearMap.mem_ker.mpr
        (hD.2.1 (hv.trans (map_zero (chartDerivative D)).symm)),(lieParameterEquiv A C good).apply_symm_apply v⟩
    · exact LinearMap.mem_ker.mpr ((A.normalizedLog_natural Y π C good D hD p L hn log hl x).symm.trans (all _))
  rw [total] at proper
  simp at proper

end Q484.Curve


