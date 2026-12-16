import Q484.Curve.IncidenceOrder

namespace Q484.Curve

open Module Cardinal
universe u
variable {F ι : Type*} {K L : Type u} [Field F] [Field K] [Field L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]

/-- In characteristic zero, a nonzero derivation of a curve function
field over algebraically closed constants has exactly those constants. -/
theorem curve_derivation_constants [IsAlgClosed F] [CharZero K]
    (hk : Algebra.trdeg F K ≤ 1) (D : Derivation F K K) (hD : D ≠ 0)
    (z : K) (hz : D z = 0) : ∃ b : F, z = algebraMap F K b := by
  let C : IntermediateField F K :=
    { carrier := {x | D x = 0}
      zero_mem' := map_zero D
      one_mem' := D.map_one_eq_zero
      add_mem' := fun {x y} hx hy => by
        change D x = 0 at hx
        change D y = 0 at hy
        show D (x + y) = 0
        rw [map_add, hx, hy, add_zero]
      mul_mem' := fun {x y} hx hy => by
        change D x = 0 at hx
        change D y = 0 at hy
        show D (x * y) = 0
        rw [D.leibniz, hx, hy, smul_zero, smul_zero, add_zero]
      algebraMap_mem' := fun r => D.map_algebraMap r
      inv_mem' := fun {x} hx => by
        change D x = 0 at hx
        show D x⁻¹ = 0
        rw [D.leibniz_inv, hx, smul_zero] }
  have htr : Algebra.trdeg C K ≠ 0 := by
    intro h
    let _ : Algebra.IsAlgebraic C K := trdeg_eq_zero_iff.mp h
    let d : Derivation C K K := Derivation.mk'
      { toFun := D
        map_add' := map_add D
        map_smul' := by
          intro a b
          have ha : D (algebraMap C K a) = 0 := a.property
          change D (a • b) = a • D b
          rw [Algebra.smul_def, Algebra.smul_def, D.leibniz, ha, smul_zero,
            add_zero, smul_eq_mul] }
      (fun x y => D.leibniz x y)
    apply hD
    ext x
    change d x = 0
    have hmin := d.map_aeval (minpoly C x) x
    rw [minpoly.aeval, map_zero, smul_eq_mul] at hmin
    exact (mul_eq_zero.mp hmin.symm).resolve_left
      ((Algebra.IsSeparable.isSeparable C x).aeval_derivative_ne_zero (minpoly.aeval C x))
  have hc : Algebra.trdeg F C = 0 := by
    by_contra hn
    rw [← trdeg_add_eq F C (A := K)] at hk
    have htwo : (1 : Cardinal.{u}) + 1 ≤ 1 :=
      (add_le_add (Cardinal.one_le_iff_ne_zero.mpr hn)
        (Cardinal.one_le_iff_ne_zero.mpr htr)).trans hk
    norm_num at htwo
  let _ : Algebra.IsAlgebraic F C := trdeg_eq_zero_iff.mp hc
  have hsur : Function.Bijective (algebraMap F C) := IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨b, hb⟩ := hsur.2 (⟨z, hz⟩ : C)
  refine ⟨b, ?_⟩
  exact congrArg (fun w : C => (w : K)) hb.symm

variable [Fintype ι]

theorem curve_incidence_order_of_derivation [IsAlgClosed F] [CharZero K] {E : Type*} [AddCommGroup E] [Module L E] [CharZero L]
    (V : Submodule L E) (c : ℕ → E) (hzero : c 0 ∈ V)
    (a : ι → ℕ) (P S T : ∀ j, Submodule L (Fin (a j) → L))
    (hS : differentialCoeffs c 0 ∈ V → ∀ j, S j ≤ P j)
    (hT : differentialCoeffs c 1 ∈ V → ∀ j, T j ≤ P j)
    (r : ι → ℕ) (hr : ∀ j, finrank L (P j) = r j)
    (e : ∀ j, (Fin (r j) ⊕ Fin (a j - r j)) ≃ Fin (a j))
    (x : (Σ j, Fin (r j) × Fin (a j - r j)) → L)
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (hgraph : ∀ j z, z ∈ P j → ∀ q,
      z (e j (.inr q)) = ∑ t, z (e j (.inl t)) * x ⟨j, t, q⟩)
    (W J : ∀ j, Submodule K ((Fin (r j) ⊕ Fin (a j - r j)) → K))
    (hW : ∀ j, S j = curveRowExtension (e j) (W j))
    (hJ : ∀ j, S j ⊔ T j = curveRowExtension (e j) (J j))
    (i : ι) (hi : finrank L (P i) < a i)
    (A : (Fin (a i) → F) →ₗ[F] K) (hinj : Function.Injective A)
    (D : Derivation F K K) (hD : D ≠ 0)
    (t u v : L) (ht : t ≠ 0) (hu : u ≠ 0)
    (hval : (fun j => t * algebraMap K L (A (Pi.single j 1))) ∈ S i)
    (hder : (fun j => u * algebraMap K L (D (A (Pi.single j 1))) +
      v * algebraMap K L (A (Pi.single j 1))) ∈ T i) :
    (ExactIntegralOrder V c 1 ∨ ExactIntegralOrder V c 2) ∧
      (2 ≤ ∑ j, finrank K (W j) * (a j - r j) → ExactIntegralOrder V c 1) := by
  exact curve_incidence_order V c hzero a P S T hS hT r hr e x hx hk hgraph W J hW hJ
    i hi A hinj D (curve_derivation_constants hk D hD) t u v ht hu hval hder

end Q484.Curve


