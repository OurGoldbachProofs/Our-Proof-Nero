import Q484.Rank.TensorLog
import Q484.Rank.SchemeChart
import Q484.Rank.BaseSimple

namespace Q484.Curve
open Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section

theorem rational_projector {R V : Type*} [Ring R] [AddCommGroup V] [Module ℚ V]
    (r : R →+ V) (faithful : Function.Injective r)
    (n : ℕ) (f : R) (hn : 0 < n) (hf : f * f = n • f)
    (hz : f ≠ 0) (hu : f ≠ n • (1 : R)) :
    ∃ e : TensorProduct ℤ ℚ R, e * e = e ∧ e ≠ 0 ∧ e ≠ 1 := by
  let j : R →ₐ[ℤ] TensorProduct ℤ ℚ R := Algebra.TensorProduct.includeRight
  have hj : Function.Injective j := by
    intro x y h
    change rationalTensor R x = rationalTensor R y at h
    apply faithful
    simpa only [rationalLift_apply] using congrArg (rationalLift r) h
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have he : j f * j f = (n : ℚ) • j f := by
    rw [← map_mul, hf, map_nsmul, Nat.cast_smul_eq_nsmul]
  refine ⟨(n : ℚ)⁻¹ • j f, ?_, ?_, ?_⟩
  · rw [smul_mul_assoc, mul_smul_comm, he, inv_smul_smul₀ hn']
  · intro h
    apply hz
    apply hj
    rw [map_zero]
    exact (smul_eq_zero.mp h).resolve_left (inv_ne_zero hn')
  · intro h
    apply hu
    apply hj
    have h' := congrArg (fun y : TensorProduct ℤ ℚ R => (n : ℚ) • y) h
    change (n : ℚ) • ((n : ℚ)⁻¹ • j f) = (n : ℚ) • (1 : TensorProduct ℤ ℚ R) at h'
    rw [smul_inv_smul₀ hn', Nat.cast_smul_eq_nsmul] at h'
    rw [map_nsmul, map_one]
    exact h'

private abbrev ACField := AlgebraicClosure ℚ

theorem poincare_reducibility (A : AbelianVariety ℚ)
    {V : Type*} [AddCommGroup V] [Module ℚ V]
    (r : endRing A ACField →+ V) (faithful : Function.Injective r)
    (integral :
      letI := baseTopology A ACField
      ∀ H : AddSubgroup (A.pointsOver ACField),
        IsClosed (H : Set (A.pointsOver ACField)) →
        IsConnected (H : Set (A.pointsOver ACField)) →
        (∀ σ : ACField ≃ₐ[ℚ] ACField, ∀ y ∈ H, σ • y ∈ H) →
        H ≠ ⊥ → H ≠ ⊤ →
        ∃ (n : ℕ) (f : endRing A ACField), 0 < n ∧ f * f = n • f ∧
          f ≠ 0 ∧ f ≠ n • (1 : endRing A ACField)) :
    letI := baseTopology A ACField
    ∀ H : AddSubgroup (A.pointsOver ACField),
      IsClosed (H : Set (A.pointsOver ACField)) →
      IsConnected (H : Set (A.pointsOver ACField)) →
      (∀ σ : ACField ≃ₐ[ℚ] ACField, ∀ y ∈ H, σ • y ∈ H) →
      H ≠ ⊥ → H ≠ ⊤ →
      ∃ e : rationalEnds A ACField, e * e = e ∧ e ≠ 0 ∧ e ≠ 1 := by
  intro H hc hk hg hb ht
  obtain ⟨n, f, hn, hf, hz, hu⟩ := integral H hc hk hg hb ht
  exact rational_projector r faithful n f hn hf hz hu

end
end Q484.Curve
