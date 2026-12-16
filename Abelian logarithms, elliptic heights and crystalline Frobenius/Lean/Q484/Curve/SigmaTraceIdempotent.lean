import Mathlib

namespace Q484.Curve
open Module

variable {F V W I : Type*} [Field F] [AddCommGroup V] [Module F V]
  [AddCommGroup W] [Module F W] [Fintype I]

theorem sigmaTraceSum [FiniteDimensional F V] (e : I → Module.End F V)
    (he : ∀ i, e i * e i = e i) :
    LinearMap.trace F V (∑ i, e i) =
      ((∑ i, finrank F (LinearMap.range (e i)) : ℕ) : F) := by
  rw [map_sum,Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ =>
    ((LinearMap.isProj_range_iff_isIdempotentElem (e i)).mpr (he i)).trace

theorem sigmaTraceIdempotentOfRank [FiniteDimensional F V] (e : I → Module.End F V)
    (he : ∀ i, e i * e i = e i)
    (h : ((∑ i, finrank F (LinearMap.range (e i)) : ℕ) : F) ≠ 0) :
    ∑ i, e i ≠ 0 := by
  intro hz
  apply h
  rw [← sigmaTraceSum e he,hz,map_zero]

theorem sigmaTraceIdempotent [CharZero F] [FiniteDimensional F V] [Nonempty I]
    (e : I → Module.End F V) (he : ∀ i, e i * e i = e i) (hn : ∀ i, e i ≠ 0) :
    ∑ i, e i ≠ 0 := by
  apply sigmaTraceIdempotentOfRank e he
  apply Nat.cast_ne_zero.mpr
  apply ne_of_gt
  apply Finset.sum_pos _ Finset.univ_nonempty
  intro i _
  obtain ⟨x,hx⟩ : ∃ x, e i x ≠ 0 := by
    by_contra! h
    exact hn i (LinearMap.ext h)
  letI : Nontrivial (LinearMap.range (e i)) :=
    ⟨⟨⟨e i x,x,rfl⟩,0,fun h => hx (congrArg Subtype.val h)⟩⟩
  exact Module.finrank_pos

theorem sigmaTraceIdempotentRing {A : Type*} [Ring A] [Algebra F A]
    [CharZero F] [FiniteDimensional F A] [Nonempty I]
    (e : I → A) (he : ∀ i, e i * e i = e i) (hn : ∀ i, e i ≠ 0) :
    ∑ i, e i ≠ 0 := by
  let r := (Algebra.lsmul F F A : A →ₐ[F] Module.End F A)
  have h (i : I) : r (e i) ≠ 0 := by
    intro hz
    have hv : e i * 1 = 0 := DFunLike.congr_fun hz (1 : A)
    exact hn i ((mul_one _).symm.trans hv)
  intro hz
  apply sigmaTraceIdempotent (fun i => r (e i)) (fun i => by rw [← map_mul,he]) h
  rw [← map_sum,hz,map_zero]

theorem sigmaTraceNotUnit (e : I → Module.End F V) (π : V →ₗ[F] W)
    (hπ : π ≠ 0) (hz : ∀ i x, π (e i x) = 0) :
    ¬ IsUnit (∑ i, e i) := by
  rintro ⟨u,hu⟩
  apply hπ
  apply LinearMap.ext
  intro x
  have h (v : V) : π ((∑ i, e i) v) = 0 := by
    simp only [LinearMap.sum_apply,map_sum,hz,Finset.sum_const_zero]
  have he := h ((↑(u⁻¹) : Module.End F V) x)
  rw [← hu,← mul_apply_eq_comp,Units.mul_inv,one_apply_eq_self] at he
  exact he

theorem sigmaTraceNotUnitRing {A : Type*} [Ring A]
    (ρ : A →+* Module.End F V) (e : I → A) (π : V →ₗ[F] W)
    (hπ : π ≠ 0) (hz : ∀ i x, π (ρ (e i) x) = 0) :
    ¬ IsUnit (∑ i, e i) := by
  intro h
  apply sigmaTraceNotUnit (fun i => ρ (e i)) π hπ hz
  rw [← map_sum]
  exact h.map ρ

end Q484.Curve
