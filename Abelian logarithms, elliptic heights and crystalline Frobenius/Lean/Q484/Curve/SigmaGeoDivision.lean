import Q484.Curve.SigmaRegular
import Q484.Curve.FieldEndDivision

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct
attribute [local instance] schemePointZariski pointZariski
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private theorem sigma_tensor_domain {S : Type*} [Ring S]
    (h : ∀ s t : S, s * t = 0 → s = 0 ∨ t = 0) :
    NoZeroDivisors (ℚ ⊗[ℤ] S) := by
  constructor
  intro x y hxy
  obtain ⟨a,ha,s,hs⟩ := rationalTensor_denominator x
  obtain ⟨b,hb,t,ht⟩ := rationalTensor_denominator y
  have hz : rationalTensor S (s*t) = 0 := by
    rw [rationalTensor_mul,← hs,← ht,smul_mul_assoc,mul_smul_comm,hxy,smul_zero,smul_zero]
  obtain ⟨n,hn,hnz⟩ := (rationalTensor_eq_zero_iff (s*t)).mp hz
  rw [← smul_mul_assoc] at hnz
  rcases h _ _ hnz with he | he
  · left
    have e := congrArg (rationalTensor S) he
    rw [map_zsmul,← hs,map_zero,← Int.cast_smul_eq_zsmul ℚ,← Int.cast_smul_eq_zsmul ℚ] at e
    exact (smul_eq_zero.mp ((smul_eq_zero.mp e).resolve_left (by exact_mod_cast hn))).resolve_left
      (by exact_mod_cast ha)
  · right
    rw [he,map_zero,← Int.cast_smul_eq_zsmul ℚ] at ht
    exact (smul_eq_zero.mp ht).resolve_left (by exact_mod_cast hb)

variable {F : Type} [Field F] [IsAlgClosed F] (A : AbelianVariety F)

def sigmaGeoSimple : Prop :=
  ∀ H : AddSubgroup A.points, IsClosed (H : Set A.points) → IsConnected (H : Set A.points) →
    H = ⊥ ∨ H = ⊤

theorem sigma_geo_model_simple {k : Type} [Field k] [Algebra k F]
    (B : AbelianVariety k) (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom]
    (simple : sigmaGeoSimple A) : modelSimple A B iso := by
  exact fun H closed connected _ => simple H closed connected

theorem sigma_geo_surjective (simple : sigmaGeoSimple A) (s : fieldEndRing A F)
    (hs : s ≠ 0) : Function.Surjective s.val := by
  obtain ⟨g,hg,rfl⟩ := fieldEnd_surjective A F s
  have hi : fieldSpecMap F F = 𝟙 (Spec (.of F)) := by
    change Spec.map (𝟙 (CommRingCat.of F)) = _
    rw [Spec.map_id]
  have dich :
      (∀ x : A.pointsOver F, Additive.ofMul (x.toMul ≫ g) = 0) ∨
      Function.Surjective (fun x : A.pointsOver F => Additive.ofMul (x.toMul ≫ g)) := by
    unfold AbelianVariety.pointsOver
    rw [hi]
    let u := geomPointHom A A g
    have cl : IsClosed (u.range : Set A.points) := stoll_points_closed A.variety A g
    letI := A.points_connected
    have hc : Continuous u := pointZariski_continuous A.variety A.variety g
    rcases simple u.range cl (isConnected_range hc) with h | h
    · left
      intro x
      have hm : u x ∈ u.range := ⟨_,rfl⟩
      rw [h,AddSubgroup.mem_bot] at hm
      exact hm
    · right
      intro y
      have hy : y ∈ u.range := by rw [h]; exact AddSubgroup.mem_top y
      exact hy
  exact dich.resolve_left (fun h => hs (Subtype.ext (AddMonoidHom.ext h)))

theorem sigma_geo_domain (simple : sigmaGeoSimple A) :
    NoZeroDivisors (ℚ ⊗[ℤ] fieldEndRing A F) := by
  apply sigma_tensor_domain
  intro s t h
  by_cases ht : t = 0
  · exact Or.inr ht
  left
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro y
  obtain ⟨x,rfl⟩ := sigma_geo_surjective A simple t ht y
  exact congrArg (fun r : fieldEndRing A F => r.val x) h

private theorem sigma_unit_of_inner {R : Type*} [Ring R] [NoZeroDivisors R]
    (u : R) (hu : u ≠ 0) (h : ∃ v, u*v*u = u) : IsUnit u := by
  obtain ⟨v,hv⟩ := h
  have left : u*v = 1 := sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero
    (show (u*v-1)*u = 0 by rw [sub_mul,hv,one_mul,sub_self])).resolve_right hu)
  have right : v*u = 1 := sub_eq_zero.mp ((eq_zero_or_eq_zero_of_mul_eq_zero
    (show u*(v*u-1) = 0 by rw [mul_sub,← mul_assoc,hv,mul_one,sub_self])).resolve_left hu)
  exact ⟨⟨u,v,left,right⟩,rfl⟩

theorem sigma_geo_unit [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra F L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i], IsClosedImmersion i.left →
      ∃ (Y : AbelianVariety F) (φ : P.variety ⟶ Y.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (A : AbelianVariety F) (simple : sigmaGeoSimple A)
    (u : ℚ ⊗[ℤ] fieldEndRing A F) (hu : u ≠ 0) : IsUnit u := by
  letI := sigma_geo_domain A simple
  exact sigma_unit_of_inner u hu (sigma_inner_inverse L p ff polar A u)

end Q484.Curve
