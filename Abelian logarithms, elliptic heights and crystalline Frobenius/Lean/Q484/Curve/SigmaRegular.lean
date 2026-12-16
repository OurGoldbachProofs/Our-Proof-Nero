import Q484.Curve.SigmaSplitActual
import Q484.Curve.FieldEndRepresentation
import Q484.Rank.DivisionAlgebra

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

theorem sigma_tensor_inverse {S : Type} [Ring S]
    (h : ∀ a : S, ∃ (b : S) (n : ℕ), 0 < n ∧ a*b*a = n • a)
    (u : ℚ ⊗[ℤ] S) : ∃ v, u*v*u = u := by
  obtain ⟨m,hm,a,ha⟩ := rationalTensor_denominator u
  obtain ⟨b,n,hn,e⟩ := h a
  rw [← Int.cast_smul_eq_zsmul ℚ] at ha
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  refine ⟨(n : ℚ)⁻¹ • ((m : ℚ) • rationalTensor S b),?_⟩
  apply smul_right_injective (ℚ ⊗[ℤ] S) hm'
  dsimp only
  have shift : (m : ℚ) • ((rationalTensor S a * rationalTensor S b) * u) =
      (rationalTensor S a * rationalTensor S b) * ((m : ℚ) • u) := by rw [mul_smul_comm]
  rw [← smul_mul_assoc,← smul_mul_assoc,ha,mul_smul_comm,smul_mul_assoc,
    mul_smul_comm,smul_mul_assoc,shift,ha,← rationalTensor_mul,← rationalTensor_mul,
    e,map_nsmul,← Nat.cast_smul_eq_nsmul ℚ,inv_smul_smul₀ hn']

variable  {F : Type} [Field F] [IsAlgClosed F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra F L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (ff : ∀ P : AbelianVariety F, P.MilneFiniteFlat)
    (polar : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i], IsClosedImmersion i.left →
      ∃ (Y : AbelianVariety F) (φ : P.variety ⟶ Y.variety),
        IsMonHom φ ∧ IsFinite (i ≫ φ).left ∧ Surjective (i ≫ φ).left ∧ Etale (i ≫ φ).left)
    (A : AbelianVariety F)

include L p ff polar in
theorem sigma_integral_inverse (a : fieldEndRing A F) :
    ∃ (b : fieldEndRing A F) (n : ℕ), 0 < n ∧ a*b*a = n • a := by
  obtain ⟨f,mf,rfl⟩ := fieldEnd_surjective A F a
  obtain ⟨Y,π,i,mπ,mi,cl,ft,sur,e⟩ := stoll_image_factor A f
  obtain ⟨s,ms,t,ht,sec⟩ := sigma_split_actual L p ff polar A Y π (quotient_points_surjective A Y π)
  obtain ⟨Z,φ,mφ,fi,si,et⟩ := polar A Y i cl
  obtain ⟨n,g,_,hn,mg,inv,_,_⟩ := quotient_isogeny_inverse Y Z (i ≫ φ)
  let b := φ ≫ g ≫ s
  have mb : IsMonHom b := by unfold b; infer_instance
  refine ⟨fieldEnd A F b,n*t,Nat.mul_pos hn ht,?_⟩
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro x
  have ev (r : ℕ) : (r • fieldEnd A F f).val x = r • (fieldEnd A F f).val x := by
    induction r with
    | zero => rw [zero_smul,zero_smul]; rfl
    | succ r ih =>
      rw [succ_nsmul,succ_nsmul]
      exact congrArg (fun z => z + (fieldEnd A F f).val x) ih
  change Additive.ofMul (((x.toMul ≫ f) ≫ b) ≫ f) = ((n*t) • fieldEnd A F f).val x
  rw [ev,mul_smul]
  let y : Y.pointsOver F := Additive.ofMul (x.toMul ≫ π)
  have h1 : ((y.toMul ≫ i) ≫ φ) ≫ g = (n • y).toMul := by
    rw [Category.assoc y.toMul i φ,Category.assoc,inv,Y.multiplication_apply,natCast_zsmul]
  have h2 : ((n • y).toMul ≫ s) ≫ π = (t • (n • y)).toMul := by
    rw [Category.assoc,sec,Y.multiplication_apply,natCast_zsmul]
  change Additive.ofMul (((x.toMul ≫ f) ≫ b) ≫ f) = n • t • Additive.ofMul (x.toMul ≫ f)
  rw [← e,← Category.assoc x.toMul]
  change Additive.ofMul (((y.toMul ≫ i) ≫ φ ≫ g ≫ s) ≫ π ≫ i) = n • t • mapFieldPoints (L := F) i y
  rw [← Category.assoc (y.toMul ≫ i),← Category.assoc ((y.toMul ≫ i) ≫ φ),h1,
    ← Category.assoc ((n • y).toMul ≫ s),h2]
  change mapFieldPoints (L := F) i (t • n • y) = _
  rw [map_nsmul,map_nsmul,smul_comm t n]

include L p ff polar in
theorem sigma_inner_inverse (u : ℚ ⊗[ℤ] fieldEndRing A F) : ∃ v, u*v*u = u :=
  sigma_tensor_inverse (sigma_integral_inverse L p ff polar A) u

private theorem sigma_idempotent {R : Type} [Ring R] (u : R) (hu : u ≠ 0)
    (h : ∃ v, u*v*u = u) : ∃ v, u*v ≠ 0 ∧ (u*v)*(u*v) = u*v := by
  obtain ⟨v,hv⟩ := h
  refine ⟨v,?_,by rw [← mul_assoc,hv]⟩
  intro he
  rw [he,zero_mul] at hv
  exact hu hv.symm

include L p ff polar in
theorem sigma_regular (u : ℚ ⊗[ℤ] fieldEndRing A F) (hu : u ≠ 0) :
    ∃ v, u*v ≠ 0 ∧ (u*v)*(u*v) = u*v := by
  exact sigma_idempotent u hu (sigma_inner_inverse L p ff polar A u)

end Q484.Curve
