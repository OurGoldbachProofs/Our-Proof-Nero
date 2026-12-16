import Q484.Curve.GaussianCoefficients

namespace Q484.Curve
noncomputable section
open Module

variable {R : Type*} [Ring R] [Nontrivial R] [Algebra ℚ R]
  (I : R) (hI : I ^ 2 = -1)

def endPlaneMap : (ℚ × ℚ) →ₗ[ℚ] R :=
  (LinearMap.fst ℚ ℚ ℚ).smulRight (1 : R) + (LinearMap.snd ℚ ℚ ℚ).smulRight I

theorem endPlaneMap_apply (x y : ℚ) :
    endPlaneMap I (x,y) = algebraMap ℚ R x + algebraMap ℚ R y * I := by
  change x • (1 : R) + y • I = _
  rw [Algebra.smul_def, Algebra.smul_def, mul_one]

include hI in
theorem endPlaneMap_mul (x y u v : ℚ) :
    endPlaneMap I (x,y) * endPlaneMap I (u,v) =
      endPlaneMap I (x*u-y*v,x*v+y*u) := by
  change (x • (1 : R) + y • I) * (u • (1 : R) + v • I) =
    (x*u-y*v) • (1 : R) + (x*v+y*u) • I
  have hi : I * I = -1 := by simpa [pow_two] using hI
  rw [add_mul, mul_add, mul_add]
  simp only [smul_mul_assoc]
  simp only [mul_smul_comm, one_mul, mul_one, hi, smul_neg, smul_smul, sub_smul, add_smul]
  abel

include hI in
theorem endPlaneMap_injective : Function.Injective (endPlaneMap I) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,y⟩ h
  have hn := endPlaneMap_mul I hI x y x (-y)
  rw [h, zero_mul, show x * -y + y * x = 0 by ring, endPlaneMap_apply,
    map_zero, zero_mul, add_zero] at hn
  have he := (algebraMap ℚ R).injective ((map_zero _).trans hn)
  have hx : x = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hy : y = 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
  exact Prod.ext hx hy

variable [FiniteDimensional ℚ R] (hd : finrank ℚ R ≤ 2)

include hI hd in
theorem endPlaneMap_bijective : Function.Bijective (endPlaneMap I) := by
  have hi := endPlaneMap_injective I hI
  have he : finrank ℚ (ℚ × ℚ) = finrank ℚ R := by
    apply le_antisymm (LinearMap.finrank_le_finrank_of_injective hi)
    simpa [finrank_prod] using hd
  exact ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mp hi⟩

include hI hd in
theorem endPlane_unique (r : R) :
    ∃! p : ℚ × ℚ, r = algebraMap ℚ R p.1 + algebraMap ℚ R p.2 * I := by
  obtain ⟨⟨x,y⟩,h⟩ := (endPlaneMap_bijective I hI hd).surjective r
  refine ⟨(x,y), h.symm.trans (endPlaneMap_apply I x y), ?_⟩
  rintro ⟨u,v⟩ huv
  exact endPlaneMap_injective I hI ((endPlaneMap_apply I u v).trans (huv.symm.trans h.symm))

include hI hd in
theorem endPlane_embedding :
    ∃ φ : R →ₐ[ℚ] AlgebraicClosure ℚ, Function.Injective φ ∧ φ I = algebraicI := by
  let e := LinearEquiv.ofBijective (endPlaneMap I) (endPlaneMap_bijective I hI hd)
  let F := (endPlaneMap algebraicI).comp e.symm.toLinearMap
  have hf (x y : ℚ) : F (endPlaneMap I (x,y)) = endPlaneMap algebraicI (x,y) := by
    change endPlaneMap algebraicI (e.symm (e (x,y))) = _
    rw [e.symm_apply_apply]
  have hc (x : ℚ) : F (algebraMap ℚ R x) = algebraMap ℚ (AlgebraicClosure ℚ) x := by
    simpa only [endPlaneMap_apply, map_zero, zero_mul, add_zero] using hf x 0
  have hm (a b : R) : F (a * b) = F a * F b := by
    obtain ⟨⟨x,y⟩,rfl⟩ := (endPlaneMap_bijective I hI hd).surjective a
    obtain ⟨⟨u,v⟩,rfl⟩ := (endPlaneMap_bijective I hI hd).surjective b
    rw [endPlaneMap_mul I hI, hf, hf, hf, endPlaneMap_mul algebraicI algebraicI_sq]
  let φ : R →ₐ[ℚ] AlgebraicClosure ℚ :=
    { toFun := F
      map_one' := by simpa only [map_one] using hc 1
      map_zero' := map_zero F
      map_add' := map_add F
      map_mul' := hm
      commutes' := hc }
  refine ⟨φ, (endPlaneMap_injective algebraicI algebraicI_sq).comp e.symm.injective, ?_⟩
  change F I = algebraicI
  simpa only [endPlaneMap_apply, map_zero, map_one, one_mul, zero_add] using hf 0 1

end
end Q484.Curve
