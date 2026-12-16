import Q484.Curve.DiagonalOpen

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
variable {R A : Type} [CommRing R] [CommRing A] [IsDomain A]

theorem principal_kernel (d : R →+* A) (s t : R)
    (h : ∀ x ∈ RingHom.ker d, t ∣ s*x)
    (U : (Spec (.of A)).Opens)
    (hu : Spec.map (CommRingCat.ofHom (algebraMap A (FractionRing A)))
      (⊥ : PrimeSpectrum (FractionRing A)) ∈ U)
    (hle : U ≤ (Spec.map (CommRingCat.ofHom d)) ⁻¹ᵁ PrimeSpectrum.basicOpen s) :
    RingHom.ker ((Spec.map (CommRingCat.ofHom d)).appLE (PrimeSpectrum.basicOpen s) U hle).hom ≤
      Ideal.span {affineConst (PrimeSpectrum.basicOpen s) t} := by
  let W := PrimeSpectrum.basicOpen s
  let f := ((Scheme.ΓSpecIso (.of R)).inv ≫ Scheme.Hom.appLE (𝟙 (Spec (.of R))) ⊤ W (by simp)).hom
  let Δ := Spec.map (CommRingCat.ofHom d)
  let j := algebraMap A (FractionRing A)
  let y := Spec.map (CommRingCat.ofHom j)
  intro x hx
  change Δ.appLE W U hle x = 0 at hx
  obtain ⟨n,a,ha⟩ := principal_section_fraction s x
  change f a = f s ^ n * x at ha
  have hv : sectionValue W (f a) (y ≫ Δ) (hle hu) = 0 := by
    rw [← sectionValue_pullLE Δ W U hle (f a) y hu,ha,map_mul,hx,mul_zero]
    unfold sectionValue
    rw [map_zero,map_zero]
  have hc : y ≫ Δ = Spec.map (CommRingCat.ofHom (j.comp d)) := by
    unfold y Δ
    rw [← Spec.map_comp]
    rfl
  have hd : d a = 0 := by
    apply IsFractionRing.injective A (FractionRing A)
    rw [map_zero]
    have aux (b : Spec (.of (FractionRing A)) ⟶ Spec (.of R))
        (hb : b = Spec.map (CommRingCat.ofHom (j.comp d)))
        (hm : b (⊥ : PrimeSpectrum (FractionRing A)) ∈ W) :
        sectionValue W (f a) b hm = j (d a) := by
      subst b
      exact affineConst_eval (j.comp d) W hm a
    exact (aux _ hc (hle hu)).symm.trans hv
  have hu' : IsUnit (f s) := principal_section_unit s
  have hm : f a ∈ Ideal.span {f t} :=
    diagonal_open (RingHom.ker d) s t f hu' h (Ideal.mem_map_of_mem f (show a ∈ RingHom.ker d from hd))
  rw [ha] at hm
  obtain ⟨u,he⟩ := hu'.pow n
  rw [← he] at hm
  have hx' := (Ideal.span {f t}).mul_mem_left (↑u⁻¹ : Γ(Spec (.of R),W)) hm
  rw [← mul_assoc, Units.inv_mul, one_mul] at hx'
  exact hx'

end Q484.Curve


