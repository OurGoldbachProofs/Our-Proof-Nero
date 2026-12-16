import Q484.Crystal.PDOverlap

namespace Q484.Crystal
open Polynomial
section
variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

theorem pdOverlap_inverse (P : R[X][X]) [Algebra (AdjoinRoot P) A]
    [IsScalarTower R (AdjoinRoot P) A] [IsLocalization.Away (AdjoinRoot.root P) A]
    (f : A →ₐ[R] B) (g : B →ₐ[R] A) (u z : B)
    (fx : f (algebraMap (AdjoinRoot P) A (AdjoinRoot.of P X)) =
      u * f (algebraMap (AdjoinRoot P) A (AdjoinRoot.root P)))
    (fy : z * f (algebraMap (AdjoinRoot P) A (AdjoinRoot.root P)) = 1)
    (gu : g u = algebraMap (AdjoinRoot P) A (AdjoinRoot.of P X) * g z)
    (gz : algebraMap (AdjoinRoot P) A (AdjoinRoot.root P) * g z = 1) :
    g.comp f = AlgHom.id R A := by
  let i := IsScalarTower.toAlgHom R (AdjoinRoot P) A
  have gy : g (f (algebraMap (AdjoinRoot P) A (AdjoinRoot.root P))) =
      algebraMap (AdjoinRoot P) A (AdjoinRoot.root P) := by
    have h := congrArg g fy
    rw [map_mul,map_one] at h
    exact (one_mul _).symm.trans (by rw [← gz,mul_assoc,h,mul_one])
  have he : (g.comp f).comp i = i := by
    apply AdjoinRoot.algHom_ext'
    · apply Polynomial.algHom_ext
      change g (f (algebraMap (AdjoinRoot P) A (AdjoinRoot.of P X))) =
        algebraMap (AdjoinRoot P) A (AdjoinRoot.of P X)
      rw [fx,map_mul,gu,gy,mul_assoc,mul_comm (g z),gz,mul_one]
    · exact gy
  have hr : (g.comp f).toRingHom = RingHom.id A := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (AdjoinRoot.root P))
    exact RingHom.ext fun r => DFunLike.congr_fun he r
  exact AlgHom.ext fun r => DFunLike.congr_fun hr r

end
variable {R : Type*} [CommRing R] (V : WeierstrassCurve.Affine R)
    (A B : Type*) [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    [Algebra V.CoordinateRing A] [IsScalarTower R V.CoordinateRing A]
    [Algebra (pdInfinityRing V) B] [IsScalarTower R (pdInfinityRing V) B]
    [IsLocalization.Away (AdjoinRoot.root V.polynomial) A]
    [IsLocalization.Away (AdjoinRoot.root (pdInfinityPolynomial V)) B]

theorem pdOverlapEquiv :
    ∃ e : A ≃ₐ[R] B,
      e (pdLocX V A) = pdInfX V B * e (pdLocY V A) ∧
      pdInfZ V B * e (pdLocY V A) = 1 ∧
      e.symm (pdInfX V B) = pdLocX V A * e.symm (pdInfZ V B) ∧
      pdLocY V A * e.symm (pdInfZ V B) = 1 := by
  obtain ⟨f,fx,fy⟩ := pdOverlapToInfinity V A B
  obtain ⟨g,gu,gz⟩ := pdOverlapToAffine V A B
  have h := pdOverlap_inverse V.polynomial f g (pdInfX V B) (pdInfZ V B) fx fy gu gz
  have k := pdOverlap_inverse (pdInfinityPolynomial V) g f (pdLocX V A) (pdLocY V A)
    gu gz fx fy
  exact ⟨AlgEquiv.ofAlgHom f g k h,fx,fy,gu,gz⟩

end Q484.Crystal

