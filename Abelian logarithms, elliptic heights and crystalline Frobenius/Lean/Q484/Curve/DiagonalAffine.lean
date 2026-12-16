import Q484.Curve.DiagonalGenerator
import Q484.Curve.DiagonalSpread

namespace Q484.Curve
open scoped TensorProduct
noncomputable section
section
variable (F K : Type) [Field F] [CommRing K] [IsDomain K] [Algebra F K]

def affineMultiply : K ⊗[F] K →ₐ[F] K :=
  Algebra.TensorProduct.lift (AlgHom.id F K) (AlgHom.id F K) (fun _ _ => Commute.all _ _)

def affineDiagonal : Ideal (K ⊗[F] K) := RingHom.ker (affineMultiply F K).toRingHom

instance : (affineDiagonal F K).IsPrime := by
  constructor
  · intro h
    have hm : (1 : K ⊗[F] K) ∈ affineDiagonal F K := by rw [h]; trivial
    change affineMultiply F K 1 = 0 at hm
    exact one_ne_zero ((map_one (affineMultiply F K)).symm.trans hm)
  · intro a b hab
    change affineMultiply F K (a*b) = 0 at hab
    rw [map_mul] at hab
    exact mul_eq_zero.mp hab

theorem affineDiagonal_span : affineDiagonal F K = Ideal.span
    (Set.range fun x : K => (1 : K) ⊗ₜ[F] x - x ⊗ₜ[F] (1 : K)) := by
  let I := Ideal.span (Set.range fun x : K => (1 : K) ⊗ₜ[F] x - x ⊗ₜ[F] (1 : K))
  let l : K →ₐ[F] K ⊗[F] K := Algebra.TensorProduct.includeLeft
  have h (a : K ⊗[F] K) : a - l (affineMultiply F K a) ∈ I := by
    induction a using TensorProduct.inductionOn with
    | add a b ha hb =>
      rw [map_add,map_add,add_sub_add_comm]
      exact I.add_mem ha hb
    | tmul x y =>
      have hm : (1 : K) ⊗ₜ[F] y - y ⊗ₜ[F] (1 : K) ∈ I := Ideal.subset_span (Set.mem_range_self y)
      simpa [l,affineMultiply,mul_sub,Algebra.TensorProduct.tmul_mul_tmul] using
        I.mul_mem_left (x ⊗ₜ[F] (1 : K)) hm
  apply le_antisymm
  · intro a ha
    change affineMultiply F K a = 0 at ha
    simpa only [ha,map_zero,sub_zero] using h a
  · apply Ideal.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change affineMultiply F K _ = 0
    simp [affineMultiply]

end

variable {F A K B : Type} [Field F] [CommRing A] [IsDomain A] [Algebra F A]
  [Field K] [Algebra F K] [Algebra A K] [IsScalarTower F A K] [IsFractionRing A K]
  [CommRing B] [Algebra F B]

theorem extend_affine_side (K : Type) [Field K] [Algebra F K] [Algebra A K]
    [IsScalarTower F A K] [IsFractionRing A K] (p : A →ₐ[F] B)
    (hp : ∀ a : A, a ≠ 0 → IsUnit (p a)) :
    ∃ q : K →ₐ[F] B, ∀ a, q (algebraMap A K a) = p a := by
  let l : K →+* B := IsLocalization.lift (M := nonZeroDivisors A)
    (g := p.toRingHom) (fun a => hp a (nonZeroDivisors.ne_zero a.property))
  have hl (a : A) : l (algebraMap A K a) = p a := IsLocalization.lift_eq _ _
  have hc (c : F) : l (algebraMap F K c) = algebraMap F B c := by
    rw [IsScalarTower.algebraMap_apply F A K, hl,p.commutes]
  exact ⟨{ l with commutes' := hc },hl⟩

theorem fraction_difference_span (p q : K →ₐ[F] B) :
    Ideal.span (Set.range fun a : A => q (algebraMap A K a) - p (algebraMap A K a)) =
    Ideal.span (Set.range fun x => q x - p x) := by
  apply le_antisymm
  · apply Ideal.span_mono
    rintro _ ⟨a,rfl⟩
    exact ⟨algebraMap A K a,rfl⟩
  let I := Ideal.span (Set.range fun a : A => q (algebraMap A K a) - p (algebraMap A K a))
  have he (a : A) : Ideal.Quotient.mk I (q (algebraMap A K a)) =
      Ideal.Quotient.mk I (p (algebraMap A K a)) :=
    Ideal.Quotient.eq.mpr (Ideal.subset_span (Set.mem_range_self a))
  apply Ideal.span_le.mpr
  rintro _ ⟨x,rfl⟩
  change q x - p x ∈ I
  apply Ideal.Quotient.eq.mp

  have h : (Ideal.Quotient.mk I).comp q.toRingHom = (Ideal.Quotient.mk I).comp p.toRingHom := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors A)
    ext a
    exact he a
  exact DFunLike.congr_fun h x

end
end Q484.Curve


