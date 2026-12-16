import Q484.Mixed.Points

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Mixed
open Q484.Geometry

theorem extend_support {K : Type} [Field K] {A : AbelianVariety K}
    (P : A.points)
    (dense : DenseRange (fun n : ℤ => pointSupport A.variety (n • P).toMul)) :
    DenseRange (fun n : ℤ => (n • A.extend K P).toMul.left (⊥ : PrimeSpectrum K)) := by
  have e : (fun n : ℤ => (n • A.extend K P).toMul.left (⊥ : PrimeSpectrum K)) =
      (fun n : ℤ => pointSupport A.variety (n • P).toMul) := by
    funext n
    rw [← map_zsmul]
    change (n • P).toMul.left ((fieldSpecMap K K) (⊥ : PrimeSpectrum K)) =
      (n • P).toMul.left (⊥ : PrimeSpectrum K)
    have e : fieldSpecMap K K = 𝟙 (Spec (.of K)) := by
      change Spec.map (𝟙 (CommRingCat.of K)) = _
      rw [Spec.map_id]
    rw [e]
    rfl
  rw [e]
  exact dense

end Q484.Mixed
