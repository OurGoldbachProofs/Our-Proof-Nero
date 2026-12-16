import Q484.Projection.ProjectiveChart
import Q484.Projection.ProjectiveChartScale

open CategoryTheory AlgebraicGeometry MvPolynomial HomogeneousLocalization
namespace Q484.Projection.ProjectiveChart
noncomputable section
open scoped Classical
attribute [local instance] MvPolynomial.weightedGradedAlgebra
variable {ι : Type} (K : Type) [Field K] (i : ι)

abbrev poly := MvPolynomial {k : ι // k ≠ i} K
abbrev loc := Localization.Away (X i : MvPolynomial ι K)
abbrev inc := algebraMap (MvPolynomial ι K) (loc K i)
abbrev forgetDegree := algebraMap (chartRing K i) (loc K i)

def ratio (k : ι) : chartRing K i :=
  Away.mk (grading ι K) (degree_X K i) 1 (X k) (by simpa using degree_X K k)

def scalar : K →+* chartRing K i :=
  (fromZeroRingHom (grading ι K) (.powers (X i))).comp (constants ι K)

def homogenize : poly K i →+* chartRing K i :=
  eval₂Hom (scalar K i) (fun k => ratio K i k.val)

def specialize : MvPolynomial ι K →+* poly K i :=
  eval₂Hom C (fun k => if h : k = i then 1 else X ⟨k,h⟩)

theorem specialize_self : specialize K i (X i) = 1 := by
  simp [specialize]

def specializeLoc : loc K i →+* poly K i :=
  IsLocalization.Away.lift (X i) (show IsUnit (specialize K i (X i)) by
    rw [specialize_self]; exact isUnit_one)

theorem specializeLoc_inc (p : MvPolynomial ι K) :
    specializeLoc K i (inc K i p) = specialize K i p :=
  IsLocalization.Away.lift_eq _ _ _

theorem clear_mk (n : ℕ) (p : MvPolynomial ι K) (hp : p ∈ grading ι K (n • (1 : ℕ))) :
    inc K i p = forgetDegree K i (Away.mk (grading ι K) (degree_X K i) n p hp) *
      inc K i (X i) ^ n := by
  rw [← map_pow]
  change _ = (Away.mk (grading ι K) (degree_X K i) n p hp).val * _
  rw [Away.val_mk, Localization.mk_eq_mk']
  exact (IsLocalization.mk'_spec (loc K i) p
    (⟨X i ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (X i : MvPolynomial ι K))).symm

theorem clear_ratio (k : ι) :
    inc K i (X k) = forgetDegree K i (ratio K i k) * inc K i (X i) := by
  simpa only [pow_one, ratio] using clear_mk K i 1 (X k) (by simpa using degree_X K k)

theorem forget_scalar (a : K) : forgetDegree K i (scalar K i a) = inc K i (C a) := rfl

theorem specializeLoc_ratio (k : ι) :
    specializeLoc K i (forgetDegree K i (ratio K i k)) = specialize K i (X k) := by
  have h := congrArg (specializeLoc K i) (clear_ratio K i k)
  rw [map_mul, specializeLoc_inc, specializeLoc_inc, specialize_self, mul_one] at h
  exact h.symm

theorem specializeLoc_mk (n : ℕ) (p : MvPolynomial ι K) (hp : p ∈ grading ι K (n • (1 : ℕ))) :
    specializeLoc K i (forgetDegree K i (Away.mk (grading ι K) (degree_X K i) n p hp)) =
      specialize K i p := by
  have h := congrArg (specializeLoc K i) (clear_mk K i n p hp)
  rw [map_mul, map_pow, specializeLoc_inc, specializeLoc_inc, specialize_self, one_pow,
    mul_one] at h
  exact h.symm

end
end Q484.Projection.ProjectiveChart
