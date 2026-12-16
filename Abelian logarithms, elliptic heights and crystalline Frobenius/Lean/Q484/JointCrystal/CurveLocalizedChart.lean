import Q484.Projection.LocalizedGenerate

namespace Q484.JointCrystal
open MvPolynomial
noncomputable section

variable {I K B : Type*} [CommRing B] (x : I → B) (f : B)

def curveLocalizedChart : Option I → Localization.Away f
  | some i => algebraMap B (Localization.Away f) (x i)
  | none => IsLocalization.Away.invSelf f

theorem curveLocalizedChart_surjective [CommRing K] [Algebra K B]
    (hx : Function.Surjective (aeval x : MvPolynomial I K →ₐ[K] B)) :
    Function.Surjective (aeval (curveLocalizedChart x f) :
      MvPolynomial (Option I) K →ₐ[K] Localization.Away f) := by
  let D := Localization.Away f
  let φ : MvPolynomial (Option I) K →ₐ[K] D := aeval (curveLocalizedChart x f)
  let r := algebraMap B D
  let u : D := IsLocalization.Away.invSelf f
  have hu : r f * u = 1 := IsLocalization.Away.mul_invSelf f
  have ux : u ∈ φ.range := by
    refine ⟨X none, ?_⟩
    exact aeval_X (curveLocalizedChart x f) none
  have px (p : MvPolynomial I K) : r (aeval x p) ∈ φ.range := by
    induction p using MvPolynomial.induction_on with
    | C a =>
      rw [aeval_C]
      change algebraMap B D (algebraMap K B a) ∈ φ.range
      rw [← IsScalarTower.algebraMap_apply]
      exact φ.range.algebraMap_mem a
    | add p q hp hq =>
      rw [map_add (aeval x), map_add r]
      exact φ.range.add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul (aeval x), map_mul r, aeval_X]
      refine φ.range.mul_mem hp ⟨X (some i), ?_⟩
      exact aeval_X (curveLocalizedChart x f) (some i)
  intro z
  obtain ⟨n,s,hs⟩ := IsLocalization.Away.surj f z
  have hsz : r s ∈ φ.range := by
    obtain ⟨p,hp⟩ := hx s
    rw [← hp]
    exact px p
  have he : r s * u ^ n = z := by
    change z * r f ^ n = r s at hs
    rw [← hs, mul_assoc, ← mul_pow, hu, one_pow, mul_one]
  change z ∈ φ.range
  exact he ▸ φ.range.mul_mem hsz (φ.range.pow_mem ux n)

end
end Q484.JointCrystal
