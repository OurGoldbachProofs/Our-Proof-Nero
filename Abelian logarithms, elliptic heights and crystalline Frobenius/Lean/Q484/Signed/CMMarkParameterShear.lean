import Mathlib

namespace Q484.Signed

variable {K : Type*} [CommRing K]

def cmTranslationShear (s n l x₀ x : K) : K :=
  x + (s - 1) * n * l * x₀

def cmCentralShear (s n g χ q lz lt x₀ xt y : K) : K :=
  y + (1 - s) * q * xt + (s - 1) * n * (g + χ * lz - s * q * lt) * x₀

theorem cm_translation_shear (s n l x₀ x a : K) :
    x - n*l*x₀ + n*(a+x₀)*(s*l) = cmTranslationShear s n l x₀ x + n*a*(s*l) := by
  unfold cmTranslationShear
  ring

theorem cm_central_shear (s n g χ q lz lt x₀ xz xt y a : K) :
    y - χ*xz + q*xt - n*g*x₀ + n*(a+x₀)*(s*g) =
      cmCentralShear s n g χ q lz lt x₀ xt y -
      χ * cmTranslationShear s n lz x₀ xz +
      (s*q) * cmTranslationShear s n lt x₀ xt + n*a*(s*g) := by
  unfold cmCentralShear cmTranslationShear
  ring

@[simp] theorem cm_translation_shear_one (n l x₀ x : K) :
    cmTranslationShear 1 n l x₀ x = x := by simp [cmTranslationShear]

@[simp] theorem cm_central_shear_one (n g χ q lz lt x₀ xt y : K) :
    cmCentralShear 1 n g χ q lz lt x₀ xt y = y := by simp [cmCentralShear]

end Q484.Signed
