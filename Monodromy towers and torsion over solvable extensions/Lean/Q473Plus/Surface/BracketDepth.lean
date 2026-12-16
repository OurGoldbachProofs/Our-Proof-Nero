import Q473Plus.Surface.BracketScale
import Q473Plus.Surface.BracketBounds

namespace Q473Plus.Surface
open Q473Plus.Exact
variable {R : Type*} [CommRing R]

/-- The commutator lattice is in the kth multiple of the starting
lattice as soon as the initial depth is at least 2L+k. -/
theorem scaled_surface_depth (D c a b p : R) (L j k : ℕ)
  (hc : c ∣ p^L) (h : c ∣ b) (hj : 2*L+k ≤ j) :
  bracketSpan (matBracket R) (scaledF D (p^L) c a b p j) ≤
    (scaledF D (p^L) c a b p j).map (p^k • LinearMap.id) := by
  unfold scaledF
  rw [bracketMap (matBracket R) _ _ (p^(j+j) • LinearMap.id)]
  · rintro _ ⟨X,hX,rfl⟩
    have ht : c ∣ (p^L)^2 := by rw [sq]; exact dvd_mul_of_dvd_left hc _
    have hh := surface_compare D (p^L) c a b _ _ hc
      (surface_bracket_le D (p^L) c a b h ht hX)
    refine ⟨_, ⟨_, Submodule.smul_mem _ (p^(j-(2*L+k))) hh,rfl⟩,?_⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_smul, ← pow_mul, ← pow_add]
    rw [show k + (j + (j - (2*L+k) + L*2)) = j+j by omega]
  · intro X Y
    simp only [LinearMap.smul_apply, LinearMap.id_apply, map_smul, smul_smul, pow_add]

end Q473Plus.Surface
