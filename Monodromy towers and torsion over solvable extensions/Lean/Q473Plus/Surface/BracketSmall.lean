import Q473Plus.Surface.Action
import Q473Plus.Surface.BracketScale

namespace Q473Plus.Surface
open Matrix
variable {R : Type*} [CommRing R]

theorem surfaceP_floor (D t v w : R) (X : Fin 4 → R) :
    t^4 • X ∈ surfaceP D t v w := by
  refine ⟨0,t^2 • X,?_,?_⟩
  · rw [zero_smul,zero_add,smul_smul,← pow_add]
  · refine ⟨v*X 1+D*w*X 3,?_⟩
    simp only [Pi.smul_apply, smul_eq_mul]
    ring

theorem scaled_surface_small (D c a b p v w : R) (L j k : ℕ)
    (hj : 4*L+k ≤ j) {M : Matrix (Fin 4) (Fin 4) R}
    (hM : M ∈ scaledF D (p^L) c a b p j) (X : Fin 4 → R) :
    M *ᵥ X ∈ (surfaceP D (p^L) v w).map (p^k • LinearMap.id) := by
  obtain ⟨A,_,rfl⟩ := hM
  refine ⟨_, surfaceP_floor D (p^L) v w (p^(j-(4*L+k)) • (A *ᵥ X)),?_⟩
  simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_mulVec, smul_smul,
    ← pow_mul, ← pow_add]
  rw [show k+(L*4+(j-(4*L+k))) = j by omega]

end Q473Plus.Surface
