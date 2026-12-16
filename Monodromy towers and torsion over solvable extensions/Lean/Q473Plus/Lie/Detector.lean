import Q473Plus.Lie.TripleBasis
namespace Q473Plus.Lie.Grid
open Triple

variable {K : Type} [NormedField K] {r : ℕ}

def component (t : Fin 3) : Coords (Fin r → K) →ₗ[K] (Fin r → K) where
  toFun z i := pack3 z (pos3 t i)
  map_add' := by
    intro x y
    funext i
    fin_cases t <;> simp [pack3]
  map_smul' := by
    intro c x
    funext i
    fin_cases t <;> simp [pack3]

theorem component_unpack (t : Fin 3) (x : Fin (3*r) → K) (i : Fin r) :
    component t (unpack3 x) i = x (pos3 t i) := by
  exact congrFun ((tripleEquiv K r).symm_apply_apply x) (pos3 t i)

theorem component_bound (t : Fin 3) (z : Coords (Fin r → K)) :
    ‖component t z‖ ≤ ‖z‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg z)).mpr
  intro i
  exact (norm_le_pi_norm (pack3 z) (pos3 t i)).trans (norm_pack3 z).le

def detectors (φ : (Fin r → K) →ₗ[K] K) (t : Fin 3) : Coords (Fin r → K) →+ K :=
  (φ.comp (component t)).toAddMonoidHom

theorem detectors_bound (φ : (Fin r → K) →ₗ[K] K) (h : ∀ x, ‖φ x‖ ≤ ‖x‖)
    (t : Fin 3) (z : Coords (Fin r → K)) : ‖detectors φ t z‖ ≤ ‖z‖ :=
  (h _).trans (component_bound t z)

end Q473Plus.Lie.Grid
