import Q473Plus.Lie.PrimitiveEigen

namespace Q473Plus.Lie.Grid
open Matrix

theorem primitive_tower {R K L G : Type*} (V : Type*) [CommRing R] [Field K] [Field L]
    [CommRing V] [IsDomain V] [ValuationRing V] [Algebra R K] [Algebra K L]
    [Algebra R L] [Algebra R V] [Algebra V L] [IsFractionRing V L]
    [IsScalarTower R K L] [IsScalarTower R V L] {d : ℕ}
    (A : G → Matrix (Fin d) (Fin d) R) (w : Fin d → L) (hw : w ≠ 0)
    (he : ∀ g, ∃ c : L, (A g).map ((algebraMap K L).comp (algebraMap R K)) *ᵥ w = c • w) :
    ∃ u : Fin d → V, (∃ i, u i = 1) ∧
      ∀ g, ∃ c : V, (A g).map (algebraMap R V) *ᵥ u = c • u := by
  apply primitive_eigen (fun g => (A g).map (algebraMap R V)) w hw
  intro g
  have eq : ((A g).map (algebraMap R V)).map (algebraMap V L) =
      (A g).map ((algebraMap K L).comp (algebraMap R K)) := by
    ext i j
    simp only [Matrix.map_apply,RingHom.comp_apply,← IsScalarTower.algebraMap_apply]
  rw [eq]
  exact he g

end Q473Plus.Lie.Grid
