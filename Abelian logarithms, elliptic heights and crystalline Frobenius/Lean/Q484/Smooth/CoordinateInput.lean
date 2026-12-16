import Q484.Smooth.CoordinatePhase

namespace Q484.Smooth

variable {k : ℕ} {W κ V : Type*} [Fintype κ] [DecidableEq κ]
    [AddCommGroup V] [Module ℂ V]

theorem coordinateInput (v : W → (Fin k → κ) → V)
    (b : W → Fin k → κ → ℤ) (p : Fin k → κ) :
    let l := coordinateProjection (k := k) (κ := κ) W
    let g := fun (_ : W) (j : Fin k) => (Pi.single (p j) (1 : ℂ) : κ → ℂ)
    let b₀ := fun w j i => (b w j i : ℂ)
    let G := fun (_ : W) (a : Fin k → κ) (j : Fin k) => if a j = p j then (1 : ℤ) else 0
    let B := fun (w : W) (a : Fin k → κ) (j : Fin k) => b w j (a j)
    (∀ w a j, l w a j (g w j) = (G w a j : ℂ)) ∧
    (∀ w a j, l w a j (b₀ w j) = (B w a j : ℂ)) ∧
    physicalCoefficient l v b₀ g = coordinatePhase v b₀ p := by
  intro l g b₀ G B
  refine ⟨?_,fun _ _ _ => rfl,rfl⟩
  intro w a j
  by_cases h : a j = p j
  · simp [l, g, G, coordinateProjection, h]
  · simp [l, g, G, coordinateProjection, h, Pi.single_eq_of_ne h]

end Q484.Smooth
