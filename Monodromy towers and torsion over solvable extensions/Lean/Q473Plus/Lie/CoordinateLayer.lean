import Q473Plus.Lie.ExtendedLayer
import Q473Plus.Lie.JacobiCodes

namespace Q473Plus.Lie.Grid.Model
open Q473Plus.Effect.Atlas
noncomputable section
variable {r p : ℕ} [Fact p.Prime] {σ K : Type} [NormedField K] [IsUltrametricDist K]

def coordinateLattice (j : ℤ_[p] →+* K) (r : ℕ) :=
  Submodule.span (integralScalars K)
    ((fun x : Fin r → ℤ_[p] => j ∘ x) '' ((⊤ : Submodule ℤ_[p] (Fin r → ℤ_[p])) : Set _))

theorem coordinateLattice_mem (j : ℤ_[p] →+* K) (z : Fin r → K) (hz : ‖z‖ ≤ 1) :
    z ∈ coordinateLattice j r := by
  refine ball_mem_extension (fun x : Fin r → ℤ_[p] => j ∘ x) ⊤ ?_ z hz
  intro i
  refine ⟨Pi.single i 1, Submodule.mem_top, ?_⟩
  funext k
  by_cases h : k = i <;> simp [Pi.single_apply, h]

variable (ev : MvPolynomial σ ℤ →+* ℤ_[p])
    (b : Fin r → Fin r → Fin r → Formula ℤ σ)
    (f : Fin r → Formula ℤ σ) (j : ℤ_[p] →+* K)

theorem op_compat (x y : Fin r → ℤ_[p]) :
    op (j.comp ev) b (j ∘ x) (j ∘ y) = j ∘ op ev b x y := by
  funext k
  change (∑ u, ∑ v, j (ev (poly id (b k u v))) * j (x u) * j (y v)) =
    j (∑ u, ∑ v, ev (poly id (b k u v)) * x u * y v)
  simp only [map_sum, map_mul]

theorem functional_compat (x : Fin r → ℤ_[p]) :
    functional (fun i => (j.comp ev) (poly id (f i))) (j ∘ x) =
      j (functional (fun i => ev (poly id (f i))) x) := by
  change (∑ i, j (ev (poly id (f i))) * j (x i)) = j (∑ i, ev (poly id (f i)) * x i)
  simp only [map_sum, map_mul]

theorem coordinateLayer_bound (ball : ∀ x, ‖j x‖ ≤ 1) (m k : ℕ)
    (deep : ∀ x ∈ layer (op ev b) ⊤ m,
      (p : ℤ_[p])^k ∣ functional (fun i => ev (poly id (f i))) x) :
    ∀ z ∈ layer (integralBracket (op (j.comp ev) b)) (coordinateLattice j r) m,
      ‖functional (fun i => (j.comp ev) (poly id (f i))) z‖ ≤ ‖(p : K)‖^k := by
  refine extendedLayer_bound (op ev b) (op (j.comp ev) b)
    (fun x => j ∘ x) (op_compat ev b j) ⊤ _ m (by positivity) ?_
  intro x hx
  obtain ⟨u,hu⟩ := deep x hx
  rw [functional_compat ev f j, hu, map_mul, map_pow, map_natCast, norm_mul, norm_pow]
  exact mul_le_of_le_one_right (by positivity) (ball u)

end
end Q473Plus.Lie.Grid.Model
