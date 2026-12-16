import Q484.MovingCompare.Strict
import Q484.Tensor.Relabel
import Q484.Stopping.ActualIndex

namespace Q484.MovingCompare
open Q484.Tensor Q484.Stopping Finset Filter
open scoped Classical

noncomputable section

def exponent (d k : ℕ) : ℝ := 1 / (100 * ((d ^ k : ℕ) : ℝ) * k)

def lattice {ι : Type} (W : Submodule ℚ (ι → ℚ)) : Submodule ℤ (ι → ℤ) where
  carrier := {v | (fun j => (v j : ℚ)) ∈ W}
  zero_mem' := by
    change (fun j => ((0 : ι → ℤ) j : ℚ)) ∈ W
    simp only [Pi.zero_apply, Int.cast_zero]
    exact W.zero_mem
  add_mem' := by
    intro x y hx hy
    change (fun j => (x j : ℚ)) ∈ W at hx
    change (fun j => (y j : ℚ)) ∈ W at hy
    change (fun j => ((x + y) j : ℚ)) ∈ W
    simpa [Pi.add_def] using W.add_mem hx hy
  smul_mem' := by
    intro c x hx
    change (fun j => (x j : ℚ)) ∈ W at hx
    change (fun j => ((c • x) j : ℚ)) ∈ W
    simpa [Pi.smul_def, smul_eq_mul] using W.smul_mem (c : ℚ) hx

def complexSpace {ι : Type} [Fintype ι] (W : Submodule ℚ (ι → ℚ)) :=
  Submodule.span ℂ (Set.range fun v : W =>
    (WithLp.toLp 2 (fun j => ((v.val j : ℚ) : ℂ)) : EuclideanSpace ℂ ι))

def satisfies {d k N : ℕ} (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (D η : ℝ) (W : Submodule ℚ ((Fin k → Fin d) → ℚ)) : Prop :=
  ∃ w : ℕ, 0 < w ∧ ∃ v : Module.Basis (Fin w) ℤ (lattice W),
    D ^ (η + 2 * exponent d k * k * w) * (∏ i, ‖(v i).val‖) ≤
      ((S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ)

def moving {G : Type} {d k m : ℕ}
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (m ^ k)))
    (g : G → (Matrix (Fin d) (Fin d) (ZMod (m ^ k)))ˣ)
    (direction : Fin d → ℂ) (D η : ℝ) (γ : G) : Prop :=
  ∃ W : Submodule ℚ ((Fin k → Fin d) → ℚ),
    satisfies (relabelGroup (g γ) S) D η W ∧
    Metric.infDist
      (WithLp.toLp 2 (fun j : Fin k → Fin d => ∏ r, direction (j r)) :
        EuclideanSpace ℂ (Fin k → Fin d))
      (complexSpace W : Set (EuclideanSpace ℂ (Fin k → Fin d))) ≤
        (2 : ℝ) ^ (-2 * ((m : ℝ) * D ^ (2 * exponent d k)))

set_option maxHeartbeats 1000000 in
theorem comparison {F : Type} [Field F] [NumberField F]
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, NumberField (K n)]
    [∀ n, Algebra F (K n)] [∀ n, IsScalarTower ℚ F (K n)]
    [∀ n, FiniteDimensional F (K n)] [∀ n, IsGalois F (K n)]
    [∀ n, Fintype (K n ≃ₐ[F] K n)]
    {d k : ℕ} (m : ℕ → ℕ) (D : ℕ → ℝ) (η : ℝ) (direction : Fin d → ℂ)
    (S : ∀ n, AddSubgroup ((Fin k → Fin d) → ZMod (m n ^ k)))
    (g : ∀ n, (K n ≃ₐ[F] K n) → (Matrix (Fin d) (Fin d) (ZMod (m n ^ k)))ˣ)
    (h : ∀ᶠ n in atTop, Nonempty (MovingData
      (moving (m := m n) (S n) (g n) direction (D n) η) (D n ^ (-exponent d k)))) :
    ∀ᶠ n in atTop,
      ((univ.filter (fun γ : K n ≃ₐ[F] K n =>
        γ ≠ 1 ∧ moving (m := m n) (S n) (g n) direction (D n) η γ)).card : ℝ) <
        D n ^ (-exponent d k) * (Module.finrank ℚ (K n) : ℝ) := by
  filter_upwards [h] with n hn
  exact MovingData.upper _ _ (Classical.choice hn)

end
end Q484.MovingCompare

