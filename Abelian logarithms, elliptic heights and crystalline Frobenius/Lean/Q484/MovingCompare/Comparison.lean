import Q484.MovingCompare.Gain

namespace Q484.MovingCompare
open Q484.Tensor Q484.Stopping Finset Filter
open scoped Classical
noncomputable section

def rectangle {d k N : ℕ} (S : AddSubgroup ((Fin k → Fin d) → ZMod N))
    (D η : ℝ) (W : Submodule ℚ ((Fin k → Fin d) → ℚ)) : Prop :=
    let idx := ((S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral N)).index : ℝ)
    ∃ w : ℕ, 0 < w ∧ ∃ v : Module.Basis (Fin w) ℤ (lattice W),
      let Q := ((∏ i, sideMultiplier (fun j => ‖(v j).val‖)
        D (2 * exponent d k * k) η i : ℕ) : ℝ)
      ∀ n : ℕ, (n : ℝ) * (η / 2 * Real.log D - w) ≤ Real.log ((⌈idx / Q⌉₊ : ℝ)^n) ∧
        0 < Q ∧ Real.log (Q / idx) ≤ -(η / 2 * Real.log D - w)

def boxed {G : Type} {d k m : ℕ}
    (S : AddSubgroup ((Fin k → Fin d) → ZMod (m ^ k)))
    (g : G → (Matrix (Fin d) (Fin d) (ZMod (m ^ k)))ˣ)
    (direction : Fin d → ℂ) (D η : ℝ) (γ : G) : Prop :=
  ∃ W : Submodule ℚ ((Fin k → Fin d) → ℚ),
    satisfies (relabelGroup (g γ) S) D η W ∧
    rectangle (relabelGroup (g γ) S) D η W ∧
    ∃ z ∈ complexSpace W,
      ‖(WithLp.toLp 2 (fun j : Fin k → Fin d => ∏ r, direction (j r)) :
        EuclideanSpace ℂ (Fin k → Fin d)) - z‖ <
        2 * (2 : ℝ) ^ (-2 * ((m : ℝ) * D ^ (2 * exponent d k)))

set_option maxHeartbeats 1000000 in
theorem comparison_of_boxes {F : Type} [Field F] [NumberField F]
    {K : ℕ → Type} [∀ n, Field (K n)] [∀ n, NumberField (K n)]
    [∀ n, Algebra F (K n)] [∀ n, IsScalarTower ℚ F (K n)]
    [∀ n, FiniteDimensional F (K n)] [∀ n, IsGalois F (K n)]
    [∀ n, Fintype (K n ≃ₐ[F] K n)]
    {d k : ℕ} (m : ℕ → ℕ) (D : ℕ → ℝ) (η : ℝ) (direction : Fin d → ℂ)
    (S : ∀ n, AddSubgroup ((Fin k → Fin d) → ZMod (m n ^ k)))
    (g : ∀ n, (K n ≃ₐ[F] K n) → (Matrix (Fin d) (Fin d) (ZMod (m n ^ k)))ˣ)
    (hη : 0 ≤ η) (hD : ∀ᶠ n in atTop, 1 ≤ D n)
    (h : ∀ᶠ n in atTop, Nonempty (MovingData
      (boxed (m := m n) (S n) (g n) direction (D n) η) (D n ^ (-exponent d k)))) :
    ∀ᶠ n in atTop,
      ((univ.filter (fun γ : K n ≃ₐ[F] K n =>
        γ ≠ 1 ∧ moving (m := m n) (S n) (g n) direction (D n) η γ)).card : ℝ) <
        D n ^ (-exponent d k) * (Module.finrank ℚ (K n) : ℝ) := by
  filter_upwards [h,hD] with n hn hDn
  refine lt_of_le_of_lt ?_ (MovingData.upper _ _ (Classical.choice hn))
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro γ hγ
  obtain ⟨hu, hne, W, hw, hdist⟩ := Finset.mem_filter.mp hγ
  refine Finset.mem_filter.mpr ⟨hu, hne, W, hw, gain hDn hη hw, ?_⟩
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (-2 * ((m n : ℝ) * D n ^ (2 * exponent d k))) := by
    positivity
  obtain ⟨z,hz,he⟩ := (Metric.infDist_lt_iff ⟨0,(complexSpace W).zero_mem⟩).mp
    (hdist.trans_lt (show _ < 2 * (2 : ℝ) ^ (-2 * ((m n : ℝ) * D n ^ (2 * exponent d k))) by
      linarith only [hpos]))
  exact ⟨z,hz,by rwa [dist_eq_norm] at he⟩

end
end Q484.MovingCompare



