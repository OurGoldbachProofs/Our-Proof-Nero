import Q484.MovingCompare.ChainBasis

namespace Q484.MovingCompare
open Q484.Tensor Q484.Stopping

set_option maxHeartbeats 1600000 in
theorem boxed_lattice_separate {G : Type} {d k m : ℕ}
    {S : AddSubgroup ((Fin k → Fin d) → ZMod (m ^ k))}
    {g : G → (Matrix (Fin d) (Fin d) (ZMod (m ^ k)))ˣ}
    {direction : Fin d → ℂ} {D η : ℝ} {γ : G}
    (h : boxed (m := m) S g direction D η γ)
    (hm : 0 < m) (hi : (relabelGroup (g γ) S).index = m)
    (hD : 1 ≤ D) (hη : 0 ≤ η) :
    ∃ W : Submodule ℚ ((Fin k → Fin d) → ℚ),
      rectangle (relabelGroup (g γ) S) D η W ∧
      ∃ w : ℕ, 0 < w ∧ ∃ v : Module.Basis (Fin w) ℤ (lattice W),
      D ^ (η + 2 * exponent d k * k * w) * (∏ i, ‖(v i).val‖) ≤
        ((relabelGroup (g γ) S ⊔ (lattice W).toAddSubgroup.map (reduceIntegral (m ^ k))).index : ℝ) ∧
      (∀ i, ‖(v i).val‖ ≤ (m : ℝ)) ∧
      ∀ (P : Type) [Fintype P] (n : ℕ) (ε : ℝ) (freq : P → Fin w → ℤ),
        Function.Injective freq → Fintype.card P ^ 2 < n → 0 ≤ ε →
        ∃ z : Fin w → ℂ,
        (∀ p q, p ≠ q → ε ≤ ‖∑ i, ((freq p i : ℂ) - (freq q i : ℂ)) * z i‖) ∧
        ‖(∑ i, z i • (latticeComplexBasis v i).val) - tensorPoint k direction‖ ≤
          2 * (2 : ℝ) ^ (-2 * ((m : ℝ) * D ^ (2 * exponent d k))) +
            w * (2 * ε * n * (Real.sqrt (Fintype.card (Fin k → Fin d)) * m)) := by
  obtain ⟨W, hw, hr, x, hx, hdist⟩ := h
  obtain ⟨w,hw',v,hv,hb⟩ := basis_bound hm hi hD hη hw
  refine ⟨W,hr,w,hw',v,hv,hb,?_⟩
  intro P inst n ε freq hf hn he
  let b := latticeComplexBasis v
  let y : complexSpace W := ⟨x,hx⟩
  obtain ⟨z,hz,hs⟩ := perturb_frequencies freq hf (fun i => b.repr y i) hn ε he
  refine ⟨z, hs, ?_⟩
  have rep := congrArg (complexSpace W).subtype (b.sum_repr y)
  simp only [map_sum, map_smul, Submodule.subtype_apply] at rep
  have bound := perturb_basis_bound (fun i => (b i).val) (fun i => b.repr y i)
    z (tensorPoint k direction) (by positivity : 0 ≤ 2 * ε * n) hz (latticeComplexBound v hb)
  rw [rep, Fintype.card_fin, norm_sub_rev y.val] at bound
  exact bound.trans (add_le_add hdist.le le_rfl)

end Q484.MovingCompare
