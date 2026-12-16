import Q484.MovingCompare.Comparison
import Q484.Tensor.Perturb
import Q484.Smooth.EntryRound

namespace Q484.MovingCompare
open Q484.Tensor Q484.Smooth

noncomputable section

def tensorPoint {d : ℕ} (k : ℕ) (u : Fin d → ℂ) :
    EuclideanSpace ℂ (Fin k → Fin d) :=
  WithLp.toLp 2 fun j => ∏ r, u (j r)

set_option maxHeartbeats 1200000 in
theorem boxed_separate {G P : Type} [Fintype P] {d k m w n : ℕ}
    {S : AddSubgroup ((Fin k → Fin d) → ZMod (m ^ k))}
    {g : G → (Matrix (Fin d) (Fin d) (ZMod (m ^ k)))ˣ}
    {direction : Fin d → ℂ} {D η ε B : ℝ} {γ : G}
    (h : boxed (m := m) S g direction D η γ)
    (freq : P → Fin w → ℤ) (hf : Function.Injective freq)
    (hn : Fintype.card P ^ 2 < n) (he : 0 ≤ ε) :
    ∃ W : Submodule ℚ ((Fin k → Fin d) → ℚ),
      satisfies (relabelGroup (g γ) S) D η W ∧
      rectangle (relabelGroup (g γ) S) D η W ∧
      ∀ b : Module.Basis (Fin w) ℂ (complexSpace W),
      (∀ i, ‖(b i).val‖ ≤ B) →
      ∃ z : Fin w → ℂ,
        (∀ p q, p ≠ q → ε ≤ ‖∑ i, ((freq p i : ℂ) - (freq q i : ℂ)) * z i‖) ∧
        ‖(∑ i, z i • (b i).val) - tensorPoint k direction‖ ≤
          2 * (2 : ℝ) ^ (-2 * ((m : ℝ) * D ^ (2 * exponent d k))) +
            w * (2 * ε * n * B) := by
  obtain ⟨W, hw, hr, x, hx, hdist⟩ := h
  refine ⟨W, hw, hr, ?_⟩
  intro b hb
  let y : complexSpace W := ⟨x,hx⟩
  obtain ⟨z,hz,hs⟩ := perturb_frequencies freq hf (fun i => b.repr y i) hn ε he
  refine ⟨z, hs, ?_⟩
  have rep := congrArg (complexSpace W).subtype (b.sum_repr y)
  simp only [map_sum, map_smul, Submodule.subtype_apply] at rep
  have bound := perturb_basis_bound (fun i => (b i).val) (fun i => b.repr y i)
    z (tensorPoint k direction) (by positivity : 0 ≤ 2 * ε * n) hz hb
  rw [rep, Fintype.card_fin, norm_sub_rev y.val] at bound
  exact bound.trans (add_le_add hdist.le le_rfl)

/-- The low-rank part of the actual letter stays in place. -/
def changeLetter (U old new loc : ℂ) : ℂ := U + ((new - old) + loc)

theorem chain_entries {J L E : Type} [NormedAddCommGroup E] {X : J → Type}
    (U loc : L → ∀ j, Matrix (X j) (X j) ℂ)
    (ideal : E → L → ∀ j, Matrix (X j) (X j) ℂ)
    (x y : E) {radius : ℝ} (hy : ‖y - x‖ ≤ radius)
    (A C shift b δ : J → ℝ)
    (hU : ∀ l j r s, ‖U l j r s‖ ≤ A j)
    (hL : ∀ l j r s, ‖loc l j r s‖ ≤ shift j)
    (hc : ∀ j, 0 ≤ C j)
    (hI : ∀ z, ‖z - x‖ ≤ radius → ∀ l j r s,
      ‖ideal z l j r s - ideal x l j r s‖ ≤ C j * ‖z - x‖)
    (hδ : ∀ j, C j * radius + shift j ≤ δ j * b j)
    (hb : ∀ j, A j + δ j * b j ≤ b j) :
    ∀ l j r s, entryApprox (b j) (δ j * b j) (U l j r s)
      (changeLetter (U l j r s) (ideal x l j r s) (ideal y l j r s) (loc l j r s)) := by
  intro l j r s
  refine entryApprox_of_round (hU l j r s) ?_ (hb j)
  unfold changeLetter
  rw [norm_sub_rev, add_sub_cancel_left]
  exact (norm_add_le _ _).trans ((add_le_add
    ((hI y hy l j r s).trans (mul_le_mul_of_nonneg_left hy (hc j)))
    (hL l j r s)).trans (hδ j))

end
end Q484.MovingCompare
