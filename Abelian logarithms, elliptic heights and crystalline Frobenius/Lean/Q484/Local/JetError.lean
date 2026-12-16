import Q484.Local.Replacement
import Q484.Local.Tail

namespace Q484.Local

variable {K ι α : Type*} [NormedField K] [Fintype ι] [DecidableEq ι]

/-- Lines 980–1018. Evaluate the finite Taylor sum before applying
the common correction. The series identity and uniform Gauss bound
are the analytic inputs, with the jet radius cost included in M. -/
theorem corrected_jet_error
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (L original correction lift : Matrix ι ι K)
    (c : ι → ι → α → K) (mon : α → K) (degree : α → ℕ)
    (A : ℕ) (keep : Finset α) (trunc : ∀ a, degree a ≤ A → a ∈ keep)
    {M r δ ε : ℝ} (hm : 0 ≤ M) (hr : 0 ≤ r) (margin : r < δ)
    (gauss : ∀ i j a, ‖c i j a‖ * δ ^ degree a ≤ M)
    (eval : ∀ a, ‖mon a‖ ≤ r ^ degree a)
    (series : ∀ i j, HasSum (fun a => c i j a * mon a) (original i j))
    (precision : M * (r / δ) ^ (A + 1) ≤ ε) :
    let sample : Matrix ι ι K := Matrix.of fun i j => ∑ a ∈ keep, c i j a * mon a
    (∀ i j, ‖(L - original + sample * (1 - correction) - lift) i j‖ ≤ ε) →
    ∀ i j, ‖(L - (sample * correction + lift)) i j‖ ≤ ε := by
  intro sample hlift i j
  rw [replacement_error_identity L original sample correction lift, Matrix.add_apply]
  apply (ultra _ _).trans
  refine max_le ?_ (hlift i j)
  rw [Matrix.sub_apply, norm_sub_rev]
  exact (taylorGaussTail ultra (c i j) mon degree A keep trunc hm hr margin
    (gauss i j) eval (series i j)).trans precision

end Q484.Local
