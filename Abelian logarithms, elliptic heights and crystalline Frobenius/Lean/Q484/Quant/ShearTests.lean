import Q484.Stopping.ShearStability

namespace Q484.Quant
open Q484.Stopping Q484.Readout Filter MvPolynomial

theorem shear_tests (ι : Type) [Fintype ι] [DecidableEq ι] (k : ℕ) :
    ∃ s : Finset (ι → ℤ), ∀ W : Submodule ℂ (TensorWord ι k → ℂ),
      (∀ b ∈ s, ∀ v ∈ W, tensorShear k (fun j => (b j : ℂ)) v ∈ W) →
      ∀ x : ι → ℂ, ∀ v ∈ W, tensorShear k x v ∈ W := by
  obtain ⟨s,_,hs⟩ := finite_integral_invariance_tests (1 : MvPolynomial ι ℂ)
    one_ne_zero (tensorDegree ι k) (tensorEntryC k) (tensorEntryC_degree k) tensorMatrixUnit
  simp only [tensorShear_expansion] at hs
  refine ⟨s,?_⟩
  intro W h x v hv
  by_contra hn
  obtain ⟨b,hb,hbad⟩ := hs W v x hn
  exact hbad (h b hb v hv)

theorem eventual_shear_of_integral {ι α : Type} [Fintype ι] [DecidableEq ι]
    (k : ℕ) (l : Filter α) (W : α → Submodule ℂ (TensorWord ι k → ℂ))
    (hs : ∀ b : ι → ℤ, ∀ᶠ n in l, ∀ v ∈ W n, tensorShear k (fun j => (b j : ℂ)) v ∈ W n) :
    ∀ᶠ n in l, ∀ x : ι → ℂ, ∀ v ∈ W n, tensorShear k x v ∈ W n := by
  obtain ⟨s,ht⟩ := shear_tests ι k
  have h : ∀ᶠ n in l, ∀ b ∈ s, ∀ v ∈ W n, tensorShear k (fun j => (b j : ℂ)) v ∈ W n :=
    (eventually_all_finset s).mpr fun b _ => hs b
  exact h.mono fun n hn => ht (W n) hn

end Q484.Quant

