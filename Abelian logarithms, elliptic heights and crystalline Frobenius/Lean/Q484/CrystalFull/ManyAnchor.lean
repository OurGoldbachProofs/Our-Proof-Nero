import Q484.CrystalFull.ManyStage

namespace Q484.CrystalFull
open Q484.Height Q484.JointCrystal Q484.Crystal MvPolynomial Filter Topology
attribute [local instance] primeFact
noncomputable section
variable {σ : Type} [DecidableEq σ] [Fintype σ]
  {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {E : Option σ → WeierstrassCurve.Affine K} (d : ∀ i, CurveBetti (E i) L)

/-- If a complex sample is nonzero, its approximants eventually have
a uniformly nonzero homogeneous readout. -/
theorem many_anchor_bound (p : MvPolynomial (Empty ⊕ Slots σ) ℚ) :
    ∃ n : ℕ, ∀ h ≥ n, ∃ (R : Form σ h) (tests : Finset (Fin 5 → ℤ)),
      (∀ (F : Frame ℂ) (U : σ → Frame ℂ), F.det ≠ 0 →
        R (pairColumn h F U) = F.det ^ h *
          aeval (manyEntries Empty.elim (fun i => F⁻¹ * U i)) p) ∧
      ∀ (F : Frame ℂ) (U B : σ → Frame ℂ), F.det ≠ 0 →
        (∀ i, F.det = (U i).det) → (∀ i, (B i).det = 1) →
        aeval (manyEntries Empty.elim B) p ≠ 0 →
        ∀ W : ℕ → Submodule ℂ (Words σ h → ℂ),
          (∀ᶠ m in atTop, Nonempty (ReductionWindow d (GoodPlace d) h (W m) tests)) →
          ∀ v : ℕ → Words σ h → ℂ, (∀ᶠ m in atTop, v m ∈ W m) →
          Tendsto v atTop (𝓝 (pairColumn h F U)) →
          ∃ w : ℕ → Words σ h → ℂ,
            Tendsto w atTop (𝓝 (pairColumn h F (fun i => F * B i))) ∧
            ∀ᶠ m in atTop, w m ∈ W m ∧
              ‖F.det ^ h * aeval (manyEntries Empty.elim B) p‖ / 2 < ‖R (w m)‖ := by
  obtain ⟨n,hn⟩ := many_readout p
  refine ⟨n,?_⟩
  intro h hh
  obtain ⟨R,hR⟩ := hn h hh
  obtain ⟨tests,ht⟩ := many_sample_limit d h
  refine ⟨R,tests,hR,?_⟩
  intro F U B hf he hb hne W hw v hv hlim
  obtain ⟨w,hm,hl⟩ := ht F U B hf he hb W hw v hv hlim
  refine ⟨w,hl,?_⟩
  have hr := ((R.continuous_of_finiteDimensional.tendsto _).comp hl).norm
  rw [hR F _ hf, show (fun i => F⁻¹ * (F * B i)) = B from
    funext fun i => readingFrame F (B i) hf] at hr
  have hp := norm_pos_iff.mpr (mul_ne_zero (pow_ne_zero h hf) hne)
  exact hm.and (hr.eventually (Ioi_mem_nhds (half_lt_self hp)))

end
end Q484.CrystalFull

