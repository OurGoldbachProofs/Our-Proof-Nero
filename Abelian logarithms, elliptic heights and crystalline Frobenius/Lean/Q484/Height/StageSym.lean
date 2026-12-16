import Q484.Stopping.Distance
import Q484.Stopping.Symmetry
import Q484.Height.MarkTensor

namespace Q484.Height
open Q484.Stopping Q484.Readout
variable {σ : Type} [Fintype σ] [DecidableEq σ]

/-- Applies in particular to the initial normalized Heisenberg vector. -/
theorem pure_stage_hs (k : ℕ) (w : σ → ℂ) :
    ∀ g ∈ symmetryForms σ k, integralForm ℂ g (pureCoordinates k w) = 0 := by
  rintro g ⟨x,π,rfl⟩
  rw [equality_form, sub_eq_zero]
  exact (Equiv.prod_comp π (fun i => w (x i))).symm

theorem pure_stage_hb (k : ℕ) (w : σ → ℂ) (H : ℕ → ℤ) (ε : ℕ → ℝ)
    (j R : ℕ) (hR : 1 ≤ R) (hb : ∀ l < j, H l ≤ (R : ℤ)) :
    ∀ g ∈ stageForms (symmetryForms σ k) (pureCoordinates k w) H ε j,
      ∀ a, (g a).natAbs ≤ R := by
  intro g hg a
  rcases hg with hsym | ⟨l,hl,hnorm,_⟩
  · apply le_trans _ hR
    obtain ⟨x, π, rfl⟩ := hsym
    simp only [Pi.sub_apply, Pi.single_apply]
    split_ifs <;> decide
  · have h := (hnorm a).trans (hb l hl)
    have hh : ((g a).natAbs : ℤ) ≤ (R : ℤ) := by
      rw [Int.natCast_natAbs]
      exact h
    exact_mod_cast hh

theorem pure_stage_distance (k : ℕ) (w : σ → ℂ)
    (H : ℕ → ℤ) (ε : ℕ → ℝ) (j R : ℕ) (δ : ℝ)
    (hR : 1 ≤ R) (hb : ∀ l < j, H l ≤ (R : ℤ))
    (hδ : 0 ≤ δ) (he : ∀ l < j, ε l ≤ δ) :
    let d := Fintype.card (Fin k → σ)
    let h := pureCoordinates k w
    ∃ v ∈ equationSpace ℂ (stageForms (symmetryForms σ k) h H ε j),
      ‖h-v‖ ≤ (d : ℝ) * ((d.factorial : ℝ) * ((R:ℝ)+1)^d * δ) :=
  stage_distance _ _ H ε j R δ (pure_stage_hs k w)
    (pure_stage_hb k w H ε j R hR hb) hδ he

end Q484.Height



