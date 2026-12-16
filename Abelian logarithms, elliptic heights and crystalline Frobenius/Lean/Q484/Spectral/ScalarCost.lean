import Q484.Spectral.DirectSum

namespace Q484.Spectral

open scoped Classical

variable {S : Type*} [Fintype S] {d : S → Type*} [∀ i, Fintype (d i)]

/-- Put the interpolation coefficient on one site and use identity maps elsewhere. -/
noncomputable def scalarSite (d : S → Type*) (p : S) (w : ℂ) (i : S) :
    Matrix (d i) (d i) ℂ :=
  fun x y => if x = y then (if i = p then w else 1) else 0

theorem contract_scalarSite (p : S) (w : ℂ) (T : (∀ i, d i) → ℂ) :
    contractSites (scalarSite d p w) T = w • T := by
  funext x
  unfold contractSites
  rw [Finset.sum_eq_single x]
  · simp [scalarSite]
  · intro y _ hy
    have hn : ¬ ∀ i, x i = y i := fun h => hy (funext h).symm
    obtain ⟨i, hi⟩ := not_forall.mp hn
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [scalarSite, hi]), zero_mul]
  · simp

theorem spectral_smul_le [Nonempty S] (w : ℂ) (T : (∀ i, d i) → ℂ)
    (φ : ((∀ i, d i) → ℂ) → ℝ)
    (mono : ∀ (A : ∀ i, Matrix (d i) (d i) ℂ) V, φ (contractSites A V) ≤ φ V) :
    φ (w • T) ≤ φ T := by
  obtain ⟨p⟩ := ‹Nonempty S›
  rw [← contract_scalarSite p w T]
  exact mono _ _

end Q484.Spectral
