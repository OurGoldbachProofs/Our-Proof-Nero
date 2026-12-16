import Q484.Compression.PhaseLinear

namespace Q484.Compression

def identitySelections (σ : Type*) [Fintype σ] [DecidableEq σ] : Finset (Finset σ) :=
  (Finset.univ : Finset σ).image (fun j => ({j} : Finset σ))

noncomputable def identityMatrix (σ : Type*) [Fintype σ] [DecidableEq σ] :
    Matrix ↥(identitySelections σ) σ ℂ :=
  Matrix.of fun c x => if c.val = {x} then 1 else 0

theorem identity_phase {σ : Type*} [Fintype σ] [DecidableEq σ] (r : σ → ℂ) :
    phaseCoordinates (identitySelections σ) (identityMatrix σ) r = r := by
  funext x
  let c : ↥(identitySelections σ) :=
    ⟨{x}, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩⟩
  unfold phaseCoordinates
  rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ _)]
  · simp [identityMatrix,c]
  · intro d _ hd
    have h : d.val ≠ {x} := fun he => hd (Subtype.ext he)
    simp [identityMatrix,h]

end Q484.Compression
