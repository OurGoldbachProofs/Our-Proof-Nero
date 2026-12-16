import Q473Plus.Cad.ExpProduct
import Q473Plus.Cad.RelativeOpen

open Filter Topology NormedSpace

namespace Q473Plus.Cad

variable {k A : Type*} [NontriviallyNormedField k] [CompleteSpace k] [CharZero k]
  [NormedRing A] [NormedAlgebra k A] [CompleteSpace A] [FiniteDimensional k A]

def expDirections (k : Type*) [NontriviallyNormedField k] [NormedAlgebra k A]
    (S : Set A) : Set A := {X | ∀ᶠ t in 𝓝 (0 : k), exp (t • X) ∈ S}

theorem exp_image_open (hr : 0 < (expSeries k A).radius)
    (S : Set A) (hone : (1 : A) ∈ S) (hmul : ∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)
    (hs : ∀ᶠ g in 𝓝 (1 : A), g ∈ S → matrixLog hr g ∈ expDirections k S) :
    ∀ᶠ Y in 𝓝 (0 : Submodule.span k (expDirections k S)), exp Y.val ∈ S := by
  classical
  let M := Submodule.span k (expDirections k S)
  obtain ⟨v, hv, he, _⟩ := Submodule.exists_fun_fin_finrank_span_eq k (expDirections k S)
  obtain ⟨F, D, hf, hm, hd, hdv⟩ := exp_product hr v S hone hmul hv Finset.univ
  have hD : M ≤ D.range := by
    change Submodule.span k (expDirections k S) ≤ D.range
    refine he.ge.trans ?_
    apply Submodule.span_le.mpr
    rintro _ ⟨i, rfl⟩
    refine ⟨Pi.single i 1, ?_⟩
    change D (Pi.single i 1) = v i
    simp [hdv, Pi.single_apply, ite_smul]
  have hl : HasStrictFDerivAt (matrixLog hr) (1 : A →L[k] A) (F 0) := by
    rw [hf]
    exact matrixLog_strict hr
  have ht : Tendsto F (𝓝 0) (𝓝 1) := by simpa [hf] using hd.continuousAt.tendsto
  refine relative_open_at_zero M (matrixLog hr ∘ F) D (by simp [hf]) (hl.comp 0 hd) hD
    ?_ (fun X => exp X ∈ S) ?_
  · filter_upwards [hm, ht.eventually hs] with x hx hh
    exact Submodule.subset_span (hh hx)
  · filter_upwards [hm, ht.eventually (exp_matrixLog hr)] with x hx hh
    simpa only [Function.comp_apply, hh] using hx

end Q473Plus.Cad
