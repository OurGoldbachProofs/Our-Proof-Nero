import Mathlib

open Filter Topology

namespace Q473Plus.Cad

variable {k A E : Type*} [NontriviallyNormedField k] [CompleteSpace k]
  [NormedAddCommGroup A] [NormedSpace k A] [FiniteDimensional k A]
  [NormedAddCommGroup E] [NormedSpace k E] [CompleteSpace E]

theorem relative_open_at_zero (M : Submodule k A) (F : E → A) (D : E →L[k] A)
    (hf : F 0 = 0) (hd : HasStrictFDerivAt F D 0) (hr : M ≤ D.range)
    (hm : ∀ᶠ x in 𝓝 0, F x ∈ M) (P : A → Prop) (hp : ∀ᶠ x in 𝓝 0, P (F x)) :
    ∀ᶠ y in 𝓝 (0 : M), P y.val := by
  obtain ⟨q, hq⟩ := M.subtype.exists_leftInverse_of_injective M.ker_subtype
  let Q := q.toContinuousLinearMap
  have hQ (y : M) : Q y.val = y := LinearMap.congr_fun hq y
  have hsur : (Q.comp D).range = ⊤ := by
    apply top_unique
    intro y _
    obtain ⟨x, hx⟩ := hr y.property
    exact ⟨x, (congrArg Q hx).trans (hQ y)⟩
  letI : CompleteSpace M := FiniteDimensional.complete k M
  have hh := (Q.hasStrictFDerivAt.comp 0 hd).map_nhds_eq_of_surj hsur
  rw [hf, map_zero] at hh
  rw [← hh]
  apply Filter.eventually_map.mpr
  filter_upwards [hm, hp] with x hx hpx
  change P (Q (F x)).val
  rw [show Q (F x) = (⟨F x, hx⟩ : M) from hQ ⟨F x, hx⟩]
  exact hpx

end Q473Plus.Cad
