import Mathlib

namespace Q484.Tubes

open Filter Topology

/-- Divide out the full multiplicity at one point, retaining analyticity
on the original set even when it extends beyond the disc of roots. -/
theorem remove_root {f : ℂ → ℂ} {s : Set ℂ} {a : ℂ}
    (hf : AnalyticOnNhd ℂ f s) (ha : a ∈ s) (ho : analyticOrderAt f a ≠ ⊤) :
    ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g s ∧ g a ≠ 0 ∧
      ∀ x : ℂ, f x = (x - a) ^ analyticOrderNatAt f a * g x := by
  classical
  obtain ⟨u, hu, hne, he⟩ := (hf a ha).analyticOrderAt_ne_top.mp ho
  have hloc : ∀ᶠ x in 𝓝 a, f x = (x - a) ^ analyticOrderNatAt f a * u x := he
  let g := fun x : ℂ => if x = a then u a else f x / (x - a) ^ analyticOrderNatAt f a
  have ga : g a = u a := by simp [g]
  refine ⟨g, ?_, by rw [ga]; exact hne, ?_⟩
  · intro x hx
    by_cases h : x = a
    · subst x
      apply hu.congr
      filter_upwards [hloc] with y hy
      by_cases hya : y = a
      · subst y
        exact ga.symm
      · simp only [g, if_neg hya]
        exact (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr hya))).mpr
          ((mul_comm _ _).trans hy.symm)
    · have hp : AnalyticAt ℂ (fun y : ℂ => (y - a) ^ analyticOrderNatAt f a) x :=
        (analyticAt_id.sub analyticAt_const).pow _
      apply ((hf x hx).fun_div hp (pow_ne_zero _ (sub_ne_zero.mpr h))).congr
      have hne' : ∀ᶠ y in 𝓝 x, y ≠ a := by
        change ({a}ᶜ : Set ℂ) ∈ 𝓝 x
        exact isOpen_compl_singleton.mem_nhds h
      filter_upwards [hne'] with y hy
      simp only [g, if_neg hy]
  · intro x
    by_cases h : x = a
    · subst x
      rw [ga]
      exact hloc.self_of_nhds
    · simp only [g, if_neg h]
      rw [mul_comm, div_mul_cancel₀ _ (pow_ne_zero _ (sub_ne_zero.mpr h))]

end Q484.Tubes
