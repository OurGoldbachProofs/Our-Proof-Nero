import Q484.FourierCut.Lift

namespace Q484.FourierCut
open Topology Filter
noncomputable section
variable {d : ℕ}

theorem exists_torus_periodization {f : (Fin d → ℝ) → ℂ} {δ : ℝ}
    (hf : Continuous f) (hδ : 0 < δ)
    (hs : ∀ x, f x ≠ 0 → ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) :
    ∃ g : C(UnitAddTorus (Fin d), ℂ),
      (∀ x : Fin d → ℝ, (∀ i, x i ∈ Set.Icc (0 : ℝ) 1) → g (torusProj x) = f x) ∧
      ∀ x : Fin d → ℝ, ∃ n : Fin d → ℤ,
        ∀ᶠ y in 𝓝 x, g (torusProj y) = f (y - fun j => (n j : ℝ)) := by
  let F := fun x : Fin d → ℝ => ∑' n : Fin d → ℤ, f (x - fun j => (n j : ℝ))
  have he (x : Fin d → ℝ) (n : Fin d → ℤ)
      (hx : ∀ i, x i - (n i : ℝ) ∈ Set.Icc (0 : ℝ) 1) :
      ∀ᶠ y in 𝓝 x, F y = f (y - fun j => (n j : ℝ)) := by
    have hnear : ∀ᶠ y in 𝓝 x, ∀ i, y i - (n i : ℝ) ∈ Set.Ioo (-δ) (1 + δ) := by
      apply eventually_all.mpr
      intro i
      have h : Continuous (fun y : Fin d → ℝ => y i - (n i : ℝ)) :=
        (continuous_apply i).sub continuous_const
      apply h.continuousAt.eventually
      apply isOpen_Ioo.eventually_mem
      change x i - (n i : ℝ) ∈ Set.Ioo (-δ) (1 + δ)
      exact ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    filter_upwards [hnear] with y hy
    unfold F
    apply tsum_eq_single n
    intro m hm
    by_contra h
    apply hm
    funext i
    have hi := hs _ h i
    simp only [Pi.sub_apply] at hi
    have h₁ : (m i : ℝ) < (n i : ℝ) + 1 := by linarith [(hy i).2, hi.1]
    have h₂ : (n i : ℝ) < (m i : ℝ) + 1 := by linarith [(hy i).1, hi.2]
    have h₃ : m i < n i + 1 := by exact_mod_cast h₁
    have h₄ : n i < m i + 1 := by exact_mod_cast h₂
    omega
  have hl (x : Fin d → ℝ) := he x (fun i => ⌊x i⌋)
    (fun i => ⟨sub_nonneg.mpr (Int.floor_le _), by linarith [Int.lt_floor_add_one (x i)]⟩)
  have hc : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    have h : Continuous (fun y => f (y - fun i => (⌊x i⌋ : ℝ))) :=
      hf.comp (continuous_id.sub continuous_const)
    exact h.continuousAt.congr (Filter.EventuallyEq.symm (hl x))
  have hp (x : Fin d → ℝ) (n : Fin d → ℤ) : F (x + fun j => (n j : ℝ)) = F x := by
    unfold F
    rw [← (Equiv.addRight n).tsum_eq (fun m : Fin d → ℤ =>
      f ((x + fun j => (n j : ℝ)) - fun j => (m j : ℝ)))]
    apply tsum_congr
    intro m
    congr 1
    funext i
    change x i + (n i : ℝ) - ((m i + n i : ℤ) : ℝ) = x i - (m i : ℝ)
    push_cast
    ring
  obtain ⟨g, hg⟩ := exists_torus_descent hc hp
  refine ⟨g, ?_, ?_⟩
  · intro x hx
    rw [hg]
    have h0 : (fun j => ((0 : Fin d → ℤ) j : ℝ)) = (0 : Fin d → ℝ) := by
      funext j
      simp
    simpa only [h0, sub_zero] using (he x 0 (by simpa using hx)).self_of_nhds
  · intro x
    refine ⟨fun i => ⌊x i⌋, ?_⟩
    simpa only [hg] using hl x

end
end Q484.FourierCut
