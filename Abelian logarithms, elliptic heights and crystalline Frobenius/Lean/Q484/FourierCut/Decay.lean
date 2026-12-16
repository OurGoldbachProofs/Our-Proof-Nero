import Q484.FourierCut.Local
import Q484.FourierCut.Axes
import Q484.FourierCut.Slice
import Q484.Arch.Shell

namespace Q484.FourierCut

open Filter Topology UnitAddTorus Q484.Arch

noncomputable def axisLine {d : ℕ} (f : UnitAddTorus (Fin d) → ℂ)
    (x : UnitAddTorus (Fin d)) (i : Fin d) (t : ℝ) : ℂ :=
  f (x + Pi.single i (t : UnitAddCircle))

/-- The local representatives may be chosen separately at each centre.
The radius is uniform, and the cutoff is a single box convolution. -/
theorem torus_decay {d q : ℕ} {η r B : ℝ}
    (hr : 0 < r) (hη : 0 < η) (hB : 0 ≤ B)
    {F : (Fin d → ℝ) → ℂ} (hF : Continuous F) (hFb : ∀ y, ‖F y‖ ≤ 1)
    {f : UnitAddTorus (Fin d) → ℂ} (hf : Continuous f)
    (hloc : ∀ (x : UnitAddTorus (Fin d)) (i : Fin d) (t : ℝ),
      ∃ (y : Fin d → ℝ) (G : ℂ → ℂ),
        DiffContOnCl ℂ G (Metric.ball (t : ℂ) η) ∧
        (∀ z ∈ Metric.sphere (t : ℂ) η, ‖G z‖ ≤ B) ∧
        axisLine f x i =ᶠ[𝓝 t] (fun s : ℝ => G s) *
          (fun s : ℝ => axesAvg r q (List.finRange d) F (y + Pi.single i s)))
    (u : Fin d → ℤ) (hu : 0 < shellRadius u) :
    ‖mFourierCoeff f u‖ ≤ B * (((q : ℝ) / η + 1 / r) / (shellRadius u : ℝ)) ^ q := by
  obtain ⟨i, hi⟩ : ∃ i, (u i).natAbs = shellRadius u := by
    by_contra! h
    have : shellRadius u ≤ shellRadius u - 1 := by
      apply Finset.sup_le
      intro j _
      have hj : (u j).natAbs ≤ shellRadius u :=
        Finset.le_sup (f := fun k => (u k).natAbs) (Finset.mem_univ j)
      specialize h j
      omega
    omega
  have hn : u i ≠ 0 := by omega
  have him : i ∈ List.finRange d := by simp
  have hline (x : UnitAddTorus (Fin d)) (t : ℝ) :
      ContDiffAt ℝ q (axisLine f x i) t ∧ ‖axisLine f x i t‖ ≤ B ∧
      ‖iteratedDeriv q (axisLine f x i) t‖ ≤ B * ((q : ℝ) / η + 1 / r) ^ q := by
    obtain ⟨y, G, hG, hGb, he⟩ := hloc x i t
    refine local_product_estimate (S := 1 / r) (f := axisLine f x i) (x := t) (q := q) hη hB (by positivity)
      (axesAvg_contDiff hF hr q him y).contDiffAt ?_ G hG hGb he
    intro a ha
    simpa only [one_mul] using axesAvg_bound hF hFb hr ha him y t
  rw [← hi]
  exact norm_mFourierCoeff_le_div_pow (B := B) (C := (q : ℝ) / η + 1 / r) (q := q) hf u i hn
    (fun x => contDiff_iff_contDiffAt.mpr fun t => (hline x t).1)
    (fun x t => (hline x t).2.2)

end Q484.FourierCut

