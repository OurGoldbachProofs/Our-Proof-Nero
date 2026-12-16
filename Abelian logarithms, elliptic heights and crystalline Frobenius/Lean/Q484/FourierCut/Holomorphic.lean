import Q484.FourierCut.ComplexDiff
import Mathlib

namespace Q484.FourierCut
noncomputable section
open Filter Topology
variable {d : ℕ}

def holoWordDeriv (v : Fin d → Fin d → ℂ) :
    List (Fin d) → ((Fin d → ℂ) → ℂ) → (Fin d → ℂ) → ℂ
  | [], f, z => f z
  | i :: l, f, z => fderiv ℂ (holoWordDeriv v l f) z (v i)

def holoMultiDeriv (v : Fin d → Fin d → ℂ) (k : Fin d → ℕ)
    (f : (Fin d → ℂ) → ℂ) : (Fin d → ℂ) → ℂ :=
  holoWordDeriv v ((List.ofFn fun i : Fin d => List.replicate (k i) i).flatten) f

theorem analyticAt_holoWordDeriv (v : Fin d → Fin d → ℂ) (l : List (Fin d))
    {f : (Fin d → ℂ) → ℂ} {z : Fin d → ℂ} (hf : AnalyticAt ℂ f z) :
    AnalyticAt ℂ (holoWordDeriv v l f) z := by
  induction l with
  | nil => exact hf
  | cons i l ih =>
    exact ((ContinuousLinearMap.apply ℂ ℂ (v i)).analyticAt _).comp ih.fderiv

private theorem complex_axis_deriv (x : Fin d → ℝ) (j : Fin d)
    {g : (Fin d → ℂ) → ℂ} (hg : AnalyticAt ℂ g (fun s => (x s : ℂ))) :
    deriv (fun t : ℝ => g (fun s => ((x + t • Pi.single j 1 : Fin d → ℝ) s : ℂ))) 0 =
      fderiv ℂ g (fun s => (x s : ℂ)) (Pi.single j 1) := by
  let z : Fin d → ℂ := fun s => x s
  let e : Fin d → ℂ := Pi.single j 1
  have h : HasDerivAt (fun t : ℂ => z + t • e) e 0 := by
    simpa using (((hasDerivAt_id' (0 : ℂ)).smul_const e).const_add z)
  have hd := hg.differentiableAt.hasFDerivAt.comp_hasDerivAt_of_eq 0 h
    (by simp [z])
  have he : (fun t : ℝ => g (fun s => ((x + t • Pi.single j 1 : Fin d → ℝ) s : ℂ))) =
      (fun t : ℝ => g (z + (t : ℂ) • e)) := by
    funext t
    congr 1
    funext s
    by_cases hs : s = j
    · subst s; simp [z, e]
    · simp [z, e, Pi.single_eq_of_ne hs]
  rw [he]
  exact hd.comp_ofReal.deriv

theorem complexWordDeriv_eq_holo (v : Fin d → Fin d → ℂ) (l : List (Fin d))
    {f : (Fin d → ℂ) → ℂ} {x : Fin d → ℝ} (hf : AnalyticAt ℂ f (fun j => (x j : ℂ))) :
    complexWordDeriv v l (fun y => f (fun j => (y j : ℂ))) x =
      holoWordDeriv v l f (fun j => (x j : ℂ)) := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [complexWordDeriv, holoWordDeriv]
    have hv : ∑ j, v i j • (Pi.single j 1 : Fin d → ℂ) = v i := by
      funext s
      simp [Finset.sum_apply, Pi.single_apply, apply_ite]
    let D := fderiv ℂ (holoWordDeriv v l f) (fun j => (x j : ℂ))
    have hsum : D (v i) = ∑ j, v i j * D (Pi.single j 1) := by
      calc
        _ = D (∑ j, v i j • (Pi.single j 1 : Fin d → ℂ)) := congrArg D hv.symm
        _ = _ := by simp [map_sum, map_smul]
    refine Eq.trans ?_ hsum.symm
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (fun w : ℂ => v i j * w)
    refine Eq.trans ?_ (complex_axis_deriv x j (analyticAt_holoWordDeriv v l hf))
    apply Filter.EventuallyEq.deriv_eq
    have ht : Tendsto (fun t : ℝ => fun s => ((x + t • Pi.single j 1 : Fin d → ℝ) s : ℂ))
        (𝓝 0) (𝓝 (fun s => (x s : ℂ))) := by
      have hc : Continuous (fun t : ℝ => fun s => ((x + t • Pi.single j 1 : Fin d → ℝ) s : ℂ)) := by
        fun_prop
      simpa using hc.tendsto 0
    filter_upwards [ht.eventually hf.eventually_analyticAt] with t ht'
    exact ih (x := x + t • Pi.single j 1) ht'

theorem complexMultiDeriv_eq_holo (v : Fin d → Fin d → ℂ) (k : Fin d → ℕ)
    {f : (Fin d → ℂ) → ℂ} {x : Fin d → ℝ} (hf : AnalyticAt ℂ f (fun j => (x j : ℂ))) :
    complexMultiDeriv v k (fun y => f (fun j => (y j : ℂ))) x =
      holoMultiDeriv v k f (fun j => (x j : ℂ)) :=
  complexWordDeriv_eq_holo v _ hf

end
end Q484.FourierCut
