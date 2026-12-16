import Q484.Readout.JetRadius
import Q484.Readout.WordExpansion
import Q484.Readout.SeriesUnique
import Q484.FourierCut.JetValue
import Q484.FourierCut.Polynomial

namespace Q484.Readout
open Q484.FourierCut Filter Topology

variable {d : ℕ} {R r W : ℝ}

private theorem boundedMultiExpansion {f : (Fin d → ℂ) → ℂ}
    (ha : AnalyticAt ℂ f 0) (hd : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hb : ∀ w ∈ Metric.ball (0 : Fin d → ℂ) R, ‖f w‖ ≤ W) :
    ∃ b : (Fin d → ℕ) → ℂ, ∀ z : Fin d → ℂ, ‖z‖ < R →
      HasSum (fun k => b k * ∏ i, z i ^ k i) (f z) := by
  obtain ⟨p,hp⟩ := ha
  let a := fun w : Σ n : ℕ, Fin n → Fin d => p w.1 (fun j => Pi.single (w.2 j) 1)
  refine ⟨collectWords a, fun z hz => ?_⟩
  obtain ⟨s,hzs,hs⟩ := exists_between hz
  have he (n : ℕ) (v : Fin d → ℂ) :
      (∑ u : Fin n → Fin d, a ⟨n,u⟩ * ∏ j, v (u j)) = p n (fun _ => v) :=
    (wordExpansion (p n) v).symm
  have hpos := (norm_nonneg z).trans_lt hzs
  have hsum := collectWords_summable a hpos (W := W)
    (fun n v hv => by rw [he]; exact radial_cauchy hp hd hb hpos hs v hv n) z hzs
  exact homogeneousSum a z hsum ((radial_hasSum hp hd z hz).congr_fun (fun n => he n z))

theorem holoMultiDeriv_circle (v : Fin d → Fin d → ℂ) (x : Fin d → ℂ)
    {f : (Fin d → ℂ) → ℂ} (hf : AnalyticAt ℂ f x)
    (hr : 0 < r) (hrR : r < R)
    (hd : DifferentiableOn ℂ (fun z : Fin d → ℂ => f (x + ∑ j, z j • v j)) (Metric.ball 0 R))
    (hb : ∀ z ∈ Metric.ball (0 : Fin d → ℂ) R, ‖f (x + ∑ j, z j • v j)‖ ≤ W)
    (a : (Fin d → ℕ) → ℂ)
    (ha : ∀ w : Fin d → ℂ, (∀ i, ‖w i‖ = 1) →
      HasSum (fun k => a k * (r : ℂ) ^ (∑ i, k i) * ∏ i, w i ^ k i)
        (f (x + ∑ j, ((r : ℂ) * w j) • v j)))
    (m : Fin d → ℕ) :
    holoMultiDeriv v m f x / (∏ i, ((m i).factorial : ℂ)) = a m := by
  let L : (Fin d → ℂ) →ₗ[ℂ] (Fin d → ℂ) :=
    { toFun := fun z => ∑ j, z j • v j
      map_add' := by intros; simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := by intros; simp only [Pi.smul_apply, RingHom.id_apply, Finset.smul_sum, smul_smul, smul_eq_mul] }
  have ha' : AnalyticAt ℂ (fun z : Fin d → ℂ => x + ∑ j, z j • v j) 0 :=
    analyticAt_const.add (L.toContinuousLinearMap.analyticAt _)
  have hf' : AnalyticAt ℂ f (x + ∑ j, (0 : Fin d → ℂ) j • v j) := by simpa using hf
  obtain ⟨b,hs⟩ := boundedMultiExpansion (hf'.comp (f := fun z : Fin d → ℂ => x + ∑ j, z j • v j) ha') hd hb
  have he := series_unique hr a b (fun w => f (x + ∑ j, ((r : ℂ) * w j) • v j)) ha
    (fun w hw => by
      have hle : ‖fun i => (r : ℂ) * w i‖ ≤ r := by
        apply (pi_norm_le_iff_of_nonneg hr.le).mpr
        intro i
        simp [hw, abs_of_pos hr]
      refine (hs _ (hle.trans_lt hrR)).congr_fun ?_
      intro k
      simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc])
  rw [he m]
  refine (div_eq_iff (Finset.prod_ne_zero_iff.mpr (fun i _ => ?_))).mpr ?_
  · exact_mod_cast (Nat.factorial_pos (m i)).ne'
  apply holoMultiDeriv_eq_coeff b v x hf
  filter_upwards [Metric.ball_mem_nhds (0 : Fin d → ℂ) (hr.trans hrR)] with z hz
  exact hs z (by simpa using hz)

theorem generator_circle {F σ : Type} [Field F] (ψ : F →+* ℂ) (q : MvPolynomial σ F)
    (g : (Fin d → ℂ) → σ → ℂ) (v : Fin d → Fin d → ℂ)
    {S : Set (Fin d → ℝ)} {η ρ : ℝ} (hg : generatorBalls g S η ρ W)
    (x : Fin d → ℝ) (hx : η < Metric.infDist x Sᶜ) (hW : 1 ≤ W)
    (hr : 0 < r) (hrR : r < R)
    (hv : ∀ z : Fin d → ℂ, ‖z‖ < R → ‖∑ j, z j • v j‖ ≤ ρ)
    (a : (Fin d → ℕ) → ℂ)
    (ha : ∀ w : Fin d → ℂ, (∀ i, ‖w i‖ = 1) →
      HasSum (fun k => a k * (r : ℂ) ^ (∑ i, k i) * ∏ i, w i ^ k i)
        (conjugatePolynomial ψ q g ((fun i => (x i : ℂ)) + ∑ j, ((r : ℂ) * w j) • v j)))
    (m : Fin d → ℕ) :
    holoMultiDeriv v m (conjugatePolynomial ψ q g) (fun i => (x i : ℂ)) /
      (∏ i, ((m i).factorial : ℂ)) = a m := by
  obtain ⟨han,hb⟩ := polyBall ψ q g le_rfl hW (hg x hx).1 (hg x hx).2
  have hρ := hv 0 (by simpa using hr.trans hrR)
  simp only [Pi.zero_apply, zero_smul, Finset.sum_const_zero, norm_zero] at hρ
  let p := fun i => (x i : ℂ)
  have hm (z : Fin d → ℂ) (hz : z ∈ Metric.ball (0 : Fin d → ℂ) R) :
      p + ∑ j, z j • v j ∈ Metric.closedBall p ρ := by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    exact hv z (by simpa using hz)
  refine holoMultiDeriv_circle v p (han _ (Metric.mem_closedBall_self hρ)) hr hrR ?_
    (fun z hz => hb _ (hm z hz)) a ha m
  intro z hz
  have hd : DifferentiableAt ℂ (fun y : Fin d → ℂ => p + ∑ j, y j • v j) z := by fun_prop
  exact ((han _ (hm z hz)).differentiableAt.comp z hd).differentiableWithinAt

end Q484.Readout



