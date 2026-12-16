import Mathlib

open Filter Topology

namespace Q484.Geometry

variable {S T G : Type*} [NormedAddCommGroup S] [NormedAddCommGroup T] [AddCommGroup G]

theorem complexLocalAdd (e : T →+ G) (k : S →+ G) (f : S → T)
    (hf : ContinuousAt f 0) (hf0 : f 0 = 0)
    {U : Set T} (hU : U ∈ 𝓝 0) (hi : Set.InjOn e U)
    (he : ∀ᶠ x in 𝓝 0, e (f x) = k x) :
    ∀ᶠ z : S × S in 𝓝 0, f (z.1 + z.2) = f z.1 + f z.2 := by
  have h₁ : Tendsto Prod.fst (𝓝 (0 : S × S)) (𝓝 (0 : S)) := continuous_fst.tendsto _
  have h₂ : Tendsto Prod.snd (𝓝 (0 : S × S)) (𝓝 (0 : S)) := continuous_snd.tendsto _
  have hs : Tendsto (fun z : S × S => z.1 + z.2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_add] using h₁.add h₂
  have ht : Tendsto f (𝓝 0) (𝓝 0) := hf0 ▸ hf.tendsto
  have ha : Tendsto (fun z : S × S => f z.1 + f z.2) (𝓝 0) (𝓝 0) := by
    simpa only [zero_add, Function.comp_def] using (ht.comp h₁).add (ht.comp h₂)
  filter_upwards [(ht.comp hs) hU, ha hU, hs.eventually he, h₁.eventually he,
    h₂.eventually he] with z hz hw hh hx hy
  apply hi hz hw
  change e (f (z.1 + z.2)) = e (f z.1 + f z.2)
  rw [hh, map_add, map_add, hx, hy]

variable [NormedSpace ℂ S] [NormedSpace ℂ T]

theorem complexGlobalLift (e : T →+ G) (k : S →+ G) (u : S →ₗ[ℂ] T)
    (he : ∀ᶠ x in 𝓝 0, e (u x) = k x) (x : S) : e (u x) = k x := by
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp he
  obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ / r)
  have hp : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg (norm_nonneg _) hr.le) hn
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  let y := (n : ℂ)⁻¹ • x
  have hy : y ∈ Metric.ball (0 : S) r := by
    rw [Metric.mem_ball, dist_zero_right]
    unfold y
    rw [norm_smul, norm_inv, Complex.norm_natCast, inv_mul_lt_iff₀ hp]
    exact (div_lt_iff₀ hr).mp hn
  have hxy : n • y = x := by
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    exact smul_inv_smul₀ hn' x
  have h : e (u y) = k y := hb hy
  rw [← hxy, map_nsmul, map_nsmul, map_nsmul, h]

end Q484.Geometry
