import Mathlib

namespace Q484.Local
open Filter Topology

variable {K ι : Type*} [NontriviallyNormedField K] [Fintype ι]

lemma parameterQuadraticZero (u : ι → K) (c : ι → ι → ι → K)
    (he : ∀ i, u i = ∑ j, ∑ k, c i j k * u j * u k)
    (hs : (Fintype.card ι : ℝ) * (Fintype.card ι * ‖c‖) * ‖u‖ < 1) :
    u = 0 := by
  by_contra hn
  have hp : 0 < ‖u‖ := norm_pos_iff.mpr hn
  have h : ‖u‖ ≤ (Fintype.card ι : ℝ) * (Fintype.card ι * ‖c‖) * ‖u‖ * ‖u‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    rw [he i]
    calc
      _ ≤ ∑ _j : ι, ∑ _k : ι, ‖c‖ * ‖u‖ * ‖u‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ => ?_)
        rw [norm_mul, norm_mul]
        have hc := (norm_le_pi_norm (c i j) k).trans
          ((norm_le_pi_norm (c i) j).trans (norm_le_pi_norm c i))
        exact mul_le_mul (mul_le_mul hc (norm_le_pi_norm u j) (by positivity)
          (by positivity)) (norm_le_pi_norm u k) (by positivity) (by positivity)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  exact (not_lt_of_ge h) (by simpa only [one_mul] using mul_lt_mul_of_pos_right hs hp)

variable {R κ T : Type*} [CommRing R] [Algebra K R]

/-- A finite presentation of the cotangent-space relations with local
denominators gives separation along any family approaching the base point. -/
theorem parameterSeparation (g : ι → R) (p : κ → R) (e : R →ₐ[K] K)
    (gen : Algebra.adjoin K (Set.range g) = ⊤)
    (relations : ∀ i, ∃ d : R, e d ≠ 0 ∧ ∃ c : ι → ι → R,
      ∀ x : R →ₐ[K] K, (∀ j, x (p j) = e (p j)) →
        x d * (x (g i) - e (g i)) =
          ∑ j, ∑ k, x (c j k) * (x (g j) - e (g j)) * (x (g k) - e (g k)))
    {l : Filter T} (x : T → R →ₐ[K] K)
    (hx : ∀ f, Tendsto (fun t => x t f) l (𝓝 (e f))) :
    ∀ᶠ t in l, (∀ j, x t (p j) = e (p j)) → x t = e := by
  choose d hd c hc using relations
  let u : T → ι → K := fun t i => x t (g i) - e (g i)
  let b : (R →ₐ[K] K) → ι → ι → ι → K :=
    fun y i j k => (y (d i))⁻¹ * y (c i j k)
  have hu : Tendsto u l (𝓝 0) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa [u] using (hx (g i)).sub_const (e (g i))
  have hb : Tendsto (fun t => b (x t)) l (𝓝 (b e)) := by
    refine tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j =>
      tendsto_pi_nhds.mpr fun k => ?_
    exact ((hx (d i)).inv₀ (hd i)).mul (hx (c i j k))
  have hsmall : ∀ᶠ t in l,
      (Fintype.card ι : ℝ) * (Fintype.card ι * ‖b (x t)‖) * ‖u t‖ < 1 := by
    have h := ((hb.norm.const_mul (Fintype.card ι : ℝ)).const_mul
      (Fintype.card ι : ℝ)).mul hu.norm
    exact h.eventually (gt_mem_nhds (by simp))
  have hden : ∀ᶠ t in l, ∀ i, x t (d i) ≠ 0 :=
    eventually_all.mpr fun i => (hx (d i)).eventually (eventually_ne_nhds (hd i))
  filter_upwards [hsmall, hden] with t ht hdt
  intro he
  have hz : u t = 0 := by
    apply parameterQuadraticZero (u t) (b (x t)) _ ht
    intro i
    have h := congrArg (fun z => (x t (d i))⁻¹ * z) (hc i (x t) he)
    simpa only [u, b, inv_mul_cancel_left₀ (hdt i), Finset.mul_sum, mul_assoc] using h
  apply AlgHom.ext_of_adjoin_eq_top gen
  rintro _ ⟨i, rfl⟩
  exact sub_eq_zero.mp (congrFun hz i)

end Q484.Local
