import Q484.Criterion.EnlargedMember
import Q484.Criterion.TowerGain
import Q484.Tensor.ResiduePower

namespace Q484.Quant
open NumberField Module IsDedekindDomain Q484.Criterion Q484.Readout

variable {B F : Type} [Field B] [Field F] [NumberField B] [NumberField F] [Algebra B F]

theorem station_gain (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 B)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (hp : place ≠ ⊥) (s : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ s, v.IsMaximal)
    (ht : s = primesOverFinset place (𝓞 F)) (n : ℕ) :
    (∑ v ∈ s, ((place.ramificationIdx' v * n : ℕ) : ℝ) *
      Real.logb 2 (Ideal.absNorm v : ℝ)) / (finrank ℚ F : ℝ) =
      (n : ℝ) * Real.logb 2 (Ideal.absNorm place : ℝ) / (finrank ℚ B : ℝ) := by
  have hn (v : Ideal (𝓞 F)) (hv : v ∈ s) :
      Ideal.absNorm v = Ideal.absNorm place ^ place.inertiaDeg' v := by
    haveI := hs v hv
    haveI : v.LiesOver place := ((mem_primesOverFinset_iff hp (𝓞 F)).mp (ht ▸ hv)).2
    haveI : v.LiesOver (Ideal.span {(p : ℤ)}) :=
      Ideal.LiesOver.trans v place (Ideal.span {(p : ℤ)})
    rw [Q484.Tensor.residue_absNorm (p := p) v, Q484.Tensor.residue_absNorm (p := p) place,
      Ideal.inertiaDeg'_algebra_tower (Ideal.span {(p : ℤ)}) place v, pow_mul]
  have he : (∑ v ∈ s, place.ramificationIdx' v * place.inertiaDeg' v) = finrank B F := by
    rw [ht]
    exact Ideal.sum_ramification_inertia (𝓞 F) B F hp
  have hsum : (∑ v ∈ s, ((place.ramificationIdx' v * n : ℕ) : ℝ) *
      Real.logb 2 (Ideal.absNorm v : ℝ)) =
      (finrank B F : ℝ) * ((n : ℝ) * Real.logb 2 (Ideal.absNorm place : ℝ)) := by
    rw [← he, Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro v hv
    rw [hn v hv, Nat.cast_pow, Real.logb_pow]
    push_cast
    ring
  rw [hsum, ← finrank_mul_finrank ℚ B F, Nat.cast_mul, mul_comm (finrank ℚ B : ℝ)]
  exact mul_div_mul_left _ _ (by exact_mod_cast (finrank_pos : 0 < finrank B F).ne')

theorem station_disc_cost (p : ℕ) [Fact p.Prime] [(Ideal.span {(p : ℤ)}).IsMaximal]
    (place : Ideal (𝓞 B)) [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (hp : place ≠ ⊥) (s : Finset (Ideal (𝓞 F))) (hs : ∀ v ∈ s, v.IsMaximal)
    (ht : s = primesOverFinset place (𝓞 F)) (hn : ∀ v ∈ s, v ≠ ⊥) (q n : ℕ) :
    discCost (enlargedIdeal q s (fun v => place.ramificationIdx' v * n)) =
      Real.logb 2 (finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (finrank ℚ F : ℝ) + q -
      (n : ℝ) * Real.logb 2 (Ideal.absNorm place : ℝ) / (finrank ℚ B : ℝ) := by
  rw [enlargedIdeal_discCost q s _ hn, station_gain p place hp s hs ht n]

end Q484.Quant
