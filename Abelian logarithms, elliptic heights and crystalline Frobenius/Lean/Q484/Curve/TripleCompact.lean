import Q484.Curve.EllipticProjective

namespace Q484.Curve
open WeierstrassCurve WeierstrassCurve.Projective

variable {F : Type*} [NormedField F] (W : WeierstrassCurve.Projective F)

def normalizedTriples : Set (ellipticTriple W) :=
  {P | (∀ i, ‖P.val i‖ ≤ 1) ∧ ∃ i, ‖P.val i‖ = 1}

theorem normalizedTriples_compact [ProperSpace F] : IsCompact (normalizedTriples W) := by
  rw [Topology.IsEmbedding.subtypeVal.isCompact_iff]
  have he : Subtype.val '' normalizedTriples W =
      Metric.sphere (0 : Fin 3 → F) 1 ∩ {P | W.Equation P} := by
    ext P
    constructor
    · rintro ⟨Q, ⟨hb, i, hi⟩, rfl⟩
      refine ⟨?_, Q.property.2⟩
      rw [Metric.mem_sphere, dist_zero_right]
      exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr hb)
        (hi ▸ norm_le_pi_norm Q.val i : 1 ≤ ‖Q.val‖)
    · rintro ⟨hs, heq⟩
      rw [Metric.mem_sphere, dist_zero_right] at hs
      have hn : P ≠ 0 := by intro h; simp [h] at hs
      refine ⟨⟨P, hn, heq⟩, ⟨(pi_norm_le_iff_of_nonneg zero_le_one).mp hs.le, ?_⟩, rfl⟩
      obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖P j‖)
        Finset.univ_nonempty
      have hmax : ‖P‖ ≤ ‖P i‖ :=
        (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => hi j (Finset.mem_univ j))
      exact ⟨i, (le_antisymm (norm_le_pi_norm P i) hmax).trans hs⟩
  rw [he]
  apply (isCompact_sphere _ _).inter_right
  simp only [WeierstrassCurve.Projective.equation_iff]
  exact isClosed_eq (by fun_prop) continuous_const

variable [W.IsElliptic] [DecidableEq F]

theorem normalizedTriples_surjOn :
    Set.SurjOn (tripleToAffine W) (normalizedTriples W) Set.univ := by
  intro p _
  obtain ⟨P, rfl⟩ := tripleToAffine_surjective W p
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => ‖P.val j‖)
    Finset.univ_nonempty
  have hn : P.val i ≠ 0 := by
    intro h
    apply P.property.1
    funext j
    have hle := hi j (Finset.mem_univ j)
    simpa [h] using hle
  let u := Units.mk0 (P.val i)⁻¹ (inv_ne_zero hn)
  let Q : ellipticTriple W := ⟨(P.val i)⁻¹ • P.val,
    smul_ne_zero (inv_ne_zero hn) P.property.1,
    (equation_smul P.val u.isUnit).mpr P.property.2⟩
  refine ⟨Q, ⟨?_, i, ?_⟩, (tripleToAffine_eq_iff W Q P).mpr ⟨u, rfl⟩⟩
  · intro j
    change ‖(P.val i)⁻¹ * P.val j‖ ≤ 1
    rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.mpr hn), mul_one]
    exact hi j (Finset.mem_univ j)
  · change ‖(P.val i)⁻¹ * P.val i‖ = 1
    rw [inv_mul_cancel₀ hn, norm_one]

end Q484.Curve
