import Q484.Crystal.Distinguished

namespace Q484.Crystal
open PowerSeries

variable {A F K : Type*} [CommRing A] [IsLocalRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A]
  [Field F] [NormedField K] [Algebra F K] [CompleteSpace K] [IsAlgClosed K]

/-- §7. The nonidentity of the special-fibre map and its fixed origin
give a fixed point defined over a finite extension of F. -/
theorem weierstrass_finite_fixed_point (i : A →+* F)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (hb : ∀ a, ‖algebraMap F K (i a)‖ ≤ 1)
    (hr : ∀ a, IsLocalRing.residue A a = 0 → ‖algebraMap F K (i a)‖ < 1)
    (s : PowerSeries A)
    (hg : (s - X).map (IsLocalRing.residue A) ≠ 0)
    (hzero : coeff 0 ((s - X).map (IsLocalRing.residue A)) = 0) :
    ∃ z : K, ‖z‖ < 1 ∧ HasSum (fun n : ℕ => algebraMap F K (i (s.coeff n)) * z ^ n) z ∧
      IsAlgebraic F z ∧ FiniteDimensional F (IntermediateField.adjoin F ({z} : Set K)) := by
  obtain ⟨p, u, H⟩ := PowerSeries.exists_isWeierstrassFactorization hg
  let j := (algebraMap F K).comp i
  have hj : ∀ a, ‖j a‖ ≤ 1 := hb
  have hu : ‖coeff 0 (u.map j)‖ = 1 := by
    rw [coeff_map, coeff_zero_eq_constantCoeff]
    obtain ⟨b, he⟩ := isUnit_iff_constantCoeff.mp H.isUnit
    rw [← he]
    refine le_antisymm (hj _) ?_
    calc
      1 = ‖j (b : A)‖ * ‖j (↑b⁻¹ : A)‖ := by rw [← norm_mul, ← map_mul]; simp
      _ ≤ _ := mul_le_of_le_one_right (norm_nonneg _) (hj _)
  have hf : (s.map j) - X = (u.map j) * ((p.map j : Polynomial K) : PowerSeries K) := by
    have he : PowerSeries.map j (p : PowerSeries A) = (p.map j : Polynomial K) := by
      ext n
      rw [coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]
    have hm := congrArg (PowerSeries.map j) H.eq_mul
    rw [map_sub, PowerSeries.map_X, map_mul, he, mul_comm] at hm
    exact hm
  have hd : (p.map j).natDegree = ((s - X).map (IsLocalRing.residue A)).order.toNat := by
    rw [H.isDistinguishedAt.monic.natDegree_map]
    exact H.natDegree_eq_toNat_order_map
  have hn : ((s - X).map (IsLocalRing.residue A)).order.toNat ≠ 0 := by
    intro he
    have hc := coeff_order hg
    rw [he] at hc
    exact hc hzero
  have hl : ∀ n < ((s - X).map (IsLocalRing.residue A)).order.toNat,
      ‖coeff n (s.map j - X)‖ < 1 := by
    intro n ht
    have he := coeff_of_lt_order_toNat n ht
    rw [coeff_map] at he
    rw [← PowerSeries.map_X j, ← map_sub, coeff_map]
    exact hr _ he
  have hbnd : ∀ v : PowerSeries A, ∀ n, ‖coeff n (v.map j)‖ ≤ 1 := by
    intro v n
    rw [coeff_map]
    exact hj _
  obtain ⟨z, hz, _, hsum, ha⟩ := distinguished_finite_lift ultra (p.map i)
    (H.isDistinguishedAt.monic.map i).ne_zero (p.map j)
    (by rw [Polynomial.map_map]) (H.isDistinguishedAt.monic.map j)
    (s.map j) (u.map j) hf (hbnd s) (hbnd u) hu _ hn hd.le hl
  refine ⟨z, hz, hsum.congr_fun ?_, ha⟩
  intro n
  rw [coeff_map]
  rfl

end Q484.Crystal
