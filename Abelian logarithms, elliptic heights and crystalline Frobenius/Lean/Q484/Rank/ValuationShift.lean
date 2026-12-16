import Q484.Rank.BranchShift
import Q484.Mixed.PowerDisk

namespace Q484.Rank
open CategoryTheory Q484.Geometry Q484.Mixed MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section

variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
  {d n t : ℕ} {A B : AbelianVariety K}

def IsPrimeValue (p : ℕ) (x : L) (v : ℚ) : Prop :=
  ∃ (e : ℕ) (m : ℤ), 0 < e ∧ ‖x‖ ^ e = ‖(p : L)‖ ^ m ∧ v = (m : ℚ) / e

theorem valuation_shift (p : ℕ) [hp : Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (u : Kˣ) (hu : (u : K) = p)
    (f : Kˣ →* Multiplicative L) (hnf : NormalizedLog p (algebraMap K L) f)
    (g : Kˣ →* Multiplicative L) (b : K) (hb : (g u).toAdd = algebraMap K L b)
    (hg : ∃ ε : ℝ, 0 < ε ∧ ∀ x : Kˣ, ‖algebraMap K L (x : K) - 1‖ < ε → g x = f x)
    (x : Kˣ) :
    ∃ v : ℚ, IsPrimeValue p (algebraMap K L (x : K)) v ∧
      (g x).toAdd = (f x).toAdd + algebraMap K L ((v : K) * b) := by
  letI : IsUltrametricDist L := (local_norm p L).1
  obtain ⟨ε, he, hs⟩ := hg
  obtain ⟨n, hn, m, hm⟩ := powerDisk ℚ_[p] hp.out
    (local_norm p L).2.2.1 (algebraMap K L) x (min ε 1) (lt_min he zero_lt_one)
  obtain ⟨hε, h1⟩ := lt_min_iff.mp hm
  have heq := hs (x ^ n / u ^ m) (by
    simpa only [Units.val_div_eq_div_val, Units.val_pow_eq_pow_val,
      Units.val_zpow_eq_zpow_val, hu, map_div₀, map_pow, map_zpow₀, map_natCast] using hε)
  rw [map_div, map_div, map_pow, map_pow, map_zpow, map_zpow, hnf.kill u hu,
    _root_.one_zpow, div_one] at heq
  refine ⟨(m : ℚ) / n, ⟨n, m, hn, ?_, rfl⟩, ?_⟩
  · have hnorm : ‖algebraMap K L (x : K) ^ n / (p : L) ^ m‖ = 1 := by
      let z := algebraMap K L (x : K) ^ n / (p : L) ^ m
      change ‖z - 1‖ < 1 at h1
      change ‖z‖ = 1
      apply le_antisymm
      · have h := IsUltrametricDist.norm_add_le_max (z - 1) (1 : L)
        rw [sub_add_cancel, norm_one, max_eq_right h1.le] at h
        exact h
      · by_contra! hz
        have h := IsUltrametricDist.norm_add_le_max (1 - z) z
        rw [sub_add_cancel, norm_one, norm_sub_rev] at h
        exact (not_lt_of_ge h) (max_lt h1 hz)
    rw [norm_div, norm_pow, norm_zpow] at hnorm
    have hpL : (p : L) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    rw [div_eq_iff (zpow_ne_zero _ (norm_ne_zero_iff.mpr hpL)), one_mul] at hnorm
    exact hnorm
  · have ht : n • (g x).toAdd - m • (g u).toAdd = n • (f x).toAdd :=
      congrArg Multiplicative.toAdd heq
    rw [hb, nsmul_eq_mul, zsmul_eq_mul, nsmul_eq_mul] at ht
    have hnL : (n : L) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    rw [map_mul, map_ratCast, Rat.cast_div, Rat.cast_intCast, Rat.cast_natCast]
    apply mul_left_cancel₀ hnL
    rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hnL]
    exact sub_eq_iff_eq_add.mp ht

theorem joint_toric_rank_branch (main : allPlacesMixedLogarithm)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (E : VectorExtension B) (G : VectorExtension A) (hE : E.universal)
    (j : E.total ⟶ G.total) [IsMonHom j]
    (C : E.parameters (Fin d)) (hc : E.goodParameters C)
    (D : G.parameters (Fin n)) (hg : G.goodParameters D)
    (log : G.points →+ (Fin n → L)) (hl : G.normalizedLog p D log)
    (R : G.points) (Q : E.points) (hy : B.cyclicDense (E.project (fieldSource K) Q))
    (a : ℕ) (ha : 0 < a) (c : Fin n → K)
    (hv : log (a • R - E.pointMap G j Q) = algebraMap K L ∘ c)
    (u : Kˣ) (hu : (u : K) = p) (α : Fin t → Kˣ)
    (f : Kˣ →* Multiplicative L) (hnf : NormalizedLog p (algebraMap K L) f)
    (g : Kˣ →* Multiplicative L) (b : K) (hb : (g u).toAdd = algebraMap K L b)
    (hnear : ∃ ε : ℝ, 0 < ε ∧ ∀ x : Kˣ, ‖algebraMap K L (x : K) - 1‖ < ε → g x = f x) :
    ∃ v : Fin t → ℚ, (∀ i, IsPrimeValue p (algebraMap K L (α i : K)) (v i)) ∧
    let δ := Sum.elim (0 : Fin n → K) (fun i => (v i : K) * b)
    let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
    let y := Sum.elim (log R) (fun i => (g (α i)).toAdd)
    RingHom.ker (aeval y : MvPolynomial (Fin n ⊕ Fin t) K →ₐ[K] L) =
      Ideal.comap (branchShift δ).toAlgHom
        (Ideal.span (rename Sum.inl '' (affineEquation (fun i => (a : K)⁻¹ * c i) ''
          {v | v ᵥ* M = 0}) ∪ rename Sum.inr '' ((fun v : Fin t → ℤ =>
            affineEquation (0 : Fin t → K) (fun i => (v i : K))) ''
              {v | ∃ (r : ℕ) (m : ℤ), 0 < r ∧ (∏ i, α i ^ v i) ^ r = u ^ m}))) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
      ↑(M.rank + toricRank f α) := by
  choose v hvp hlog using fun i => valuation_shift p u hu f hnf g b hb hnear (α i)
  refine ⟨v, hvp, ?_⟩
  intro δ M y
  have he : y = fun i => Sum.elim (log R) (fun j => (f (α j)).toAdd) i +
      algebraMap K L (δ i) := by
    funext i
    cases i with
    | inl i => simp [y, δ]
    | inr i => exact hlog i
  rw [he]
  exact joint_toric_rank_shift main p hd E G hE j C hc D hg log hl R Q hy a ha c hv u hu α f hnf δ

end
end Q484.Rank
