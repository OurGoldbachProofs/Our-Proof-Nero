import Q484.Spectral.SweepProbeCells

namespace Q484.Spectral
open Real Finset
open scoped Classical
noncomputable section
variable {C I S : Type} [Fintype C] [Fintype I] [Fintype S]
    [Nonempty C] [Nonempty I] {l u : ℝ}

theorem sweepProbeRestore (p : ↥(sweepProfiles C I l u)) (P : C → OrdinarySystem S)
    (D : S → Type) [∀ i, Fintype (D i)] (V : C → I → Fin 3 → (∀ i, D i) → ℂ)
    (a δ H aug : C → ℝ) (R r : ℕ) (M A L W : ℝ)
    (hC : Fintype.card C = R^r) (hI : Fintype.card I = R^3)
    (hR : 0 < R) (hM : 0 ≤ M) (ha : M ≤ A) (hL : 0 ≤ L)
    (hd : ∀ c, 0 ≤ δ c) (hδ : ∀ c, δ c = W - H c)
    (scale : ∀ c, a c ∈ Set.Icc (0:ℝ) (L + δ c))
    (single : ∀ c i j, V c i j ≠ 0 →
      a c * (log ((P c).value D (V c i j)) / log 2) ≤
        if j = 0 then M + δ c else A + δ c)
    (restore : ∀ c, aug c ≤ sweepCellValue p P D V a c + 3 * (Fintype.card I : ℝ) * H c) :
    let v := (∑ c, sweepFraction p.val c) / Fintype.card C
    v ∈ Set.Icc (0:ℝ) 1 ∧ v ≤ l+u ∧
    ∑ c, aug c / R ≤ (R : ℝ)^(r+2) * (M + (l+u)*(A-M) + L*patternEntropy v + 3*W) := by
  intro v
  obtain ⟨hv, hu, hs⟩ := sweepProbeCells p P D V a δ R r M A L
    hC hI hR hM ha hL hd scale single
  refine ⟨hv, hu, ?_⟩
  rw [← Finset.sum_div, div_le_iff₀ (by positivity : (0 : ℝ) < R)]
  have h := Finset.sum_le_sum (s := (univ : Finset C)) (fun c _ => restore c)
  rw [Finset.sum_add_distrib] at h
  refine h.trans ((add_le_add hs (le_refl (∑ c, 3 * (Fintype.card I : ℝ) * H c))).trans (le_of_eq ?_))
  rw [add_assoc, ← Finset.sum_add_distrib]
  have hc : (∑ c : C, (3 * (Fintype.card I : ℝ) * δ c + 3 * (Fintype.card I : ℝ) * H c)) =
      (R : ℝ)^r * (3 * (R : ℝ)^3 * W) := by
    simp_rw [← mul_add, hδ, sub_add_cancel]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hC, hI, Nat.cast_pow, Nat.cast_pow]
  rw [hc, pow_add (R : ℝ) r 3, pow_add (R : ℝ) r 2]
  ring

end
end Q484.Spectral
