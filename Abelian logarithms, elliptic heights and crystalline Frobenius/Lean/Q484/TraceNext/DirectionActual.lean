import Q484.TraceNext.DirectionBudget
import Q484.ExtensionsFull.RationalNode

namespace Q484.TraceNext
open Q484.Compression Q484.Readout Q484.MovingCompare Q484.ExtensionsFull
open Q484.Upper Q484.Stopping Q484.Scales Q484.Criterion Q484.Tensor Filter
open scoped Classical

set_option maxHeartbeats 3000000 in
theorem directionActual {m D : ℕ → ℕ} (scale : PaperScale m D) (k l : ℕ)
    {η : ℝ} (hη : 0 < η) :
    ∀ᶠ r in atTop, let ι := Fin k → Fin l
    ∀ {N : ℕ} [NeZero N] {W : Submodule ℚ (ι → ℚ)}
      (S : AddSubgroup (ι → ZMod N)) (enum : Fin (l^k) ≃ ι)
      (x : EuclideanSpace ℂ ι) (δ : ℝ),
      N = m r ^ k → S.index = m r → satisfies S (D r) η W →
      Metric.infDist x (complexSpace W : Set (EuclideanSpace ℂ ι)) ≤ δ →
      (∀ i, ‖x i‖ + δ ≤ (2 : ℝ)^(m r)) →
      ∃ (w : ℕ) (A : Matrix ι (Fin w) ℤ) (B : Matrix (Fin w) ι ℤ),
      0 < w ∧ w ≤ l^k ∧ B * A = 1 ∧
      Function.LeftInverse (ColumnMap N B) (ColumnMap N A) ∧
      let t := 2 * exponent l k * k
      let d := (S ⊔ (ColumnMap N A).range).index
      let X := fun j i => A (enum i) j
      (D r:ℝ)^(η+t*(w:ℝ)) * (∏ j, ‖X j‖) ≤ (d:ℝ) ∧
      ∀ a : Fin w,
      let q := sideMultiplier (fun j => ‖X j‖) (D r) t η
      (∀ i, 0 < q i) ∧
      (∃ v : Fin w → ℂ,
        (∀ y ∈ gridFrequencySet N d q a, ∀ z ∈ gridFrequencySet N d q a,
          y ≠ z → (2 : ℝ)^(-(m r : ℝ)^4) ≤ ‖tangentPairing v y - tangentPairing v z‖) ∧
        (∀ y ∈ gridFrequencySet N d q a, ‖tangentPairing v y‖ ≤ (2 : ℝ)^((m r)^4)) ∧
        ‖x - WithLp.toLp 2 (fun i => ∑ j, (A i j : ℂ)*v j)‖ ≤
          δ + Real.sqrt (Fintype.card ι) * (2 : ℝ)^(-2*(m r : ℝ)^3)) ∧
      let ε := (2 : ℝ)^(-(m r : ℝ)^4)
      ∃ (u : Fin w → ℂ) (M : ℕ),
        (∀ i, (if i = a then tileRows d (∏ j, q j) else 1) * (N * q i) ≤ M) ∧
        (∀ y ∈ gridFrequencySet N d q a,
          ‖tangentPairing u y‖ + ((gridFrequencySet N d q a).card : ℝ)^2 *
            (3*ε) * (2 * (M : ℝ) + 1)^Fintype.card (Fin w) * ∑ i, ‖(y i : ℂ)‖ ≤
            (2:ℝ)^((m r)^4)) ∧
        ∀ i, ‖x i - ∑ j, (A i j : ℂ)*u j‖ +
          ((gridFrequencySet N d q a).card : ℝ)^2 * (3*ε) *
            (2*(M : ℝ)+1)^Fintype.card (Fin w) * ∑ j, ‖(A i j : ℂ)‖ ≤
              δ + (2 : ℝ)^(-2*(m r : ℝ)^3) := by
  filter_upwards [directionBudget scale k (l^k) hη] with r h
  intro ι N _ W S enum x δ hN hi hs hdist hx
  obtain ⟨w,hw,v,hprod⟩ := hs
  obtain ⟨A,B,hA,hBA,span⟩ := columnSplit W v
  have width := lattice_width v
  refine ⟨w,A,B,hw,width,hBA,columnMap_split N A B hBA,?_⟩
  intro t d X
  have hn (i : Fin w) : ‖X i‖ ≤ ‖(v i).val‖ := by
    apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
    intro y
    change ‖A (enum y) i‖ ≤ _
    rw [hA]
    exact norm_le_pi_norm (v i).val (enum y)
  have budget : (D r:ℝ)^(η+t*(w:ℝ)) * (∏ j, ‖X j‖) ≤ (d:ℝ) := by
    unfold d
    rw [columnMap_range N A _ span]
    exact (mul_le_mul_of_nonneg_left
      (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _) (fun i _ => hn i))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)).trans hprod
  exact ⟨budget, fun a => h v S A enum x δ t a hN width hi
    (by unfold t exponent; positivity) hA hdist hx budget⟩

end Q484.TraceNext
