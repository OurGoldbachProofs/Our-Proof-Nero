import Q484.Smooth.StationDen
import Q484.Tensor.WaveAssembly

namespace Q484.Tensor
open Q484.Smooth Q484.Criterion MvPolynomial NumberField

theorem waveDen {F I V : Type} [Field F] [NumberField F] {n : ℕ}
    (D E : Ideal (𝓞 F)) (y : ℝ) (u : Fin n × Bool → ℕ → ℤ)
    (w : Fin n × Bool → ℕ → F) (c : Fin n × Bool → Matrix I I F)
    (op : Fin n × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (hw : ∀ t k, IdealClears D (w t k)) (hc : ∀ t i j, IdealClears (D^2) (c t i j))
    (x : V → F) (he : ∀ t k, k ∈ waveIndices y → ∀ i j,
      IdealClears E (eval x (op t (u t k) i j))) :
    D^2 * E ≤ D ∧ ∀ t i j, IdealClears (D^2 * E)
      (eval x ((((∑ k ∈ waveIndices y, (C (w t k) : MvPolynomial V F) • op t (u t k)) +
        (c t).map C) : Matrix I I (MvPolynomial V F)) i j)) := by
  refine ⟨Ideal.mul_le_left.trans (by rw [pow_two]; exact Ideal.mul_le_left), ?_⟩
  intro t i j
  have h := stationDen (waveIndices y) (w t) (fun k => (op t (u t k)).map (eval x))
    (c t) (fun k _ => hw t k) (he t) (hc t) i j
  simpa only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, map_add, map_sum, map_mul, eval_C] using h

theorem waveNodeDen {F V : Type} [Field F] [NumberField F] [Fintype V]
    (D : Ideal (𝓞 F)) (q : MvPolynomial V F) (x : V → ℕ)
    (hq : ∀ d, IdealClears D (q.coeff d)) :
    IdealClears D (eval (fun i => (x i : F)) q) := by
  simp only [MvPolynomial.eval_eq']
  refine IdealClears.sum (fun d _ => ?_)
  intro a ha
  obtain ⟨b,hb⟩ := hq d a ha
  refine ⟨b * ∏ i, (x i : 𝓞 F) ^ d i, ?_⟩
  rw [← mul_assoc, hb, map_mul, map_prod]
  simp only [map_pow, map_natCast]

theorem waveGridDen {F I V : Type} [Field F] [NumberField F] [Fintype V] {n L : ℕ}
    (D E : Ideal (𝓞 F)) (y : ℝ) (u : Fin n × Bool → ℕ → ℤ)
    (w : Fin n × Bool → ℕ → F) (c : Fin n × Bool → Matrix I I F)
    (op : Fin n × Bool → ℤ → Matrix I I (MvPolynomial V F))
    (hw : ∀ t k, IdealClears D (w t k)) (hc : ∀ t i j, IdealClears (D^2) (c t i j))
    (he : ∀ t k, k ∈ waveIndices y → ∀ i j d, IdealClears E ((op t (u t k) i j).coeff d)) :
    D^2 * E ≤ D ∧ ∀ k : V → Fin L, ∀ t i j, IdealClears (D^2 * E)
      (eval (fun i => ((k i).val : F)) ((((∑ l ∈ waveIndices y,
        (C (w t l) : MvPolynomial V F) • op t (u t l)) +
        (c t).map C) : Matrix I I (MvPolynomial V F)) i j)) := by
  refine ⟨Ideal.mul_le_left.trans (by rw [pow_two]; exact Ideal.mul_le_left), ?_⟩
  intro k
  exact (waveDen D E y u w c op hw hc (fun i => ((k i).val : F))
    (fun t l hl i j => waveNodeDen E _ (fun i => (k i).val) (he t l hl i j))).2

end Q484.Tensor

