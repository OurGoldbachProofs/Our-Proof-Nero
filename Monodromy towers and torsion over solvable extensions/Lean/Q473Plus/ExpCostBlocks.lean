import Q473Plus.CostBlocks
import Q473Plus.Exact.WeightUniformBlocks
namespace Q473Plus
open Exact.Words Surface Matrix NormedSpace
variable {p n t : ℕ} [Fact p.Prime] {T : Type*}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]

theorem exp_cost_blocks
    (ι : Matrix (Fin n) (Fin n) ℤ_[p] →+* T) (cont : Continuous ι) (inj : Function.Injective ι)
    (small : ∀ a, ι ((p : ℤ_[p])^2 • a) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    (hn : 0 < n) (ht : 2*n ≤ t)
    {Z : Matrix (Fin n) (Fin n) ℤ_[p]} (hz : Z ∈ weightSL (p : ℤ_[p]) n t)
    (M N : Matrix (Fin n) (Fin n) ℤ_[p]) (hm : ι M = exp (ι Z))
    (he : ι N = exp (ι (-Z.transpose))) :
    Matrix.fromBlocks M 0 0 N - 1 ∈ weightedError p n signedWeight t := by
  letI : CompactSpace (Matrix (Fin n) (Fin n) ℤ_[p]) := inferInstanceAs (CompactSpace (Fin n → Fin n → ℤ_[p]))
  have deep := weight_deep ht hz
  have deep' : ∃ a, -Z.transpose = (p : ℤ_[p])^2 • a := by
    obtain ⟨a,e⟩ := deep
    exact ⟨-a.transpose,by rw [e,Matrix.transpose_smul,smul_neg]⟩
  have ball (x) (hx : ∃ a, x = (p : ℤ_[p])^2 • a) :
      ι x ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    obtain ⟨a,rfl⟩ := hx
    exact small a
  obtain ⟨X,hX⟩ := integral_exp_factor ι cont Z deep (ball _ deep)
  obtain ⟨Y,hY⟩ := integral_exp_factor ι cont _ deep' (ball _ deep')
  rw [inj (hm.trans hX),inj (he.trans hY)]
  convert cost_blocks hn (cost_product hz X Y) using 1
  ext (i|i) (j|j) <;> simp [Matrix.one_apply]
end Q473Plus
