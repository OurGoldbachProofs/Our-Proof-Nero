import Q473Plus.WeightDeep
import Q473Plus.IntegralExpFactor
namespace Q473Plus
open NormedSpace Exact.Words
variable {p n : ℕ} [Fact p.Prime] {T : Type*}
    [NormedRing T] [NormedAlgebra ℚ_[p] T] [CompleteSpace T]

theorem exponential_block_factor
    (ι : Matrix (Fin n) (Fin n) ℤ_[p] →+* T) (cont : Continuous ι)
    (inj : Function.Injective ι)
    (small : ∀ a, ι ((p : ℤ_[p])^2 • a) ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius)
    {t : ℕ} (h : 2*n ≤ t)
    {Z : Matrix (Fin n) (Fin n) ℤ_[p]} (hz : Z ∈ weightSL (p : ℤ_[p]) n t)
    (M N : Matrix (Fin n) (Fin n) ℤ_[p]) (hm : ι M = exp (ι Z))
    (hn : ι N = exp (ι (-Z.transpose))) :
    ∃ U : ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) ≃+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])),
      (∀ x, ∃ y, U x - x = p • y) ∧
      (∀ x, (M.mulVec x.1,N.mulVec x.2) - x = blockLie Z (U x)) := by
  letI : CompactSpace (Matrix (Fin n) (Fin n) ℤ_[p]) := inferInstanceAs (CompactSpace (Fin n → Fin n → ℤ_[p]))
  have deep := weight_deep h hz
  have deep' : ∃ a, -Z.transpose = (p : ℤ_[p])^2 • a := by
    obtain ⟨a,e⟩ := deep
    exact ⟨-a.transpose,by rw [e,Matrix.transpose_smul,smul_neg]⟩
  have ball (x) (hx : ∃ a, x = (p : ℤ_[p])^2 • a) :
      ι x ∈ Metric.eball (0 : T) (expSeries ℚ_[p] T).radius := by
    obtain ⟨a,rfl⟩ := hx
    exact small a
  obtain ⟨X,hX⟩ := integral_exp_factor ι cont Z deep (ball _ deep)
  obtain ⟨Y,hY⟩ := integral_exp_factor ι cont _ deep' (ball _ deep')
  apply near_identity_blocks X Y Z (fun x => (M.mulVec x.1,N.mulVec x.2))
  intro x
  rw [inj (hm.trans hX),inj (hn.trans hY),neg_mul,← sub_eq_add_neg]
end Q473Plus

