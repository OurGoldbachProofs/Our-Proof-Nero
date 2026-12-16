import Q484.Arch.Letter
import Q484.Arch.Series

namespace Q484.Arch

/-- Letter multiplication followed by a permutation, in jet coordinates. -/
noncomputable def shiftedJet {F I Y : Type*} [Zero F] [DecidableEq I]
    {d : ℕ} (S : Finset (Fin d → ℕ)) (e : Y ≃ I × ↥S) (p : Equiv.Perm I)
    (a : I → (Fin d → ℕ) → F) : Matrix Y Y F :=
  Matrix.of fun y x => if (e y).1 = p (e x).1 ∧ (e x).2.val ≤ (e y).2.val then
    a (e x).1 ((e y).2.val - (e x).2.val) else 0

theorem shiftedJet_decomposition {F I Y : Type*} [Field F] [Fintype I] [Fintype Y]
    [DecidableEq Y] [DecidableEq I] {d J : ℕ} (S : Finset (Fin d → ℕ))
    (hj : ∀ k ∈ S, (∑ l, k l) ≤ J) (e : Y ≃ I × ↥S) (p : Equiv.Perm I)
    (bad : Finset I) (τ : F →+* ℂ) (a : I → (Fin d → ℕ) → F)
    (b : I → (Fin d → ℕ) → ℂ) (f : I → (Fin d → ℂ) → ℂ)
    {B ε r : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hε : 0 ≤ ε)
    (hp : ∀ y x, ‖shiftedJet S e p b y x‖ ≤ B)
    (hs : ∀ i ∉ bad, ∀ v : Fin d → ℂ, (∀ l, ‖v l‖ = 1) →
      HasSum (fun k => (τ (a i k) - b i k) * (r : ℂ) ^ (∑ l, k l) *
        ∏ l, v l ^ k l) (f i v))
    (hf : ∀ i ∉ bad, ∀ v : Fin d → ℂ, (∀ l, ‖v l‖ = 1) → ‖f i v‖ ≤ ε) :
    ∃ L E : Matrix Y Y ℂ, (shiftedJet S e p a).map τ = shiftedJet S e p b + L + E ∧
      L.rank ≤ bad.card * S.card ∧ (∀ y x, ‖E y x‖ ≤ ε / r ^ J) ∧
      ∀ y x, ‖shiftedJet S e p b y x + E y x‖ ≤ B + ε / r ^ J := by
  apply letter_decomposition S e bad τ _ _ (by positivity) hp
  intro x hx y
  simp only [shiftedJet, Matrix.of_apply]
  split
  · let k := (e y).2.val - (e x).2.val
    have hk : (∑ l, k l) ≤ J :=
      (Finset.sum_le_sum (fun l _ => Nat.sub_le ((e y).2.val l) ((e x).2.val l))).trans
        (hj _ (e y).2.property)
    have he := polycircle_series_coeff_le
      (fun j => (τ (a (e x).1 j) - b (e x).1 j) * (r : ℂ) ^ (∑ l, j l))
      k (f (e x).1) (by simpa using (hs _ hx (fun _ => 1) (by simp)).summable.norm)
      (hs _ hx) (hf _ hx)
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr.le] at he
    rw [le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hr.le hr' hk)
      (norm_nonneg _)).trans he
  · simp only [map_zero, sub_zero, norm_zero]
    positivity

end Q484.Arch
