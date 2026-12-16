import Q484.Smooth.SimplexSample
namespace Q484.ExtensionsFull
open Q484.Smooth
private theorem mul_entry_bound {X Y Z : Type*} [Fintype X]
    (A : Matrix Y X ℂ) (B : Matrix X Z ℂ) {a b : ℝ}
    (ha : ∀ i j, ‖A i j‖ ≤ a) (hb : ∀ i j, ‖B i j‖ ≤ b) (i : Y) (j : Z) :
    ‖(A * B) i j‖ ≤ (Fintype.card X : ℝ) * (a * b) := by
  rw [Matrix.mul_apply]
  refine (norm_sum_le _ _).trans ?_
  have h (x : X) : ‖A i x * B x j‖ ≤ a * b := by
    rw [norm_mul]
    exact mul_le_mul (ha i x) (hb x j) (norm_nonneg _) ((norm_nonneg _).trans (ha i x))
  simpa using Finset.sum_le_sum (s := Finset.univ)
    (f := fun x => ‖A i x * B x j‖) (g := fun _ => a * b) (fun x _ => h x)

theorem localized_physical {G K : Type} [Group G] [Fintype G] [DecidableEq G]
    [Field K] [CharZero K] (τ : K →+* ℂ) (χ : G → G →* Kˣ) (J : ℕ) {d N : ℕ} [NeZero N]
    (M D : Matrix (Fin d) (Fin d) ℂ) (q : G → Fin d → ZMod N)
    (hχ : Function.Injective χ) (hDM : D * M = 1)
    {B H : ℝ} (hB : 1 ≤ B) (hM : ∀ i j, ‖M i j‖ ≤ B) (hD : ∀ i j, ‖D i j‖ ≤ B)
    (hH : 0 ≤ H) (hr : 1 + d * (B * (N + (N : ℝ) * J)) ≤ Real.exp H)
    (P W : Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ)
    (hp : P * simplexSampleU τ χ J M q = simplexSampleU τ χ J M q * W)
    {mass : ℝ} (hw : ∀ i j, ‖W i j‖ ≤ mass) (i j : JetIndex d J × G) :
    ‖P i j‖ ≤ (Fintype.card (JetIndex d J × G) : ℝ)^2 *
        (Real.exp (J * H) * mass * simplexLoss d J B) := by
  obtain ⟨_,hinv,hu,hd,_⟩ := simplexSamplePair τ χ J M D q hχ hDM hB hM hD hH hr
  have eq : P = simplexSampleU τ χ J M q * W * simplexSampleD τ χ J D q := by
    rw [← hp, Matrix.mul_assoc, hinv, Matrix.mul_one]
  rw [eq]
  exact (mul_entry_bound _ _ (mul_entry_bound _ _ hu hw) hd i j).trans (by exact le_of_eq (by ring))
end Q484.ExtensionsFull
