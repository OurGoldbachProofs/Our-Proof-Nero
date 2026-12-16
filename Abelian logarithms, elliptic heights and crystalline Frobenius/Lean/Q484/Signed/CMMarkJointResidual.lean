import Q484.Smooth.GlobalShiftJointField

namespace Q484.Signed
open Q484.Smooth Q484.Compression Q484.Corners

variable {F K W : Type} [Field F] [NormedField K] [IsUltrametricDist K]

theorem cm_mark_prod_residual (x y : W → K) (δ B : ℝ)
    (herr : ∀ a, ‖x a - y a‖ ≤ δ) (hy : ∀ a, ‖y a‖ ≤ B)
    (hδ : 0 ≤ δ) (hδB : δ ≤ B) (hB : 1 ≤ B) (s : Finset W) :
    ‖(∏ a ∈ s, x a) - ∏ a ∈ s, y a‖ ≤ δ * B^s.card := by
  classical
  have hB₀ : 0 ≤ B := zero_le_one.trans hB
  have hx (a : W) : ‖x a‖ ≤ B := by
    have h := (IsUltrametricDist.norm_add_le_max (x a - y a) (y a)).trans
      (max_le ((herr a).trans hδB) (hy a))
    rwa [sub_add_cancel] at h
  induction s using Finset.induction_on with
  | empty => simpa using hδ
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have hp : ‖∏ i ∈ s, y i‖ ≤ B^s.card := by
      rw [norm_prod, ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => hy i)
    rw [show x a * (∏ i ∈ s, x i) - y a * (∏ i ∈ s, y i) =
      x a * ((∏ i ∈ s, x i) - ∏ i ∈ s, y i) + (x a - y a) * (∏ i ∈ s, y i) by ring]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    apply max_le
    · rw [norm_mul]
      exact (mul_le_mul (hx a) ih (norm_nonneg _) hB₀).trans
        (le_of_eq (by rw [pow_succ]; ring))
    · rw [norm_mul]
      apply (mul_le_mul (herr a) hp (norm_nonneg _) hδ).trans
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB (Nat.le_succ _)) hδ

theorem cm_mark_joint_residual {G : Type} {d J₀ : ℕ} [Fintype W] (A : Type) [DecidableEq A]
    (raw : W → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) F)
    (σ : F →+* K) (D : W → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (δ B : ℝ) (herr : ∀ a i j, ‖σ (raw a i j) - D a i j‖ ≤ δ)
    (hD : ∀ a i j, ‖D a i j‖ ≤ B) (hδ : 0 ≤ δ) (hδB : δ ≤ B) (hB : 1 ≤ B)
    (i j : (A × (W → G)) × (W → JetIndex d J₀)) :
    ‖σ (globalShiftJointField A raw i j) - globalShiftJointField A D i j‖ ≤
      δ * B^Fintype.card W := by
  rw [globalShiftJointField_apply, globalShiftJointField_apply]
  split
  · rw [map_prod]
    exact cm_mark_prod_residual
      (fun a => σ (raw a (i.2 a, i.1.2 a) (j.2 a, j.1.2 a)))
      (fun a => D a (i.2 a, i.1.2 a) (j.2 a, j.1.2 a)) δ B
      (fun a => herr a _ _) (fun a => hD a _ _) hδ hδB hB Finset.univ
  · rw [map_zero, sub_zero, norm_zero]
    exact mul_nonneg hδ (pow_nonneg (zero_le_one.trans hB) _)

theorem cm_mark_joint_residual_local {G : Type} {d J₀ : ℕ} [Fintype W] (A : Type) [DecidableEq A]
    (raw : W → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (D : W → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (δ B : ℝ) (herr : ∀ a i j, ‖raw a i j - D a i j‖ ≤ δ)
    (hD : ∀ a i j, ‖D a i j‖ ≤ B) (hδ : 0 ≤ δ) (hδB : δ ≤ B) (hB : 1 ≤ B)
    (i j : (A × (W → G)) × (W → JetIndex d J₀)) :
    ‖globalShiftJointField A raw i j - globalShiftJointField A D i j‖ ≤
      δ * B^Fintype.card W := by
  exact cm_mark_joint_residual A raw (RingHom.id K) D δ B herr hD hδ hδB hB i j

end Q484.Signed

