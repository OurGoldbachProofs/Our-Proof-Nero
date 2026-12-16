import Q484.Smooth.MultiJetNorm

namespace Q484.Smooth

variable {G : Type*} [Fintype G] [DecidableEq G] {d J : ℕ}

noncomputable def multiSampleU (P : Matrix G G ℂ)
    (z : G → JetIndex d J → Fin d → ℂ) :
    Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ :=
  Matrix.of fun a i => P a.2 i.2 * multiJetColumn J (z i.2 i.1) a.1

noncomputable def multiSampleD (Q : Matrix G G ℂ)
    (L : G → Matrix (JetIndex d J) (JetIndex d J) ℂ) :
    Matrix (JetIndex d J × G) (JetIndex d J × G) ℂ :=
  Matrix.of fun i a => L i.2 i.1 a.1 * Q i.2 a.2

theorem multiSample_inverse (P Q : Matrix G G ℂ)
    (z : G → JetIndex d J → Fin d → ℂ)
    (L : G → Matrix (JetIndex d J) (JetIndex d J) ℂ)
    (hQ : Q * P = 1)
    (hL : ∀ g i j, (∑ a, L g i a * multiJetColumn J (z g j) a) =
      if i = j then 1 else 0) :
    multiSampleD Q L * multiSampleU P z = 1 ∧
      multiSampleU P z * multiSampleD Q L = 1 := by
  suffices h : multiSampleD Q L * multiSampleU P z = 1 from
    ⟨h, mul_eq_one_comm.mp h⟩
  ext ⟨i,g⟩ ⟨j,h⟩ : 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  calc
    _ = ∑ a, (L g i a * multiJetColumn J (z h j) a) * (Q * P) g h := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Matrix.mul_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      simp only [multiSampleD, multiSampleU, Matrix.of_apply]
      ring
    _ = _ := by
      rw [hQ, ← Finset.sum_mul, Matrix.one_apply, Matrix.one_apply]
      by_cases he : g = h
      · subst h
        simp [hL]
      · simp [he]

theorem multiSample_bounds (P Q : Matrix G G ℂ)
    (z : G → JetIndex d J → Fin d → ℂ)
    (L : G → Matrix (JetIndex d J) (JetIndex d J) ℂ)
    {ρ H b : ℝ} (hH : 0 ≤ H) (hr : 1 + ρ ≤ Real.exp H)
    (hz : ∀ g i j, ‖z g i j‖ ≤ ρ)
    (hp : ∀ i j, ‖P i j‖ ≤ 1) (hq : ∀ i j, ‖Q i j‖ ≤ 1)
    (hl : ∀ g i a, ‖L g i a‖ ≤ b) :
    (∀ y i, ‖multiSampleU P z y i‖ ≤ Real.exp (J * H)) ∧
    (∀ i y, ‖multiSampleD Q L i y‖ ≤ b) ∧
    (∀ a y f, multiSampleU P z (a,y) f =
      P y f.2 * multiJetColumn J (z f.2 f.1) a) := by
  refine ⟨?_, ?_, fun _ _ _ => rfl⟩
  · intro y i
    rw [multiSampleU, Matrix.of_apply, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hp _ _)).trans
      (multiJet_entry_bound _ _ hH hr (hz _ _))
  · intro i y
    rw [multiSampleD, Matrix.of_apply, norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hq _ _)).trans (hl _ _ _)

end Q484.Smooth
