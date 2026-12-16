import Q484.Crystal.OrbitBound

namespace Q484.JointCrystal
open Q484.Crystal

variable {I J D : Type} [Fintype I]

/-- Rows of the equations may be signed cofactors of a chosen pivot.
The size bound is only needed on their contractions with transformed columns. -/
theorem stable_of_small_contractions (p : ℕ)
    (X : Submodule ℂ (I → ℂ)) (v : J → I → ℤ) (a : D → I → ℤ)
    (T : I → I → ℤ)
    (gen : X = Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ))))
    (eqs : ∀ y, y ∈ X ↔ ∀ d, ∑ i, (a d i : ℂ) * y i = 0)
    (stable : ∀ j, ∃ c : J →₀ ZMod p, ∀ i,
      (∑ l, (T i l : ZMod p) * (v j l : ZMod p)) =
        ∑ t ∈ c.support, c t * (v t i : ZMod p))
    (small : ∀ d j, |∑ i, a d i * (∑ l, T i l * v j l)| < (p : ℤ)) :
    ∀ y ∈ X, (fun i => ∑ l, (T i l : ℂ) * y l) ∈ X := by
  have vanish (d : D) (t : J) : ∑ i, a d i * v t i = 0 := by
    have ht : (fun i => (v t i : ℂ)) ∈ X := by
      rw [gen]
      exact Submodule.subset_span ⟨t, rfl⟩
    have h := (eqs _).mp ht d
    exact_mod_cast h
  have lift (d : D) (j : J) : ∑ i, a d i * (∑ l, T i l * v j l) = 0 := by
    obtain ⟨c, hc⟩ := stable j
    have hz : ((∑ i, a d i * (∑ l, T i l * v j l) : ℤ) : ZMod p) = 0 := by
      simp only [Int.cast_sum, Int.cast_mul]
      trans ∑ i, (a d i : ZMod p) * (∑ t ∈ c.support, c t * (v t i : ZMod p))
      · exact Finset.sum_congr rfl fun i _ => congrArg ((a d i : ZMod p) * ·) (hc i)
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro t _
      have h : (∑ i, (a d i : ZMod p) * (v t i : ZMod p)) = 0 := by
        simpa only [Int.cast_sum, Int.cast_mul, Int.cast_zero] using
          congrArg (fun n : ℤ => (n : ZMod p)) (vanish d t)
      trans c t * (∑ i, (a d i : ZMod p) * (v t i : ZMod p))
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
      rw [h, mul_zero]
    have hd := Int.natAbs_dvd_natAbs.mpr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz)
    have hs := small d j
    by_contra hn
    have hlo := Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd
    apply (not_lt_of_ge _) hs
    rw [← Int.natCast_natAbs]
    rw [Int.natAbs_natCast] at hlo
    exact_mod_cast hlo
  let F : (I → ℂ) →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun y i => ∑ l, (T i l : ℂ) * y l
      map_add' := by intros; ext i; simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r y
        ext i
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun l _ => mul_left_comm _ _ _ }
  suffices X ≤ X.comap F from fun _ hy => this hy
  conv_lhs => rw [gen]
  apply Submodule.span_le.mpr
  rintro _ ⟨j, rfl⟩
  apply (eqs _).mpr
  intro d
  change ∑ i, (a d i : ℂ) * (∑ l, (T i l : ℂ) * (v j l : ℂ)) = 0
  exact_mod_cast lift d j

set_option maxHeartbeats 1600000 in
private theorem integralShearEntry {ι κ : Type} (b : Fin 5 → ℤ) (i j : Col ι κ) :
    ∃ n : ℤ, (n : ℂ) = shearColMatrix (fun r => (b r : ℂ)) i j := by
  classical
  have h (u v : Fin 2) : ∃ n : ℤ, (n : ℂ) = fiveShears (fun r => (b r : ℂ)) u v := by
    let U (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, t; 0, 1]
    let L (t : ℤ) : Matrix (Fin 2) (Fin 2) ℤ := !![1, 0; t, 1]
    refine ⟨(U (b 0) * L (b 1) * U (b 2) * L (b 3) * U (b 4)) u v, ?_⟩
    fin_cases u <;> fin_cases v <;>
      simp [U, L, fiveShears, upperShear, lowerShear, Matrix.mul_apply, Fin.sum_univ_two]
  cases i <;> cases j <;>
    simp only [shearColMatrix, pureColMatrix, Matrix.of_apply] <;>
    split <;> first | exact h _ _ | exact ⟨0, Int.cast_zero⟩ | exact ⟨1, Int.cast_one⟩

noncomputable def shearTensorInt {ι κ : Type} {k : ℕ} (b : Fin 5 → ℤ)
    (i j : Fin k → Col ι κ) : ℤ :=
  ∏ t, (integralShearEntry b (i t) (j t)).choose

theorem shearTensorInt_cast {ι κ : Type} {k : ℕ} (b : Fin 5 → ℤ)
    (i j : Fin k → Col ι κ) : (shearTensorInt b i j : ℂ) =
      ∏ t, shearColMatrix (fun r => (b r : ℂ)) (i t) (j t) := by
  rw [shearTensorInt, Int.cast_prod]
  exact Finset.prod_congr rfl fun t _ => (integralShearEntry b (i t) (j t)).choose_spec

theorem frame_tests_of_modular {ι κ H : Type} [Fintype (Col ι κ)]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {k : ℕ}
    (W : Submodule ℂ (FrameTensor ι κ k)) (P : FrameTensor ι κ k →L[ℂ] H)
    (s : Finset (Fin 5 → ℤ)) (p : ℕ)
    (v : J → (Fin k → Col ι κ) → ℤ) (a : D → (Fin k → Col ι κ) → ℤ)
    (gen : W ⊓ LinearMap.ker P.toLinearMap =
      Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ))))
    (eqs : ∀ y, y ∈ W ⊓ LinearMap.ker P.toLinearMap ↔
      ∀ d, ∑ i, (a d i : ℂ) * y i = 0)
    (stable : ∀ b ∈ s, ∀ j, ∃ c : J →₀ ZMod p, ∀ i,
      (∑ l, (shearTensorInt b i l : ZMod p) * (v j l : ZMod p)) =
        ∑ t ∈ c.support, c t * (v t i : ZMod p))
    (small : ∀ b ∈ s, ∀ d j, |∑ i, a d i * (∑ l, shearTensorInt b i l * v j l)| < (p : ℤ)) :
    ∀ b ∈ s, ∀ y ∈ W ⊓ LinearMap.ker P.toLinearMap,
      tensorOp k (shearColMatrix (fun i => (b i : ℂ))) y ∈ W ⊓ LinearMap.ker P.toLinearMap := by
  intro b hb y hy
  have h := stable_of_small_contractions p _ v a (shearTensorInt b) gen eqs
    (stable b hb) (small b hb) y hy
  simp only [shearTensorInt_cast] at h
  exact h

structure ModularTest {ι κ H : Type} [Fintype (Col ι κ)]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {k : ℕ}
    (W : Submodule ℂ (FrameTensor ι κ k)) (P : FrameTensor ι κ k →L[ℂ] H)
    (s : Finset (Fin 5 → ℤ)) where
  J : Type
  D : Type
  p : ℕ
  v : J → (Fin k → Col ι κ) → ℤ
  a : D → (Fin k → Col ι κ) → ℤ
  gen : W ⊓ LinearMap.ker P.toLinearMap =
      Submodule.span ℂ (Set.range (fun j i => (v j i : ℂ)))
  eqs : ∀ y, y ∈ W ⊓ LinearMap.ker P.toLinearMap ↔
      ∀ d, ∑ i, (a d i : ℂ) * y i = 0
  stable : ∀ b ∈ s, ∀ j, ∃ c : J →₀ ZMod p, ∀ i,
      (∑ l, (shearTensorInt b i l : ZMod p) * (v j l : ZMod p)) =
        ∑ t ∈ c.support, c t * (v t i : ZMod p)
  small : ∀ b ∈ s, ∀ d j, |∑ i, a d i * (∑ l, shearTensorInt b i l * v j l)| < (p : ℤ)

theorem ModularTest.tests {ι κ H : Type} [Fintype (Col ι κ)]
    [NormedAddCommGroup H] [NormedSpace ℂ H] {k : ℕ}
    {W : Submodule ℂ (FrameTensor ι κ k)} {P : FrameTensor ι κ k →L[ℂ] H}
    {s : Finset (Fin 5 → ℤ)} (M : ModularTest W P s) :
    ∀ b ∈ s, ∀ y ∈ W ⊓ LinearMap.ker P.toLinearMap,
      tensorOp k (shearColMatrix (fun i => (b i : ℂ))) y ∈ W ⊓ LinearMap.ker P.toLinearMap :=
  frame_tests_of_modular W P s M.p M.v M.a M.gen M.eqs M.stable M.small

end Q484.JointCrystal

