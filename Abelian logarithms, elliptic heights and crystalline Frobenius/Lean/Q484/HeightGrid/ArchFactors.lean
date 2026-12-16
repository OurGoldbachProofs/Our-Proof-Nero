import Q484.HeightGrid.ArchMass
namespace Q484.HeightGrid
open Q484.Height Q484.Crystal Q484.Readout Q484.Criterion MvPolynomial Matrix
noncomputable section
variable {F V I J X Y : Type} [Field F] [CharZero F]

variable [Finite I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)]
  (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)
  (U : Matrix (Fin 2) (Fin 2) ℂ)
  [Fintype X] [Fintype Y] [Fintype (F →ₐ[ℚ] ℂ)]
  (s : Finset V) (P : V → X → Y → Word I J r → MvPolynomial (MarkParam I J) F)


theorem jetBudget_bound (L : ℕ) (hL : 1 ≤ L) (b : ℕ)
    (hp : ∀ v ∈ s, ∀ i j w, (P v i j w).totalDegree ≤ b)
    (v : V) (hv : v ∈ s) (σ : F →ₐ[ℚ] ℂ) (i : X) (j : Y) :
    ∑ w, nodeMass σ L (P v i j w) ≤ jetBudget r s P L b := by
  unfold jetBudget
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (globalMass_le_max (i := (v,σ,i,j)) _ (Finset.mem_product.mpr ⟨hv,Finset.mem_univ (σ,i,j)⟩)) (by positivity))
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun w _ => nodeMass_scale σ L hL _ (hp v hv i j w)

theorem fixedMassDegree (F : Type) [Field F] [CharZero F] (w : Word I J r) :
    (coefficients row col r f a F w).totalDegree ≤ fixedDegree row col r f a := by
  unfold coefficients fixedDegree
  simp only [totalDegree, support_map_of_injective _ (algebraMap ℚ F).injective]
  exact Finset.le_sup (f := fun w => (markedJet row col (2*r)
    (fun j => (((Sum.elim a (0 : I → ℤ) j) : ℤ) : ℚ))
    (rename Sum.inl f) w).totalDegree) (Finset.mem_univ w)

theorem massProductBound {T : Type} [Fintype T] (p q : T → ℝ) (C D : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, q i ≤ D) (hc : ∑ i, p i ≤ C) (hd : 0 ≤ D) :
    ∑ i, p i * q i ≤ C * D := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hc hd)
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hq i) (hp i)

end
end Q484.HeightGrid
