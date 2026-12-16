import Q484.Upper.PolyAssemblyArch
import Q484.Upper.PolyAssemblyDegree


namespace Q484.Upper
open NumberField MvPolynomial

theorem polyAssemblyL1 {Ξ R Y D A F V : Type} [Fintype R] [DecidableEq A]
    [Fintype Y] [DecidableEq Y] [Field F] [NumberField F] [Fintype V]
    (τ : F →ₐ[ℚ] ℂ) (left : Ξ → Bool) (key : Y → A) (row : Y → R → D)
    (U : Ξ × R → Matrix D D (MvPolynomial V F)) (mask : Ξ → Matrix Y Y F)
    (L : List Ξ) {B : ℝ} {degree d : ℕ} (hB : 1 ≤ B)
    (hd : ∀ l ∈ L, left l = true → ∀ r i j, (U (l,r) i j).totalDegree ≤ degree)
    (hA : ∀ l ∈ L, left l = true → ∀ r i j e, ‖τ ((U (l,r) i j).coeff e)‖ ≤ B)
    (hm : ∀ l ∈ L, left l = false → ∀ i j, ‖τ (mask l i j)‖ ≤ B)
    (hdeg : L.length * (Fintype.card R * degree) ≤ d) (i j : Y) :
    let p := (L.map (polyAssembly left key row U mask)).prod i j
    p.totalDegree ≤ d ∧ ∑ e ∈ p.support, ‖τ (p.coeff e)‖ ≤
      ((d:ℝ)+1)^Fintype.card V * (max 1 (Fintype.card Y : ℝ) *
        (((Fintype.card R * degree : ℕ) : ℝ) + 1)^Fintype.card V *
        max B ((((degree:ℝ)+1)^Fintype.card V * B)^Fintype.card R))^L.length := by
  intro p
  have hp : p.totalDegree ≤ d := (polyAssemblyDegree left key row U mask L hd i j).trans hdeg
  have hs : (p.support.card : ℝ) ≤ ((d:ℝ)+1)^Fintype.card V := by
    exact_mod_cast Q484.Quant.supportCardBound p hp
  have he (e : V →₀ ℕ) : ‖τ (p.coeff e)‖ ≤ (max 1 (Fintype.card Y : ℝ) *
        (((Fintype.card R * degree : ℕ) : ℝ) + 1)^Fintype.card V *
        max B ((((degree:ℝ)+1)^Fintype.card V * B)^Fintype.card R))^L.length := by
    have h := polyAssemblyArch (InfinitePlace.mk τ.toRingHom) left key row U mask L hB hd
      (fun l hl h r x y a => by rw [InfinitePlace.norm_embedding_eq]; exact hA l hl h r x y a)
      (fun l hl h x y => by rw [InfinitePlace.norm_embedding_eq]; exact hm l hl h x y) i j e
    rw [InfinitePlace.norm_embedding_eq] at h
    exact h
  refine ⟨hp, (Finset.sum_le_sum (s := p.support) (fun e _ => he e)).trans ?_⟩
  rw [Finset.sum_const, nsmul_eq_mul]
  have hb : 0 ≤ B := zero_le_one.trans hB
  exact mul_le_mul_of_nonneg_right hs (by positivity)

end Q484.Upper
