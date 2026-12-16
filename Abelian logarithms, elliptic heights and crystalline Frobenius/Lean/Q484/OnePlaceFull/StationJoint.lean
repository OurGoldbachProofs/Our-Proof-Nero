import Q484.OnePlaceFull.Joint
import Q484.Smooth.StationDen
import Q484.Smooth.StationSize

namespace Q484.OnePlaceFull
open Q484.Smooth
open scoped NumberField
set_option maxHeartbeats 1500000

variable {F X J Ξ : Type} [Field F] [NumberField F] [Fintype X] [DecidableEq X]
  {n : ℕ}

private theorem letterProductClear (letters : Ξ → Matrix X X F) (G : Ideal (𝓞 F))
    (hd : ∀ l i j, IdealClears G (letters l i j)) (w : List Ξ) :
    ∀ i j, IdealClears (G^w.length) ((w.map letters).prod i j) := by
  induction w with
  | nil =>
    intro i j
    rw [List.map_nil, List.prod_nil, Matrix.one_apply]
    split
    · exact fun a _ => ⟨a, mul_one _⟩
    · exact fun _ _ => ⟨0, by simp⟩
  | cons l w ih =>
    intro i j
    rw [List.length_cons, pow_succ', List.map_cons, List.prod_cons, Matrix.mul_apply]
    exact IdealClears.sum fun k _ => (hd l i k).mul (ih k j)

private theorem letterProductSize (letters : Ξ → Matrix X X F) (σ : F →ₐ[ℚ] ℂ)
    {H : ℝ} (hH : 1 ≤ H) (hb : ∀ l i j, ‖σ (letters l i j)‖ ≤ H)
    (w : List Ξ) {L : ℕ} (hl : w.length ≤ L) (i j : X) :
    ‖σ ((w.map letters).prod i j)‖ ≤ ((Fintype.card X : ℝ) + 1)^L * H^L := by
  have h₀ := zero_le_one.trans hH
  have hid : ∀ a b, ‖σ.toRingHom ((1 : Matrix X X F) a b)‖ ≤ 1 := by
    intro a b
    rw [Matrix.one_apply]
    split <;> simp
  have h := sliceInput_size letters 1 σ.toRingHom h₀ hb hid w i j
  rw [Matrix.mul_one, mul_one] at h
  have hc : 1 ≤ (Fintype.card X : ℝ) + 1 := le_add_of_nonneg_left (by positivity)
  refine le_trans h (mul_le_mul ?_ (pow_le_pow_right₀ hH hl) (by positivity) (by positivity))
  exact (pow_le_pow_left₀ (Nat.cast_nonneg _) (le_add_of_nonneg_right zero_le_one)
    w.length).trans (pow_le_pow_right₀ hc hl)

theorem stationJoint (letters : Ξ → Matrix X X F) (indices : Finset ℕ)
    (coeff : Fin n × Bool → ℕ → F) (digits : Fin n × Bool → ℕ → List Ξ)
    (corr : Fin n × Bool → Matrix X X F) (out : Matrix J X F) (input : Matrix X J F)
    (G : Ideal (𝓞 F)) (hG : G ≠ ⊥) (L : ℕ) (H : ℝ) (hH : 1 ≤ H)
    (hlen : ∀ t j, j ∈ indices → (digits t j).length ≤ L)
    (dLetter : ∀ l i j, IdealClears G (letters l i j))
    (dCoeff : ∀ t j, j ∈ indices → IdealClears G (coeff t j))
    (dCorr : ∀ t i j, IdealClears G (corr t i j))
    (dOut : ∀ i j, IdealClears G (out i j))
    (dIn : ∀ i j, IdealClears G (input i j))
    (bLetter : ∀ (σ : F →ₐ[ℚ] ℂ) l i j, ‖σ (letters l i j)‖ ≤ H)
    (bCoeff : ∀ (σ : F →ₐ[ℚ] ℂ) t j, j ∈ indices → ‖σ (coeff t j)‖ ≤ H)
    (bCorr : ∀ (σ : F →ₐ[ℚ] ℂ) t i j, ‖σ (corr t i j)‖ ≤ H)
    (bOut : ∀ (σ : F →ₐ[ℚ] ℂ) i j, ‖σ (out i j)‖ ≤ H)
    (bIn : ∀ (σ : F →ₐ[ℚ] ℂ) i j, ‖σ (input i j)‖ ≤ H) :
    let ops := (fun t => ∑ j ∈ indices, coeff t j • ((digits t j).map letters).prod) + corr
    let W := (indices.card : ℝ) * (H * (((Fintype.card X : ℝ) + 1)^L * H^L)) + H
    JointOperators ops out input (normalizedLogNorm ((G^(L+1))^(n+2)) / Real.log 2 +
      Real.logb 2 (max 1 ((Fintype.card X : ℝ)^(n+1) * W^2 * W^n))) := by
  intro ops W
  have hsub : G^(L+1) ≤ G := by rw [pow_succ']; exact Ideal.mul_le_left
  have h₀ := zero_le_one.trans hH
  have hw : H ≤ W := le_add_of_nonneg_left (by positivity)
  refine ⟨G^(L+1), W, pow_ne_zero _ hG, h₀.trans hw, ?_,
    fun i j => (dOut i j).restrict hsub, fun i j => (dIn i j).restrict hsub, ?_,
    fun σ i j => (bOut σ i j).trans hw, fun σ i j => (bIn σ i j).trans hw, le_rfl⟩
  · intro t i j
    change IdealClears _ (((∑ k ∈ indices, coeff t k • ((digits t k).map letters).prod) +
      corr t) i j)
    rw [Matrix.add_apply, Matrix.sum_apply]
    refine IdealClears.add (IdealClears.sum ?_) ((dCorr t i j).restrict hsub)
    intro k hk
    rw [Matrix.smul_apply, smul_eq_mul, pow_succ']
    exact (dCoeff t k hk).mul ((letterProductClear letters G dLetter (digits t k) i j).restrict
      (Ideal.pow_le_pow_right (hlen t k hk)))
  · intro σ t i j
    exact stationSize σ.toRingHom indices (coeff t) (fun k => ((digits t k).map letters).prod)
      (corr t) (bCoeff σ t)
      (fun k hk => letterProductSize letters σ hH (bLetter σ) (digits t k) (hlen t k hk))
      (bCorr σ t) i j

#print axioms stationJoint
end Q484.OnePlaceFull
