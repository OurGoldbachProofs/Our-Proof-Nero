import Q484.Upper.BoxTowerSide

namespace Q484.Upper
open Q484.Stopping Q484.Compression Q484.Main Q484.Criterion Q484.Scales Q484.Readout Q484.Tensor Filter
open scoped Classical
set_option maxHeartbeats 500000

theorem boxTowerData {n k : ℕ} {τ : ℂ} {U : Matrix (Fin n) (Fin n) ℂ} {v : Fin n → ℂ}
    {p : ℕ} {j q : ℕ → ℕ} (hk : 0 < k) :

    let d := Fintype.card (Fin k → Letter (Fin n))
    let b := 100*d*k
    (∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) →
    ∀ᶠ r in atTop,
      let F := stageSystem k τ U v d (level b d) (cutoff b) r (j r)
      let P := primeWindowSet (window b r (j r))
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      let l := Fintype.card (Fin 1 × Letter (Fin n))
      ∀ {w : ℕ}, w ≤ d → ∀ (A : Matrix (Fin k → Letter (Fin n)) (Fin w) ℤ) (B : Matrix (Fin w) (Fin k → Letter (Fin n)) ℤ),
        (∀ y i, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) → B * A = 1 →
        w ≤ l^k ∧ ∀ e : Fin (l^k) ≃ (Fin k → Letter (Fin n)), let x := fun i y => A (e y) i
          (∀ i, ‖x i‖ ≤ (2:ℝ)^(m^2)) ∧
          (∀ i, sideMultiplier (fun t => ‖x t‖) D (2*(1/(b:ℝ))*k) (1/2) i ≤ m) ∧
          ∀ t : ℕ, D ≤ t →
          (D:ℝ)^((1:ℝ)/2 + 2*(1/(b:ℝ))*k*w) * (∏ i, ‖x i‖) ≤ t := by
  intro d b hs
  have hd : 0 < d := Fintype.card_pos
  refine (boxTowerSide hd hk (le_refl b) hs).mono ?_
  intro r h
  intro F P m D l w hw A B hA hBA
  have he : l^k = d := by
    simp only [l,d,Fintype.card_fun,Fintype.card_prod,Fintype.card_fin,one_mul]
  have transport (u : ℕ) (hu : u = d) : ∀ e : Fin u ≃ (Fin k → Letter (Fin n)), let x := fun i y => A (e y) i
          (∀ i, ‖x i‖ ≤ (2:ℝ)^(m^2)) ∧
          (∀ i, sideMultiplier (fun t => ‖x t‖) D (2*(1/(b:ℝ))*k) (1/2) i ≤ m) ∧
          ∀ t : ℕ, D ≤ t →
          (D:ℝ)^((1:ℝ)/2 + 2*(1/(b:ℝ))*k*w) * (∏ i, ‖x i‖) ≤ t := by
    subst u
    intro e
    exact (h hw A B hBA (fun i y => hA y i) e).2
  exact ⟨hw.trans he.ge, transport _ he⟩
end Q484.Upper
