import Q484.MovingCompare.BoxCost
import Q484.MovingCompare.FullScale

namespace Q484.MovingCompare
open Q484.Scales Q484.Tensor Q484.Stopping Filter Real

theorem eventual_full_cost {m D : ℕ → ℕ} (scale : PaperScale m D) (d : ℕ) {k : ℕ}
    (hk : 0 < k) (b : ℕ) {η : ℝ} (hη : 0 < η) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ i in atTop, let L := ⌈(X (m i))^3⌉₊
    let f := L^k
    0 < f ∧ f ≤ auxU k (m i) ∧
    ∀ {G : Type} (S : AddSubgroup ((Fin k → Fin d) → ZMod (m i ^ k)))
      (g : G → (Matrix (Fin d) (Fin d) (ZMod (m i ^ k)))ˣ)
      (direction : Fin d → ℂ) (γ : G), boxed (m := m i) S g direction (D i) η γ →
    ∃ W : Submodule ℚ ((Fin k → Fin d) → ℚ), ∃ z ∈ complexSpace W,
      ‖(WithLp.toLp 2 (fun j : Fin k → Fin d => ∏ r, direction (j r)) :
        EuclideanSpace ℂ (Fin k → Fin d)) - z‖ <
        2 * (2 : ℝ) ^ (-2 * ((m i : ℝ) * (D i : ℝ) ^ (2 * exponent d k))) ∧
    let idx := (relabelGroup (g γ) S ⊔
      (lattice W).toAddSubgroup.map (reduceIntegral (m i ^ k))).index
    ∃ w : ℕ, 0 < w ∧ ∃ v : Module.Basis (Fin w) ℤ (lattice W),
      (D i:ℝ) ^ (η + 2 * exponent d k * k * w) * (∏ j, ‖(v j).val‖) ≤ idx ∧
      let q := sideMultiplier (fun j => ‖(v j).val‖) (D i) (2 * exponent d k * k) η
      (∀ j, 0 < q j) ∧ ((∏ j, q j : ℕ) : ℝ) / idx ≤
        (2 : ℝ)^w * exp (-(η/2 * log (D i))) ∧
      (∏ j, q j) * f * 2 * (auxU k (m i))^b ≤ idx ∧
      (w:ℝ)*log 2 + log f + log 2 + (b:ℝ)*log (auxU k (m i)) ≤ η/2 * log (D i) ∧
      ∀ a H : ℕ, log a + log H ≤ C * ((L:ℝ)^(k-1)*X (m i) +
        (L:ℝ)^k*log (smoothR (m i))) →
        log a + log H + 1 + 7*log 2 + 600*log (auxU k (m i)) ≤
          (f:ℝ)*(η/2 * log (D i) - w) := by
  filter_upwards [eventual_box_cost scale d hk b hη (2*C), full_scale scale k]
    with i hc hl
  intro L f
  obtain ⟨hf,hfu,hx,hr⟩ := hl
  refine ⟨hf,hfu,?_⟩
  intro G S g direction γ he
  obtain ⟨W,z,hz,ha,w,hw,v,hbudget,hq,hq',htile,hsize,hpass⟩ :=
    hc f hf hfu S g direction γ he
  exact ⟨W,z,hz,ha,w,hw,v,hbudget,hq,hq',htile,hsize,
    fun a H h => hpass a H (passive_full hk hC hx hr h)⟩

end Q484.MovingCompare
