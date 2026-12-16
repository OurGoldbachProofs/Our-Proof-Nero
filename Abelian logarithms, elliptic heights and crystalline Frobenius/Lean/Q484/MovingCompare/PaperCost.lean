import Q484.MovingCompare.FullCost
import Q484.MovingCompare.PassiveGrowth

namespace Q484.MovingCompare
open Q484.Smooth Q484.Scales Q484.Tensor Q484.Stopping Filter Real

theorem eventual_paper_cost {m D : ℕ → ℕ} (scale : PaperScale m D) (d : ℕ) {k : ℕ}
    (hk : 2 ≤ k) (b : ℕ) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ i in atTop, let L := ⌈(X (m i))^3⌉₊
    let f := L^k
    let s := gridS k (m i)
    let H := passiveSize (m i) d k
    0 < f ∧ f ≤ auxU k (m i) ∧
    2^s*(b*f)*2*(auxU k (m i))^300 ≤ 2^s*((m i)^k/2^s) ∧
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
      (∏ j, q j) * f * 2 * (auxU k (m i))^300 ≤ idx ∧
      (w:ℝ)*log 2 + log f + log 2 + (300:ℕ)*log (auxU k (m i)) ≤ η/2 * log (D i) ∧
      ∀ a : ℕ, 0 < H → (Fin a ≃ sliceData H (b*f) (m i ^ k) s) →
        log a + log H + 1 + 7*log 2 + 600*log (auxU k (m i)) ≤
          (f:ℝ)*(η/2 * log (D i) - w) := by
  have hk' : 0 < k := by omega
  have hC : 0 ≤ passiveConstant k d b := by unfold passiveConstant; positivity
  filter_upwards [eventual_full_cost scale d hk' 300 hη hC,passive_growth scale hk d b,
    slice_grid_lower scale hk' b] with i hc hg hgrid
  intro L f s H
  obtain ⟨hf,hfu,hevent⟩ := hc
  refine ⟨hf,hfu,hgrid,?_⟩
  intro G S g direction γ he
  obtain ⟨W,z,hz,ha,w,hw,v,hbudget,hq,hq',htile,hsize,hpass⟩ :=
    hevent S g direction γ he
  exact ⟨W,z,hz,ha,w,hw,v,hbudget,hq,hq',htile,hsize,
    fun a hh e => hpass a H (hg a hh e)⟩

end Q484.MovingCompare
