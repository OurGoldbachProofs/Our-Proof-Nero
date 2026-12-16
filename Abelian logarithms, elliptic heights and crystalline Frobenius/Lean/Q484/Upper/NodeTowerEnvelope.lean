import Q484.Upper.TowerEnvelope
import Q484.Upper.NodeTowerHeight
import Q484.Upper.TowerGridSize
import Q484.Upper.TowerJetBudget
import Q484.Upper.TowerSide
import Q484.Upper.TowerAux
import Q484.Stopping.TargetTolerance

namespace Q484.Upper
open Q484.Scales Q484.Smooth Q484.Stopping Filter
open scoped Classical
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192

theorem nodeTowerEnvelope {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    {a : ℝ} (ha : 0 < a) (C c : ℝ) (hc : 2*((k:ℝ)+65) ≤ c)
    (e : ℕ) (h : (Fin k → Fin d) → ℂ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let p := precision a (m i) (D i)
      let v := (2:ℝ)^((m i:ℝ)*R^(10*c))
      let b := (m i:ℝ)^e
      ∀ M₀ D' : Fin k → Matrix (Fin d) (Fin d) ℂ,
      (∀ t i j, ‖M₀ t i j‖ ≤ b) → (∀ t i j, ‖D' t i j‖ ≤ b) →
      ∀ size : ℕ, (size : ℝ) ≤ 2^((auxU k (m i):ℝ)/2) →
      TowerEnvelope (Fin ⌈X (m i)^3⌉₊) (m i^k) (m i) (jetOrder (m i))
        (m i * ⌈R⌉₊^(k+65)) ⌊(m i:ℝ)*(D i:ℝ)^(2*a)*R^C⌋₊ ⌈R⌉₊ size (D i)
        R (10*c) a C (2^(R^c)) (2^(-4*p)) (2^(-3*p)) b (R^c) v v M₀ D' h := by
  have hc₁ : 1 ≤ c := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hc' : ((2*(k+65):ℕ):ℝ) ≤ c := by push_cast; exact hc
  filter_upwards [towerGridSize scale k d hc, towerJetBudget scale (show 0 < k by omega) hd,
    towerSide scale hk ha C c hc₁, towerAuxReal scale hk hc₁, scale.jet_order,
    nodeTowerHeight scale k d k e h c hc', target_tolerance scale ha (10*c) (by linarith)]
    with i grid jet side aux hj0 height err
  intro R p v b M₀ D' hM hD size hs
  obtain ⟨hr,hz,hσ,hκ,hj,hf,hm,hpoly,hr',ht⟩ := grid
  obtain ⟨hJ₀,hR,hJ,hd',budget,hsize⟩ := jet
  obtain ⟨hB,hBN,hB',hside⟩ := side
  obtain ⟨hn,hX⟩ := aux size hs
  have hb : 1 ≤ b := one_le_pow₀ (show (1:ℝ) ≤ m i by exact_mod_cast (show 1 ≤ m i from le_trans (by decide : 1 ≤ 4) hm))
  have hr1 : 1 ≤ R := by change 12 ≤ R at hr; linarith
  have hr2 : 2 ≤ R := by change 12 ≤ R at hr; linarith
  have hc41 : 41 ≤ c := by linarith [Nat.cast_nonneg (α:=ℝ) k]
  have hJ' : (jetOrder (m i):ℝ) ≤ (m i:ℝ)*R^c := by
    calc
      _ ≤ 2 * (m i:ℝ)*R^40 := hj0.2
      _ ≤ R * (m i:ℝ)*R^40 := by gcongr
      _ = (m i:ℝ)*R^41 := by ring
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le hr1 (by exact_mod_cast hc41)
  have hr0 : 0 ≤ R := by linarith
  have hp : 0 ≤ p := by unfold p precision; positivity
  have hδ : (2:ℝ)^(-4*p) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  obtain ⟨hroot,hP,htarget,hv₁,ha₁,hb',ub⟩ := height _ _ _ M₀ hJ' hn hδ hM
  have hH : 1 ≤ (2:ℝ)^(R^c) := Real.one_le_rpow (by norm_num) (by positivity)
  have hH' : (2:ℝ)^(R^c) ≤ (2:ℝ)^(R^(10*c)) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (Real.rpow_le_rpow_of_exponent_le hr1 (by linarith))
  exact ⟨htarget,by positivity,hJ₀,hB,hBN,hP,hR,hJ,hd',budget,hd,hb,hM,hD,by positivity,
    hroot,hv₁,ha₁,hsize,hr,hz,by unfold v; positivity,hb',by unfold v; positivity,hX,le_rfl,ub,
    le_rfl,hσ,hκ,hH,hH',hj,hf,hB',hside,hm,hpoly,hr',ht,by positivity,err.1⟩
end Q484.Upper

