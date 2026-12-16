import Q484.Upper.BoxBounds
import Q484.Upper.BoxDimension
import Q484.Upper.CosetTile
import Q484.Scales.PhysicalLimit

namespace Q484.Upper
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout Q484.Scales Filter
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem boxScaleInput {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ)
    {n₀ : ℕ} (hw : 0 < n₀) {η : ℝ} (hη : 0 < η) (C c z : ℝ) (hz : 0 ≤ z) {E : ℝ} (hE : 10 ≤ E) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let A := auxU k (m i)
      ∀ (σ Ξ X D₀ κ W : Type) [Fintype σ] [DecidableEq σ]
        (g m₀ J d₀ N : ℕ) (full : Finset σ) (q : Fin n₀ → ℕ)
        [Fintype X] [DecidableEq X] [Fintype D₀] [DecidableEq D₀]
        [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
        [∀ j, NeZero (N * q j)] (u : BoxInputs Ξ X D₀ κ W g m₀ J d₀ N full q)
        (U : Fin k → ℕ) (V : ↥full → Fin n₀ → ℕ)
        (a : ℝ) {b : ℕ} (v : Fin n₀ → Fin b → ℤ),
        (∀ l s r w e, (u.x l s r w e).natAbs ≤ ∏ t, U t) →
        (∀ w e j t, (u.Δ w e j t).natAbs ≤ V j t) →
        N = (m i)^k → q = sideMultiplier (fun j => ‖v j‖) (D i) (a*k) η →
        (∀ t, (U t : ℝ) ≤ (m i : ℝ) * (D i : ℝ)^a * R^C) →
        (Fintype.card κ : ℝ) ≤ R^c →
        (∀ j t, (V j t : ℝ) ≤ ‖v t‖) →
        2 ≤ A → full.card ≤ A → 1 + n₀ ≤ A^500 →
        (∀ t, v t ≠ 0) → 0 ≤ a →
        (D i : ℝ)^(η + a*k*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤ (d₀ : ℝ) →
        ∀ P : ℝ, 0 ≤ P →
        (∀ w e j, j ∈ fullᶜ → ‖u.proper w e j‖ ≤ P) →
        (∀ w e p, (u.scalar w e p).re = 0) →
        (Fintype.card D₀ : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((m i : ℝ) * R ^ z) →
        (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        ((∏ t, U t : ℕ) : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        (N : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        P ≤ (2 : ℝ) ^ (R ^ z) →
        (full.card : ℝ) ≤ (m i : ℝ) * R ^ z →
        ((fullᶜ).card : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        (g : ℝ) ≤ R ^ z →
        (J : ℝ) ≤ (m i : ℝ) * R ^ z →
        (∀ ξ L, u.letter ξ = .inl L → ∀ i₁ j₁, ‖L i₁ j₁‖ ≤ (2 : ℝ) ^ ((m i : ℝ) * R ^ z)) →
        full.card ≤ m i → m₀ ≤ (m i)^2 → 0 < Fintype.card X → Fintype.card X ≤ 2^((m i)^4) →
        u.L₀ ≤ 2^((m i)^4) → (2:ℝ)^(-(m i:ℝ)^4)/3 ≤ u.ε →
        u.a₁ ≤ 2^((m i)^4) → u.b₁ ≤ 2^((m i)^4) →
        ∀ L : ℝ, Real.exp L ≤ (D i:ℝ)^((η/4)*(full.card:ℝ)) →
        let V₀ := A * ((waveIndices (gridY (m i))).card + 1)
        let I₀ := ↥full → Fin (tileRows d₀ (∏ j, q j))
        ∃ fee : ℕ,
          u.bound ≤ (2:ℝ)^((m i:ℝ)^E) ∧
          (∀ j a i' l, ‖u.M j a i' l‖ ≤ (2 : ℝ) ^ ((m i : ℝ) * R ^ (3*z+1))) ∧
          (∀ j, u.cost j ≤ fee) ∧
          2*Real.exp L*(V₀:ℝ)^1000 ≤ Fintype.card I₀ ∧
          (∏ j, q j) * full.card * 2 * V₀^1000 ≤ d₀ ∧
          (fee:ℝ)*R^3 ≤ Fintype.card X := by
  filter_upwards [boxScaledBounds h k hw hη C c z hz, h.coset_tile k hw hη,
    h.m_top.eventually (eventually_ge_atTop 4)] with i hsc htile hm
  intro R A σ Ξ X D₀ κ W _ _ g m₀ J d₀ N full q _ _ _ _ _ _ _ _ _ _ u U V a b v
    hU hV hN hq hu hb hv ha hf hd hx ht budget P hP hp hs hD hW hκ hB hN' hP' hf' hg hk hJ hleft
    hfull hm₀ hX hX' hl hε ha₁ hb₁ L hL V₀ I₀
  obtain ⟨hM,hcost⟩ := hsc σ Ξ X D₀ κ W g m₀ J d₀ N full q u U V a v hU hV hN hq hu
    hb hv ha hf hd hx ht budget P hP hp hs hD hW hκ hB hN' hP' hf' hg hk hJ hleft
  have hrow := htile v d₀ (a*k) full hx (by positivity) budget ⟨u.j₀.val,u.j₀.property⟩ hf
  rw [← hq] at hrow
  have hR : 0 < R := smoothR_pos (m i)
  refine ⟨⌊(Fintype.card X : ℝ) / R^3⌋₊,boxBoundPoly u hm hm₀ hfull hE hl hε ha₁ hb₁ hX hX',hM,hcost,?_,hrow.1,?_⟩
  · rw [mul_right_comm]
    have cap := (mul_le_mul_of_nonneg_left hL (by positivity : (0:ℝ) ≤ 2*(V₀:ℝ)^1000)).trans hrow.2
    simpa only [I₀, Fintype.card_fun] using cap
  · exact (le_div_iff₀ (by positivity : (0:ℝ) < R^3)).mp (Nat.floor_le (by positivity))

end Q484.Upper


