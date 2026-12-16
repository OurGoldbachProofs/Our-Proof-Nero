import Q484.HeightGrid.MarkProductIntegral

namespace Q484.HeightGrid
open MvPolynomial
open scoped Classical
noncomputable section
variable {I J F K A : Type} [Field F] [NormedField K] {T : A → Type}

def MarkSeries.sum (s : Finset A) (P : ∀ a, MarkSeries I J F (T a)) :
    MarkSeries I J F (Σ a, T a) where
  terms h := s.sigma fun a => (P a).terms h
  jet h b := (P b.1).jet h b.2
  index h b := (P b.1).index h b.2

theorem MarkSeries.sum_layer (s : Finset A) (P : ∀ a, MarkSeries I J F (T a))
    (c : I → F) (h : ℕ) :
    (MarkSeries.sum s P).layer c h = ∑ a ∈ s, (P a).layer c h := by
  unfold MarkSeries.layer markedLayer
  simp only [MarkSeries.sum, Finset.sum_sigma]

theorem MarkSeries.sum_hasSum (s : Finset A) (P : ∀ a, MarkSeries I J F (T a))
    (c : I → F) (φ : MvPolynomial (MarkParam I J) F →+* K) (x : A → K)
    (hp : ∀ a ∈ s, HasSum (fun i => φ ((P a).layer c i)) (x a)) :
    HasSum (fun i => φ ((MarkSeries.sum s P).layer c i)) (∑ a ∈ s, x a) := by
  simp only [MarkSeries.sum_layer, map_sum]
  exact hasSum_sum (s := s) hp

theorem MarkSeries.sum_degree (s : Finset A) (P : ∀ a, MarkSeries I J F (T a))
    {h d : ℕ} (hp : ∀ a ∈ s, ∀ b ∈ (P a).terms h, ((P a).jet h b).totalDegree ≤ d)
    (b : Σ a, T a) (hb : b ∈ (MarkSeries.sum s P).terms h) :
    ((MarkSeries.sum s P).jet h b).totalDegree ≤ d := by
  obtain ⟨ha,ht⟩ := Finset.mem_sigma.mp hb
  exact hp b.1 ha b.2 ht

theorem MarkSeries.sum_gauss (s : Finset A) (P : ∀ a, MarkSeries I J F (T a))
    (φ : MvPolynomial (MarkParam I J) F →+* K) (R : MarkParam I J → ℝ)
    {h : ℕ} {B : ℝ}
    (hp : ∀ a ∈ s, ∀ b ∈ (P a).terms h, ‖φ ((P a).jet h b)‖ *
      ∏ j, R ((P a).index h b j) ≤ B)
    (b : Σ a, T a) (hb : b ∈ (MarkSeries.sum s P).terms h) :
    ‖φ ((MarkSeries.sum s P).jet h b)‖ * ∏ j, R ((MarkSeries.sum s P).index h b j) ≤ B := by
  obtain ⟨ha,ht⟩ := Finset.mem_sigma.mp hb
  exact hp b.1 ha b.2 ht

theorem MarkSeries.layerIntegral.sum (s : Finset A) (P : ∀ a, MarkSeries I J F (T a))
    {c : I → F} {base N factor cut d p : ℕ}
    (hp : ∀ a ∈ s, (P a).layerIntegral c base N factor cut d p) :
    (MarkSeries.sum s P).layerIntegral c base N factor cut d p := by
  intro h hh b hb
  obtain ⟨ha,ht⟩ := Finset.mem_sigma.mp hb
  exact hp b.1 ha h hh b.2 ht

end
end Q484.HeightGrid
