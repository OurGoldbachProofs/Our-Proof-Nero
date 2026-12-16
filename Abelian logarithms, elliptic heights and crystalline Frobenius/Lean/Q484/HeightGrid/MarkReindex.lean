import Q484.HeightGrid.MarkWord

namespace Q484.HeightGrid
open MvPolynomial
open scoped Classical
noncomputable section

variable {I J F A : Type} [Field F] {T : A → Type}

def MarkSeries.tagEmbedding (T : A → Type) (a : A) : T a ↪ (Σ b, T b) :=
  ⟨fun x => ⟨a,x⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

def MarkSeries.tagged (P : ∀ a, MarkSeries I J F (T a)) (a : A) :
    MarkSeries I J F (Σ b, T b) where
  terms h := ((P a).terms h).map (MarkSeries.tagEmbedding T a)
  jet h b := (P b.1).jet h b.2
  index h b := (P b.1).index h b.2

theorem MarkSeries.tagged_layer (P : ∀ a, MarkSeries I J F (T a)) (a : A)
    (c : I → F) (h : ℕ) :
    (MarkSeries.tagged P a).layer c h = (P a).layer c h := by
  unfold MarkSeries.layer markedLayer
  simp only [MarkSeries.tagged, Finset.sum_map]
  rfl

theorem MarkSeries.tagged_degree (P : ∀ a, MarkSeries I J F (T a)) (a : A)
    {h d : ℕ} (hp : ∀ b ∈ (P a).terms h, ((P a).jet h b).totalDegree ≤ d) :
    ∀ b ∈ (MarkSeries.tagged P a).terms h,
      ((MarkSeries.tagged P a).jet h b).totalDegree ≤ d := by
  intro b hb
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hb
  exact hp t ht

theorem MarkSeries.tagged_gauss {K : Type} [NormedField K]
    (P : ∀ a, MarkSeries I J F (T a)) (a : A)
    (φ : MvPolynomial (MarkParam I J) F →+* K) (R : MarkParam I J → ℝ)
    {h : ℕ} {B : ℝ}
    (hp : ∀ b ∈ (P a).terms h, ‖φ ((P a).jet h b)‖ * ∏ j, R ((P a).index h b j) ≤ B) :
    ∀ b ∈ (MarkSeries.tagged P a).terms h, ‖φ ((MarkSeries.tagged P a).jet h b)‖ *
      ∏ j, R ((MarkSeries.tagged P a).index h b j) ≤ B := by
  intro b hb
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hb
  exact hp t ht

theorem MarkSeries.tagged_integral [NumberField F]
    (P : ∀ a, MarkSeries I J F (T a)) (a : A)
    {c : I → F} {base N factor cut d p : ℕ}
    (hp : (P a).layerIntegral c base N factor cut d p) :
    (MarkSeries.tagged P a).layerIntegral c base N factor cut d p := by
  intro h hh b hb
  obtain ⟨t,ht,rfl⟩ := Finset.mem_map.mp hb
  exact hp h hh t ht

set_option maxHeartbeats 1000000 in
theorem MatrixExpansion.uniform {V W X Y : Type} [NumberField F]
    (places : Finset V) (c : I → F) (K : ↥places → Type) [∀ v, NormedField (K v)]
    (φ : ∀ v, MvPolynomial (MarkParam I J) F →+* K v)
    (R : ↥places → MarkParam I J → ℝ)
    {base N factor cut deg jet : ℕ} {B : ℝ}
    (M : ∀ v : ↥places, W → Matrix X Y (K v))
    (hp : ∀ v w, MatrixExpansion c (φ v) (R v) base N factor cut deg jet B (M v w)) :
    ∃ U : Type, ∃ P : V → X → Y → W → MarkSeries I J F U,
      (∀ (v : ↥places) i j w, HasSum (fun h => φ v ((P v.val i j w).layer c h)) (M v w i j)) ∧
      (∀ (v : ↥places) i j w h, ‖φ v ((P v.val i j w).layer c h)‖ ≤ B * (1/2 : ℝ)^h) ∧
      (∀ (v : ↥places) i j w h, ∀ t ∈ (P v.val i j w).terms h,
        ‖φ v ((P v.val i j w).jet h t)‖ * ∏ l, R v ((P v.val i j w).index h t l) ≤ B) ∧
      (∀ v ∈ places, ∀ i j w h, h ≤ cut → ∀ t ∈ (P v i j w).terms h,
        ((P v i j w).jet h t).totalDegree ≤ deg) ∧
      (∀ v ∈ places, ∀ i j w, (P v i j w).layerIntegral c base N factor cut deg jet) := by
  choose T Q hs hQ hg hd hi using hp
  let U := fun a : ↥places × W => T a.1 a.2
  let S := fun i j (a : ↥places × W) => Q a.1 a.2 i j
  let P := fun (v : V) i j (w : W) =>
    if hv : v ∈ places then MarkSeries.tagged (T := U) (S i j) (⟨v,hv⟩,w)
    else MarkSeries.sum (T := U) ∅ (S i j)
  have hP (v : ↥places) (i : X) (j : Y) (w : W) :
      P v.val i j w = MarkSeries.tagged (T := U) (S i j) (v,w) := by
    simp only [P, dite_eq_left v.property]
  refine ⟨Σ a, U a, P, ?_, ?_, ?_, ?_, ?_⟩
  · intro v i j w
    simp only [hP, MarkSeries.tagged_layer]
    exact hs v w i j
  · intro v i j w h
    rw [hP, MarkSeries.tagged_layer]
    exact hQ v w i j h
  · intro v i j w h
    rw [hP]
    exact MarkSeries.tagged_gauss (T := U) (S i j) (v,w) (φ v) (R v) (hg v w i j h)
  · intro v hv i j w h hh
    rw [hP ⟨v,hv⟩]
    exact MarkSeries.tagged_degree (T := U) (S i j) (⟨v,hv⟩,w) (hd ⟨v,hv⟩ w i j h hh)
  · intro v hv i j w
    rw [hP ⟨v,hv⟩]
    exact MarkSeries.tagged_integral (T := U) (S i j) (⟨v,hv⟩,w) (hi ⟨v,hv⟩ w i j)

end
end Q484.HeightGrid
