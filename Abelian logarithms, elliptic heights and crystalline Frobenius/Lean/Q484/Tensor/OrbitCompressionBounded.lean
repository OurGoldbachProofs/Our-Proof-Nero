import Q484.Tensor.OrbitSelection
import Q484.Compression.OrbitPerturb

namespace Q484.Tensor
open Q484.Upper Q484.Smooth Q484.Compression Q484.Quant Q484.Spectral
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
variable {K F : Type} [Field K] [NumberField K] [Field F] [NumberField F]
    [Algebra F K] [IsScalarTower ℚ F K] {s d : ℕ} {L S X : Type}
    [Fintype X] [DecidableEq X]

theorem orbitCompressionBounded {H A I D : Type} [Fintype H] [DecidableEq H]
    [Fintype A] [DecidableEq A] [Fintype I] [DecidableEq I]
    (τ : K →ₐ[ℚ] ℂ) (good : (K ≃ₐ[F] K) → Prop)
    (Z : D → Matrix X X K) (digit : L → List D)
    (terms : S → List (K × List L))
    (corr : S → Matrix X X K) (word : (Fin s → Fin 2) → List S)
    (out : Matrix (ChainEnd s d) X K) (input : Matrix X (ChainEnd s d) K)
    (U E ε : (K ≃ₐ[F] K) → D → Matrix X X ℂ)
    (M : (K ≃ₐ[F] K) → D → A → Matrix H H ℂ)
    (cost : (K ≃ₐ[F] K) → D → ℕ)
    (B α B₀ δ R P C T loss precision : ℝ)
    (hB : 1 ≤ B₀ + δ) (hd : 0 ≤ δ) (hp : 0 ≤ P) (hc : 0 ≤ C)
    (hB' : 1 ≤ B) (ha : 0 ≤ α)
    (hδ : ∀ l, (Fintype.card X : ℝ)^(digit l).length * ((digit l).length + 1 : ℕ) *
      B^(digit l).length * α ≤ δ)
    (split : ∀ g, g ≠ 1 → good g → ∀ l, ∀ a ∈ digit l,
      (Z a).map (orbitEmbedding τ g) = U g a + E g a + ε g a ∧
      ∀ j k, ‖U g a j k‖ ≤ B ∧ ‖U g a j k + ε g a j k‖ ≤ B ∧ ‖ε g a j k‖ ≤ α)
    (bound : ℝ)
    (grid : ∀ g, g ≠ 1 → good g →
      ∃ i : Matrix ((H × A) × I) X ℂ, ∃ p : Matrix X ((H × A) × I) ℂ, p * i = 1 ∧
      (∀ a b, ‖i a b‖ ≤ bound) ∧ (∀ a b, ‖p a b‖ ≤ bound) ∧
      ∀ w : List D, (i * (w.map (U g)).prod * p -
        repeatedBlock I (Matrix.blockDiagonal (fun a => (w.map fun l => M g l a).prod))).rank ≤
        (if w.isEmpty then Fintype.card ((H × A) × I) - Fintype.card X else 0) +
          (w.map (cost g)).sum) :
    let letters := fun l => ((digit l).map Z).prod
    ∀
    (hb : ∀ (σ : K →+* ℂ) l j k, ‖σ (letters l j k)‖ ≤ B₀)
    (hT : ∀ (σ : K →+* ℂ) a j k, ‖σ (corr a j k)‖ ≤ T)
    (hR : P * (B₀ + δ) + T ≤ R)
    (ho : ∀ (σ : K →+* ℂ) a b, ‖σ (out a b)‖ ≤ R)
    (hi : ∀ (σ : K →+* ℂ) a b, ‖σ (input a b)‖ ≤ R)
    (hs : ∀ (σ : K →+* ℂ) a, stationCost (Fintype.card X) (B₀ + δ)
      ((terms a).map fun c => (σ c.1, c.2)) ≤ P)
    (hw : ∀ w, (Fintype.card X : ℝ) * R *
      ((Fintype.card X : ℝ) ^ (word w).length * ((word w).length + 1 : ℕ) *
        R ^ (word w).length) * P ≤ C)
    (hcost : (Fintype.card (Entry s d) : ℝ) * C ≤ (2 : ℝ) ^ loss)
    (hprec : δ * (2 : ℝ)^loss ≤ (2 : ℝ)^(-precision)),
    ∃ V : (K ≃ₐ[F] K) → L → Matrix X X ℂ,
      (∀ g, ¬ (g ≠ 1 ∧ good g) → ∀ l, V g l = (letters l).map (orbitEmbedding τ g)) ∧
      ∀ g, g ≠ 1 → good g →
        (∀ l j k, ‖V g l j k‖ ≤ B₀ + δ) ∧
        Nonempty (ChainData τ g (fieldArray letters terms corr word out input)
          (orbitSelectionModel τ terms corr word out input V g) precision) ∧
        ∃ i : Matrix ((H × A) × I) X ℂ, ∃ p : Matrix X ((H × A) × I) ℂ, p * i = 1 ∧
        (∀ a b, ‖i a b‖ ≤ bound) ∧ (∀ a b, ‖p a b‖ ≤ bound) ∧
        ∀ l, (i * V g l * p - repeatedBlock I (Matrix.blockDiagonal
          (fun a => ((digit l).map fun j => M g j a).prod))).rank ≤
          ((digit l).map fun j => (E g j).rank).sum +
            ((if (digit l).isEmpty then Fintype.card ((H × A) × I) - Fintype.card X else 0) +
              ((digit l).map (cost g)).sum) := by
  intro letters hb hT hR ho hi hs hw hcost hprec
  let ideal := fun g l => ((digit l).map (U g)).prod
  let ρ := fun g l => ((digit l).map fun j => (E g j).rank).sum
  have sel (g : K ≃ₐ[F] K) (hne : g ≠ 1) (hg : good g) (l : L) :
      ∃ W : Matrix X X ℂ, (ideal g l - W).rank ≤ ρ g l ∧
        ∀ j k, ‖W j k - orbitEmbedding τ g (letters l j k)‖ ≤ δ := by
    have h := split g hne hg l
    obtain ⟨W,hr,he⟩ := orbitWordSelection (orbitEmbedding τ g).toRingHom Z
      (U g) (E g) (ε g) (digit l) B α hB' ha (fun a ha => (h a ha).1)
      (fun a ha j k => ((h a ha).2 j k).1)
      (fun a ha j k => ((h a ha).2 j k).2.1)
      (fun a ha j k => ((h a ha).2 j k).2.2)
    exact ⟨W,hr,fun j k => (he j k).trans (hδ l)⟩
  classical
  let V := fun g l => if h : g ≠ 1 ∧ good g then (sel g h.1 h.2 l).choose
    else (letters l).map (orbitEmbedding τ g)
  refine ⟨V,fun g h l => by simp only [V, dite_eq_right h],?_⟩
  intro g hne hg
  let σ := (orbitEmbedding τ g).toRingHom
  have spec (l : L) : (ideal g l - V g l).rank ≤ ρ g l ∧
      ∀ j k, ‖V g l j k - orbitEmbedding τ g (letters l j k)‖ ≤ δ := by
    simp only [V, dite_eq_left (show g ≠ 1 ∧ good g from ⟨hne,hg⟩)]
    exact (sel g hne hg l).choose_spec
  have hV (l : L) (j k : X) : ‖V g l j k‖ ≤ B₀ + δ := by
    have ht := norm_add_le (σ (letters l j k)) (V g l j k - σ (letters l j k))
    rw [add_comm (σ (letters l j k)), sub_add_cancel] at ht
    exact ht.trans (add_le_add (hb σ l j k) ((spec l).2 j k))
  obtain ⟨i,p,hip,hbi,hbp,hg'⟩ := grid g hne hg
  refine ⟨hV,⟨fieldModel τ g letters terms corr word out input (V g) i p hip
    (fun l a => ((digit l).map fun j => M g j a).prod) (B₀+δ) R P C T δ 0 0 loss precision
    hB (by simpa using hd) hp hc ?_ (hT σ) hR (ho σ) (hi σ) (hs σ) hw hcost
    (by simpa using hprec)⟩,i,p,hip,hbi,hbp,?_⟩
  · intro l j k
    refine ⟨(hb σ l j k).trans (le_add_of_nonneg_right hd),hV l j k,?_⟩
    rw [norm_sub_rev]
    simpa using (spec l).2 j k
  · intro l
    exact (orbit_perturb i p (U g)
      (fun w => repeatedBlock I (Matrix.blockDiagonal (fun a => (w.map fun j => M g j a).prod)))
      (cost g) hg' (V g l) (digit l)).trans (Nat.add_le_add (spec l).1 le_rfl)

end Q484.Tensor
