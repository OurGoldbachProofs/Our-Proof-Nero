import Q484.Tensor.ProbeOriginalGrid

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor Real
open scoped Classical
noncomputable section

set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

/-- Appendix B.1 for uniform image bounds. No metric probes are needed
when the same four estimates hold on every admissible image. -/
theorem uniform_grid_bound {S J : Type} [Fintype S] [Nontrivial S] [Fintype J]
    (p : S → ℝ × ℝ) (hp : Function.Injective p)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nonempty)
    (D : S → Type) [∀ i, Fintype (D i)] (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (ok : ProbeImage → Prop) (net : ProbeNetworkLaw ok)
    (M χ L : ℝ) (hM : 0 ≤ M) (hχ : 0 ≤ χ) (hL : 0 ≤ L) (hq : 0 < q) :
    let Y := originalIndicator support A D read
    (∀ f, ok f →
      f.cost S p D (fun i => (Z i : ℂ)) ≤ M ∧
      f.cost S p D (fun i => ((Y-Z-G) i : ℂ)) ≤ χ ∧
      f.cost S p D (fun i => (G i : ℂ)) ≤ χ ∧
      f.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
        (fullDiagonal Set.univ (ZMod 2)) ≤ L) →
    let ρ := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2 + (b : ℝ) / (b + (q : ℝ))
    ρ ≤ 2/3 →
    (∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)) ≤
      M + ρ * χ + L * patternEntropy ρ := by
  intro Y test ρ hr
  letI : ProbeMeshInput := ⟨@probeMeshSample⟩
  let e := Fintype.equivFin S
  let x := p ∘ e.symm
  let idx : ↥(∅ : Finset (ℝ × ℝ)) ↪ Fin (Fintype.card S) :=
    ⟨fun i => False.elim (Finset.notMem_empty _ i.property),
      fun i _ _ => False.elim (Finset.notMem_empty _ i.property)⟩
  have hx (i : ↥(∅ : Finset (ℝ × ℝ))) : x (idx i) = i.val :=
    False.elim (Finset.notMem_empty _ i.property)
  have he (i : S) : x (e.toEmbedding i) = p i := by simp [x]
  let w := ∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)
  let α := log (1+3*(frob (Y-Z-G) / frob Y)) / log 2
  let β := (b : ℝ) / (b + (q : ℝ))
  have herr : 0 ≤ frob (Y-Z-G) / frob Y := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hα : 0 ≤ α := div_nonneg
    (log_nonneg (le_add_of_nonneg_right (mul_nonneg (by norm_num) herr)))
    (log_nonneg (by norm_num))
  have hβ : 0 ≤ β := by unfold β; positivity
  have hB : M ≤ M + χ := le_add_of_nonneg_right hχ
  have comp : (1-ρ)*(w-M) ≤ ρ*((M+χ)-w) + L*patternEntropy ρ := by
    apply planarGridComparison w M (M+χ) L α β hM hB hL hα hβ hr
    intro η hη
    refine ⟨probeWeight ∅ 0 cartesianLength, by simp [probeWeight], ?_⟩
    intro l u hl hu _
    refine probeOriginalPlanar p x 0 ∅ 0 idx e.toEmbedding (hp.comp e.symm.injective)
      hx he support A ha hs D read Z G b q hZ hG ok net w M (M+χ) L η l u
      hM hB hL hη (hα.trans hl.le) (hβ.trans hu.le) rfl hq hu herr hl ?_
    intro f hf loss
    obtain ⟨hz,he',hg,hs'⟩ := test f hf
    have hloss : loss = 0 := by simp [loss, probeWeight]
    simp only [hloss, add_zero]
    have hcost : χ ≤ M + χ + η := (le_add_of_nonneg_left hM).trans
      (le_add_of_nonneg_right hη.le)
    exact ⟨le_rfl, hz.trans (le_add_of_nonneg_right hη.le), he'.trans hcost,
      hg.trans hcost, hs'.trans (le_add_of_nonneg_right hη.le)⟩
  change w ≤ M + ρ * χ + L * patternEntropy ρ
  linarith only [comp]

end
end Q484.Perimeter
