import Q484.OneEquation.ShiftAt
namespace Q484.OneEquation
open Q484.NodeVary
open Q484.General Q484.Upper Q484.Readout Asymptotics Q484.MovingCompare
open Q484.Scales Q484.Stopping Q484.Main Q484.Criterion Filter Finset Module MvPolynomial
open scoped Classical
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

open Q484.CompareFull Q484.Spectral Q484.Perimeter Q484.TraceNext Q484.OnePlaceFull Q484.TraceComplex Q484.ExtensionsFull Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Smooth Q484.Corners Q484.Compression
theorem graph_moving {k d₀ : ℕ} {e : Fin d₀} {h : Fin d₀ → ℂ}
    {p b d : ℕ} {j q : ℕ → ℕ} {P : ℕ → Finset ℕ} [∀ r, ∀ l : ↥(P r), Fact l.val.Prime]
    (sel : ∀ᶠ r in atTop, Q484.General.DenseSelectedAt (fun _ => e) (fun x => ∏ j, h (x j))
      (symmetryForms (Fin d₀) (k+1)) (k+1) p b d r (j r) (q r) (P r))
    (scale : PaperScale (fun r => sampledIndex (Q484.General.stageSystem (fun x => ∏ i, h (x i))
        (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)) (P r) (q r))
        (fun r => degree b r (j r)))
    (hk : 2 ≤ k+1)
    (ef : ℕ) (z : ℝ) (hz : 41 ≤ z)
    (targets : Set ImageTarget) (data : ∀ T ∈ targets, Q484.Tensor.ProbeTargetData T)
    (ext : ∀ T ∈ targets, T.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (Q484.Tensor.probeEuclideanTarget cost).ordinary)
    (power : ℕ) (E₁ c₁ K₁ C₁ : ℝ)
    (hE₁ : 2*(2*(z+1)+1) ≤ E₁) (hc₁ : ((2*(k+1+65):ℕ):ℝ) ≤ c₁)
    (hzc₁ : 10*c₁ ≤ z) (hC₁ : 0 ≤ C₁)
    (u T₁ A₁ C₂ : ℝ) (hT₁ : 49 ≤ T₁) (hu : 1 ≤ u) (huz : u+2 ≤ z)
    {K : Type} [Field K] [NumberField K] :
    ∀ {E : ℕ → Type} [∀ r, Field (E r)] [∀ r, NumberField (E r)]
    [∀ r, Algebra K (E r)] [∀ r, IsScalarTower ℚ K (E r)]
    [∀ r, FiniteDimensional K (E r)] [∀ r, IsGalois K (E r)]
    [∀ r, Fintype (E r ≃ₐ[K] E r)],
    let F := fun r => Q484.General.stageSystem (fun x => ∏ i, h (x i)) (symmetryForms (Fin d₀) (k+1)) d (level b d) (cutoff b) r (j r)

    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) ((Fin (k+1) → (Fin d₀)) → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (hcpl : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), (E r ≃ₐ[K] E r) →*
        (((Fin (k+1) → (Fin d₀)) → ZMod p.val) ≃ₗ[ZMod p.val] ((Fin (k+1) → (Fin d₀)) → ZMod p.val))),
      (let m := fun r => sampledIndex (F r) (P r) (q r)
       let N := fun r => (m r)^(k+1)
       ∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ g : (E r ≃ₐ[K] E r) → (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ,
          (∀ γ l v, residueMap (Fin (k+1) → Fin d₀) (hdv l)
            (Q484.Tensor.tensorRelabel (k+1) (g γ) v) =
              ρ r l γ (residueMap (Fin (k+1) → Fin d₀) (hdv l) v)) ∧
          let S := samplingSubgroup (fun _ => e) (P r) haux hdv
            (fun l => pulledGraph (hcpl r l) (z l))
          ShiftAt K (E r) (k+1) d₀ (m r) (degree b r (j r):ℝ) ef power E₁ K₁ C₁ u T₁ A₁ C₂ S g h) →
       let m := fun r => sampledIndex (F r) (P r) (q r)
       let N := fun r => (m r)^(k+1)
       ∀ᶠ r in atTop, ∀ [NeZero (N r)] (haux : q r ∣ N r)
        (hdv : ∀ l : ↥(P r), l.val ∣ N r)
        (z : ∀ l : ↥(P r), B r l →ₗ[ZMod l.val] W r l),
        ∃ g : (E r ≃ₐ[K] E r) → (Matrix (Fin d₀) (Fin d₀) (ZMod (N r)))ˣ,
          (∀ γ l v, residueMap (Fin (k+1) → Fin d₀) (hdv l)
            (Q484.Tensor.tensorRelabel (k+1) (g γ) v) =
              ρ r l γ (residueMap (Fin (k+1) → Fin d₀) (hdv l) v)) ∧
          let S := samplingSubgroup (fun _ => e) (P r) haux hdv
            (fun l => pulledGraph (hcpl r l) (z l))
          ((univ.filter (fun γ : (E r ≃ₐ[K] E r) => γ ≠ 1 ∧ moving (m := m r) S g h
            (degree b r (j r) : ℝ) (1/2) γ)).card : ℝ) <
            (degree b r (j r) : ℝ)^(-exponent d₀ (k+1)) * (Module.finrank ℚ (E r) : ℝ) := by
  intro E _ _ _ _ _ _ _ F W B _ hcpl ρ shifts m N
  have count := shift_count scale.m_top (tendsto_natCast_atTop_atTop.comp scale.D_top)
    scale.log_R scale.log_D hk (Fin.pos e) ef z targets data ext flux seed power E₁ c₁ K₁ C₁
      (1/2) (by norm_num) hz hE₁ hc₁ hzc₁ hC₁ (k+1) u T₁ A₁ C₂ hT₁ hu huz
  filter_upwards [sel, shifts, count] with r hs hr est
  intro nz haux hdv z
  obtain ⟨g,hg,shift⟩ := hr haux hdv z
  let S := samplingSubgroup (fun _ => e) (P r) haux hdv (fun l => pulledGraph (hcpl r l) (z l))
  obtain ⟨idx,_,bound⟩ := graph_samples hs.sampling haux hdv (B r) (hcpl r) z
  exact ⟨g,hg,est S g h idx bound shift⟩

#print axioms graph_moving
end Q484.OneEquation
