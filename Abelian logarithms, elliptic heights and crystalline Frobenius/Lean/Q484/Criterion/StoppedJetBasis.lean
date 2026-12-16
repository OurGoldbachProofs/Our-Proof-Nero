import Q484.Criterion.SectionSpan
import Q484.Stopping.SelectedSection

namespace Q484.Criterion
open Q484.Readout Q484.Stopping Q484.Main Q484.Scales Module Filter MvPolynomial
open scoped Classical

theorem span_rat_to_complex {κ I : Type} (x : I → κ → ℚ)
    {y : κ → ℚ} (hy : y ∈ Submodule.span ℚ (Set.range x)) :
    (fun i => (y i : ℂ)) ∈ Submodule.span ℂ (Set.range fun j i => (x j i : ℂ)) := by
  induction hy using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨j,rfl⟩ := hy
    exact Submodule.subset_span ⟨j,rfl⟩
  | zero =>
    simp only [Pi.zero_apply, Rat.cast_zero]
    exact Submodule.zero_mem _
  | add a b _ _ ha hb =>
    have he : (fun i => ((a + b) i : ℂ)) = (fun i => (a i : ℂ)) + (fun i => (b i : ℂ)) := by
      funext i
      simp only [Pi.add_apply, Rat.cast_add]
    rw [he]
    exact Submodule.add_mem _ ha hb
  | smul a b _ hb =>
    have he : (fun i => ((a • b) i : ℂ)) = (a : ℂ) • (fun i => (b i : ℂ)) := by
      funext i
      simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul]
    rw [he]
    exact Submodule.smul_mem _ _ hb

theorem section_to_basis {σ : Type} [Fintype σ] {k n : ℕ}
    (F : Set ((Fin k → σ) → ℤ)) (c : (Fin k → σ) → ℚ)
    (B : Fin n → (Fin k → σ) → ℤ)
    (hs : equationSpace ℚ F ⊓ LinearMap.ker (rationalFunctional ℚ c) =
      Submodule.span ℚ (Set.range fun t y => ((B t y) : ℚ)))
    (z : (Fin k → σ) → ℂ) (hz : z ∈ equationSpace ℂ F)
    (hz' : continuousRationalFunctional ℂ c z = 0) :
    z ∈ Submodule.span ℂ (Set.range fun t y => ((B t y) : ℂ)) := by
  have hm : z ∈ equationSpace ℂ F ⊓
      LinearMap.ker (continuousRationalFunctional ℂ c).toLinearMap := ⟨hz,hz'⟩
  rw [rational_section_complexify] at hm
  refine (Submodule.span_le.mpr ?_) hm
  rintro _ ⟨y,hy,rfl⟩
  have hv := span_rat_to_complex (fun t i => ((B t i) : ℚ)) (y := y) (hs.le hy)
  simp only [Rat.cast_intCast] at hv
  exact hv

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

def HasJetBasis {k : ℕ} (τ : ℂ) (U : Matrix ι ι ℂ) (f : MvPolynomial ι ℚ)
    (a : ι → ℤ) (V : Submodule ℚ (TensorWord ι k → ℚ)) (bits m D : ℕ) : Prop :=
      ∃ n : ℕ, ∃ B : Module.Basis (Fin n) ℤ (rationalLattice V),
        (∀ i y, |(B i : TensorWord ι k → ℤ) y| ≤ (2:ℤ)^bits) ∧
        (∀ L : ℕ, L ≤ m^D → ∀ i : Option (ι → Fin L),
          ∃ z ∈ Submodule.span ℂ (Set.range fun t y => ((B t : TensorWord ι k → ℤ) y : ℂ)),
            ‖gridJet k τ U f a i - z‖ ≤ ((2:ℝ)^(m^4))⁻¹)

theorem stopped_jet_basis {k : ℕ} {τ : ℂ} (hτ : τ ≠ 0)
    (U : Matrix ι ι ℂ) (v : ι → ℂ) (f : MvPolynomial ι ℚ) (a : ι → ℤ)
    (c : (Fin k → Letter ι) → ℚ) (scalar : ℂ) (hc : scalar ≠ 0)
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (read : ∀ x, continuousRationalFunctional ℂ c (sample k τ U x) = scalar * aeval x f)
    (D : ℕ) {p b d : ℕ} (hb : 0 < b) (hd : d = Fintype.card (Fin k → Letter ι))
    {j q : ℕ → ℕ}
    (hN : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop)
    (h : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) :
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let W := fun r => equationSpace ℂ (F r)
    (∀ᶠ r in atTop, ∀ z ∈ W r, ∀ x : ι → ℂ, tensorShear k x z ∈ W r) →
    ∀ᶠ r in atTop,
      let m := sampledIndex (F r) (P r) (q r)
      let V : Submodule ℚ (TensorWord ι k → ℚ) := equationSpace ℚ (F r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      finrank ℚ V < finrank ℚ (equationSpace ℚ (F r)) ∧
      HasJetBasis τ U f a V (Scales.count b r (j r)) m D := by
  intro F P W stable
  have near := selected_sections hτ U v f a (continuousRationalFunctional ℂ c)
    scalar hc ha read D hN h stable
  filter_upwards [near, selected_section_basis τ U v hb hd (rationalFunctional ℚ c)] with r hr hB
  intro m V
  refine And.intro (rational_section_rank (F r) c hr.1) ?_
  unfold HasJetBasis
  have hbasis := hB (j r)
  apply Exists.elim hbasis
  intro n hn
  apply Exists.elim hn
  intro B hboth
  refine Exists.intro n (Exists.intro B (And.intro hboth.1 ?_))
  intro L hl i
  obtain ⟨y,hy,hzero,he⟩ := hr.2 L hl
  refine ⟨y i, ?_, he i⟩
  exact section_to_basis (F r) c (fun t => (B t : TensorWord ι k → ℤ))
    hboth.2 (y i) (hy i) (hzero i)

end Q484.Criterion

