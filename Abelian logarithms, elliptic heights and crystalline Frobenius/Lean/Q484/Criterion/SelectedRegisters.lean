import Q484.Criterion.OrbitRegisters
import Q484.Stopping.SelectedSection
import Q484.Stopping.SectionComplex
import Q484.Stopping.SelectedBudget

namespace Q484.Criterion
open Q484.Stopping Q484.Main Q484.Readout Q484.Scales Q484.Upper Q484.Compression Filter Module
open scoped Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

theorem selectedRegisters {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p b d : ℕ}
    (hb : 0 < b) (hdim : d = Fintype.card (Fin k → Letter ι))
    (φ : (TensorWord ι k → ℚ) →ₗ[ℚ] ℚ) (Φ : (TensorWord ι k → ℂ) →ₗ[ℂ] ℂ)
    (hφ : ∀ x : TensorWord ι k → ℚ, φ x = 0 → Φ (fun i => (x i : ℂ)) = 0)
    {j q : ℕ → ℕ}
    (hs : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) :
    ∀ᶠ r in atTop,
      let F := stageSystem k τ U v d (level b d) (cutoff b) r (j r)
      let P := primeWindowSet (window b r (j r))
      let m := sampledIndex F P (q r)
      let N := m ^ k
      let e : Fin k → Letter ι := fun _ => Sum.inl ()
      let V := equationSpace ℚ F ⊓ LinearMap.ker φ
      0 < N ∧ ∃ (hqN : q r ∣ N) (hd : ∀ l : ↥P, l.val ∣ N),
      ∀ [NeZero N], ∃ w : ℕ, ∃ B : Module.Basis (Fin w) ℤ (rationalLattice V),
        (∀ i y, |(B i : TensorWord ι k → ℤ) y| ≤ (2:ℤ)^Scales.count b r (j r)) ∧
        V = Submodule.span ℚ (Set.range fun i => fun y => ((B i : TensorWord ι k → ℤ) y : ℚ)) ∧
        ∃ A : Matrix (TensorWord ι k) (Fin w) ℤ, ∃ D : Matrix (Fin w) (TensorWord ι k) ℤ,
        (∀ i l, A i l = (B l).val i) ∧ D * A = 1 ∧
        Function.LeftInverse (ColumnMap N D) (ColumnMap N A) ∧
        ∀ (G : Type) [Group G]
          (C : ∀ l : ↥P, Submodule (ZMod l.val) (TensorWord ι k → ZMod l.val))
          (h : ∀ l : ↥P, IsCompl (reducedEquationLattice l.val F) (C l))
          (σ : G →* CoordinateAut (TensorWord ι k) N) (g : G)
          (z : ∀ l : ↥P, C l →ₗ[ZMod l.val] reducedEquationLattice l.val F),
          let S := samplingSubgroup e P hqN hd (fun l => pulledGraph (h l) (z l))
          let Y := S.map (σ g).toAddEquiv.toAddMonoidHom
          let f := ColumnMap N A
          let T := (Y ⊓ f.range).comap Y.subtype
          let idx := (Y ⊔ f.range).index
          S.index = m ∧ ¬ p ∣ m ∧ (∀ [Fintype S], sampledBounds (sample k τ U v) m k N S) ∧
          ((∃ x ∈ equationSpace ℂ F, Φ x ≠ 0) →
            Y.index = m ∧ FrequencyBudget Y f.range (degree b r (j r)) ∧
            degree b r (j r) ≤ idx ∧
            m * Nat.card (Y.comap f) = idx * N ^ Fintype.card (Fin w) ∧
            Nat.card (Y ⧸ T) * (idx * N ^ w) = N ^ Fintype.card (TensorWord ι k) ∧
            ∃ E : S ≃ (Y ⧸ T) × (Y.comap f), ∀ x : S,
              ColumnMap N D (σ g x.val) = ColumnMap N D (cosetRep T (E x).1).val + (E x).2.val) := by
  filter_upwards [hs, selected_smaller_budget hb hs, selected_section_basis τ U v hb hdim φ]
    with r hr hbudget hsection
  intro F P m N e V
  obtain ⟨hN,hqN,hd,hfreq⟩ := hbudget
  obtain ⟨_,_,_,_,_,_,_,_,hS⟩ := hr.sampling
  refine ⟨hN,hqN,hd,?_⟩
  intro instN
  obtain ⟨w,B,hB,hspan⟩ := hsection (j r)
  obtain ⟨A,D,hA,hD,hleft,horbit⟩ := orbitRegisters (N := N) V B
  refine ⟨w,B,hB,hspan,A,D,hA,hD,hleft,?_⟩
  intro G instG C h σ g z S Y f T idx
  obtain ⟨hi,hp,hbounds⟩ := hS (fun l => pulledGraph (h l) (z l))
    (fun l => pulledGraph_complement (h l) (z l))
  exact ⟨hi,hp,fun [instS : Fintype S] => @hbounds instN instS,fun hdim' =>
    horbit S (σ g).toAddEquiv m (degree b r (j r)) hi (hfreq G C h σ g z V (section_dimension_complex F φ Φ hφ hdim'))⟩

end Q484.Criterion
