import Q484.General.SectionRank

namespace Q484.General
open Q484.Stopping Q484.Scales Q484.Upper Q484.Main Filter Module
open scoped Classical

theorem filtered_section_budget (l : Filter ℕ) (hl : l ≤ atTop) {κ : Type} [Fintype κ] [DecidableEq κ]
    (φ : (κ → ℚ) →ₗ[ℚ] ℚ) (Φ : (κ → ℂ) →L[ℂ] ℂ)
    (compatible : ∀ x : κ → ℚ, φ x = 0 → Φ (fun i => (x i : ℂ)) = 0)
    (h : κ → ℂ) (S : (κ → ℂ) →L[ℂ] (κ → ℂ)) (hne : Φ (S h) ≠ 0)
    (e : κ) (initial : Set (κ → ℤ))
    {p k b d : ℕ} (hb : 0 < b) (hd : d = Fintype.card κ)
    {j q : ℕ → ℕ}
    (hN : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop)
    (P : ℕ → Finset ℕ) [∀ r, ∀ p : ↥(P r), Fact p.val.Prime]
    (sel : ∀ᶠ r in atTop, DenseSelectedAt e h initial k p b d r (j r) (q r) (P r))
    (stable : ∀ᶠ r in l,
      let F := Q484.General.stageSystem h initial d (level b d) (cutoff b) r (j r)
      ∀ x ∈ equationSpace ℂ F, S x ∈ equationSpace ℂ F) :
    ∀ᶠ r in l,
      let F := Q484.General.stageSystem h initial d (level b d) (cutoff b) r (j r)
      let U := equationSpace ℚ F ⊓ LinearMap.ker φ
      finrank ℚ U < finrank ℚ (equationSpace ℚ F) ∧
      (∃ m : ℕ, ∃ B : Module.Basis (Fin m) ℤ (rationalLattice U),
        (∀ i y, |(B i : κ → ℤ) y| ≤ (2:ℤ)^Scales.count b r (j r)) ∧
        U = Submodule.span ℚ (Set.range fun i => fun y => ((B i : κ → ℤ) y : ℚ))) ∧
      ∀ {N : ℕ} [NeZero N] (hqN : q r ∣ N) (hdiv : ∀ l : ↥(P r), l.val ∣ N)
        {G : Type} [Group G]
        (B : ∀ l : ↥(P r), Submodule (ZMod l.val) (κ → ZMod l.val))
        (hB : ∀ l : ↥(P r), IsCompl (reducedEquationLattice l.val F) (B l))
        (σ : G →* CoordinateAut κ N) (g : G)
        (z : ∀ l : ↥(P r), B l →ₗ[ZMod l.val] reducedEquationLattice l.val F)
        (D : ℕ), D ≤ (∏ l ∈ P r, l) →
        FrequencyBudget ((samplingSubgroup e (P r) hqN hdiv (fun l => pulledGraph (hB l) (z l))).map
          (σ g).toAddEquiv.toAddMonoidHom)
          ((rationalLattice U).toAddSubgroup.map (reduceIntegral N)) D := by
  filter_upwards [sel.filter_mono hl, stable, (section_basis hb hd φ).filter_mono hl,
    (hN.eventually (eventual_section_rank φ Φ compatible h S hne)).filter_mono hl] with r hr hs hbase hrank
  intro F U
  have hlt := hrank F hs hr.close
  refine ⟨hlt, hbase (j r) F hr.rows, ?_⟩
  intro N _ hqN hdiv G _ B hB σ g z D hD
  exact rational_smaller_budget e (P r) hqN hdiv F B hB σ g z U hlt D hD

end Q484.General
