import Q484.Perimeter.Planar

namespace Q484.Perimeter
open Q484.Spectral
open scoped Classical
noncomputable section
variable {Δ Δ' : Set (ℝ × ℝ) → ℝ}
    (eq : ∀ s : Set (ℝ × ℝ), s.Finite → Δ' s = Δ s)

include eq

def reprice (G : WholePlane Δ) : WholePlane Δ' where
  atSites S _ p hp ap := G.atSites S p hp ((eq _ (Set.finite_range p)) ▸ ap)
  adjoin := by
    intro S T _ _ p q hp hq ap aq e D _ one V hv
    have ap' : 0 < Δ (Set.range p) := (eq _ (Set.finite_range p)) ▸ ap
    have aq' : 0 < Δ (Set.range q) := (eq _ (Set.finite_range q)) ▸ aq
    have h := G.adjoin S T p q hp hq ap' aq' e D one V hv
    rw [← eq _ (Set.finite_range q), ← eq _ (Set.finite_range p)] at h
    exact h

theorem reprice_diagonals (G : WholePlane Δ) (diag : G.diagonals) :
    (reprice eq G).diagonals := by
  intro S inst dec p hp ap I hi D f n
  have ap' : 0 < Δ (Set.range p) := (eq _ (Set.finite_range p)) ▸ ap
  have h := diag S p hp ap' I hi D
  rw [← eq _ (Set.finite_range p), ← eq _ ((Set.toFinite I).image p)] at h
  exact h

theorem reprice_support (G : WholePlane Δ) (support : G.supportLaw) :
    (reprice eq G).supportLaw := by
  intro S I _ _ p _ q hq aq ap D _ T
  have aq' : 0 < Δ (Set.range q) := (eq _ (Set.finite_range q)) ▸ aq
  have ap' : 0 < Δ (Set.range (fun x : ↥(Set.range p) => q x.val)) :=
    (eq _ (Set.finite_range (fun x : ↥(Set.range p) => q x.val))) ▸ ap
  have h := support S I p q hq aq' ap' D T
  rw [← eq _ (Set.finite_range q), ← eq _
    (Set.finite_range (fun x : ↥(Set.range p) => q x.val))] at h
  exact h

theorem reprice_comparison {Γ : Type*} (G : Γ → WholePlane Δ) (cmp : fullComparison G) :
    fullComparison (fun γ => reprice eq (G γ)) := by
  intro S _ p hp ap D _ ι _ e J _ support anchor A _ positive read Y hY
  have ap' : 0 < Δ (Set.range p) := (eq _ (Set.finite_range p)) ▸ ap
  have h := cmp S p hp ap' D ι e J support anchor A positive read Y hY
  rw [← eq _ (Set.finite_range p)] at h
  exact h

omit eq in
def planar_from_original {Γ : Type*} [Nonempty Γ]
    (G : Γ → WholePlane Δ) (shared : ∀ γ, (G γ).diagonals)
    (empty : Δ ∅ = 0)
    (pos : ∀ t : Set (ℝ × ℝ), t.Finite → t.Nontrivial → 0 < Δ t)
    (pair : ∀ a b, Δ {a,b} = cartesianLength a b)
    (support : ∀ γ, (G γ).supportLaw)
    (comparison : fullComparison G) : PlanarInput Γ := by
  let γ := Classical.arbitrary Γ
  have h := perimeter_from_diagonals (G γ) (shared γ) pos pair
  have e (s : Set (ℝ × ℝ)) (hs : s.Finite) : finiteHullExtension Δ s = Δ s := by
    rcases s.eq_empty_or_nonempty with rfl | hn
    · exact (finiteHullExtension_empty Δ).trans empty.symm
    · exact finiteHullExtension_eq Δ h.hull s hs hn
  exact h.planar (fun i => reprice e (G i))
    (fun i => reprice_diagonals e _ (shared i))
    (fun i => reprice_support e _ (support i)) (reprice_comparison e G comparison)

end
end Q484.Perimeter

#print axioms Q484.Perimeter.planar_from_original
