import Q484.Tensor.ProbeOriginalPlanar
import Q484.Tensor.ProbeOriginalWeight
import Q484.Tensor.ProbeEnvelopeGrid

namespace Q484.Tensor
open Q484.Spectral Real
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 4096

theorem probeOriginalGridOfMesh
    [ProbeMeshInput] {Γ : Type*} [Nonempty Γ] {Δ : Set (ℝ × ℝ) → ℝ}
    (ok : ProbeImage → Prop) (G : Γ → WholePlane Δ) (h : ProbeImageAxioms ok G)
    (shared : ∀ γ, (G γ).diagonals)
    (metric : ∀ (S : Type) [Fintype S] (p : S → ℝ × ℝ)
      (hp : Function.Injective p) (ap : 0 < Δ (Set.range p)) (γ : Γ),
      wireMetric ((G γ).atSites S p hp ap) p (Δ (Set.range p)))
    (net : ProbeNetworkLaw ok)
    (agree : ∀ s : Set (ℝ × ℝ), s.Finite → s.Nonempty → Δ s = δ s) :
    productGridSamples G := by
  intro S _ p hp ap D _ J _ support hs A _ ha read
  letI : ∀ j, Nonempty (A j) := fun j => Fintype.card_pos_iff.mp (ha j)
  letI : ∀ i, Nonempty (D i) := fun i =>
    ⟨(read i).symm (fun j _ => Classical.arbitrary (A j))⟩
  let K := fun γ => (G γ).atSites S p hp ap
  obtain ⟨o⟩ := (K (Classical.arbitrary Γ)).nonempty
  letI : Nontrivial S := by
    by_contra hn
    haveI : Subsingleton S := not_nontrivial_iff_subsingleton.mp hn
    have hr : Set.range p = {p o} := by
      ext y
      constructor
      · rintro ⟨i,rfl⟩
        exact congrArg p (Subsingleton.elim i o)
      · rintro (rfl : y = p o)
        exact ⟨o,rfl⟩
    have hz := agree {p o} (Set.finite_singleton _) (Set.singleton_nonempty _)
    rw [hr,hz] at ap
    simp [δ,width] at ap
  let Y := originalIndicator support A D read
  let P := ordinaryEnvelope K (Δ (Set.range p)) D
  have hw : (∑ j, (log (Fintype.card (A j)) / log 2) * δ (p '' support j)) = P Y := by
    refine Eq.trans ?_ (probeOriginalWeight G shared S p hp ap D J support hs A ha read).symm
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [agree _ ((Set.toFinite (support j)).image p) ((hs j).image p)]
  change gridSamples Y P (siteDiameter p) (Δ (Set.range p))
  intro Z B b q hq hz hZ hB α β χ gap _ η hη
  have hm : 0 ≤ P Z := ordinaryEnvelope_nonneg K _ ap.le D Z hz
  have hupp : P Y ≤ χ := ordinaryEnvelope_upper K p _ ap.le (metric S p hp ap) D Y
  have hχ : 0 ≤ χ := hm.trans (gap.le.trans hupp)
  obtain ⟨s,n,r,idx,x,e,hxi,hx,he,hW,test⟩ :=
    probeEnvelopeGrid ok G h shared p hp ap 0 (metric S p hp ap) D Y Z (Y-Z-B) B hz gap η hη
  refine ⟨probeWeight s n cartesianLength,hW,?_⟩
  intro l u hl hu _
  have herr : 0 ≤ frob (Y-Z-B) / frob Y := div_nonneg (sqrt_nonneg _) (sqrt_nonneg _)
  have hα : 0 ≤ α := div_nonneg
    (log_nonneg (le_add_of_nonneg_right (mul_nonneg (by norm_num) herr)))
    (log_nonneg (by norm_num))
  have hβ : 0 ≤ β := by unfold β; positivity
  exact probeOriginalPlanar p x 0 s n idx.toEmbedding e hxi hx he support A ha hs
    D read Z B b q hZ hB ok net (P Y) (P Z) (P Y + χ) (Δ (Set.range p)) η l u
    hm (gap.le.trans (le_add_of_nonneg_right hχ)) ap.le hη (hα.trans hl.le)
    (hβ.trans hu.le) hw hq hu herr hl test

end
end Q484.Tensor

