import SymAverageFactorCoset
import SymAverageFactorPre
import SymAverageFactorPowers
import SymAverageFactorEmbed
import SymAverageWeakKoop
open MeasureTheory Filter Topology
namespace Sym.Average
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem kronecker [TopologicalSpace.SeparableSpace (Lp ℂ 2 μ)]
    (T : ℤ → Ω → Ω) (hT : ∀ n, MeasurePreserving (T n) μ μ)
    (grp : ∀ i j x, T i (T j x) = T (i+j) x) (idT : ∀ x, T 0 x = x)
    (he : Ergodic (T 1) μ) :
    ∃ (ι : Type) (_ : Countable ι) (K : AddSubgroup (ι → AddCircle (1:ℝ)))
      (_ : CompactSpace K) (a : K) (z : Ω → K),
      DenseRange (fun n : ℤ => n • a) ∧ Measurable z ∧
      (∀ n : ℤ, ∀ᵐ x ∂μ, z (T n x) = z x + n • a) ∧ Measure.IsAddHaarMeasure (μ.map z) ∧
      (∃ e : K →+ (ℕ → AddCircle (1:ℝ)), Continuous e ∧ Function.Injective e) ∧
      ∀ (U : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ), (∀ f, ∀ᵐ x ∂μ, U f x = f (T 1 x)) →
      ∀ c : ℂ, ∀ f, U f = c • f → ∃ b : K → ℂ, Continuous b ∧ ∀ᵐ x ∂μ, f x = b (z x) := by
  obtain ⟨U,hU,_⟩ := koop T hT grp idT
  have act : ∀ f, ∀ᵐ x ∂μ, U f x = f (T 1 x) := by simpa using hU 1
  obtain ⟨ι,hi,a,z,hz,step,eig⟩ := eigen_pre he U act
  obtain ⟨K,compact,α,w,b,hd,mw,hw,haar,eq⟩ := coset_factor he hz step
  refine ⟨ι,hi,K,compact,α,w,hd,mw,ae_all_iff.mp (rotation_powers T hT grp idT hw),haar,?_,?_⟩
  · obtain ⟨e,ce,ie⟩ := countable_torus_embedding ι
    exact ⟨e.comp K.subtype,ce.comp continuous_subtype_val,ie.comp Subtype.val_injective⟩
  intro V hV c f hf
  have same : U f = V f := by
    apply Lp.ext
    filter_upwards [act f,hV f] with x hx hy
    exact hx.trans hy.symm
  obtain ⟨g,cg,eg⟩ := eig c f (same.trans hf)
  refine ⟨fun k => g (b + k.val), cg.comp (continuous_const.add continuous_subtype_val),?_⟩
  filter_upwards [eg,eq] with x ex hx
  rw [ex,hx]
#print axioms kronecker
end Sym.Average
