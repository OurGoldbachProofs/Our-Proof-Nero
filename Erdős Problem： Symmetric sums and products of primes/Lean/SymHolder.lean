import SymHolderRange
import SymHolderBack
open MeasureTheory Filter Set Metric
open scoped Topology ENNReal
namespace SymHolder
variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]

theorem holder (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsAddHaarMeasure]
    (ι : K →+ (ℕ → AddCircle (1:ℝ))) (hc : Continuous ι) (hi : Function.Injective ι)
    {α : K} (hd : DenseRange fun n : ℤ => n • α)
    {S W : Set K} {φ : K → ℝ} {M : ℝ}
    (hs : MeasurableSet S) (hp : 0 < μ S) (hf : Measurable φ) (bound : ∀ x ∈ S, |φ x| ≤ M)
    (hw : W ∈ 𝓝 (0:K))
    (mid : ∀ h ∈ W, ∀ᵐ x ∂μ, x ∈ S → x-h ∈ S → x+h ∈ S → φ (x-h) + φ (x+h) ≤ 2 * φ x) :
    ∃ (d L : ℕ) (π : K →+ (Fin d → AddCircle (1:ℝ))) (B : Set K),
      MeasurableSet B ∧ B ⊆ S ∧ 0 < μ B ∧ ∀ x ∈ B, ∀ y ∈ B, ∀ s : ℕ,
      dist (π x) (π y) < ((2:ℝ)⁻¹)^((s+1)*L) → |φ x - φ y| < ((2:ℝ)⁻¹)^s := by
  obtain ⟨m,π,pc,r,rp,sub,thick⟩ := projection μ ι hc hi hs hp.ne' hw
  have closed : IsClosed (π.ker : Set K) := isClosed_eq pc continuous_const
  letI : CompactSpace π.ker := isCompact_iff_compactSpace.mp closed.isCompact
  obtain ⟨ν,hv,hhaar⟩ := kernel_haar π pc
  obtain ⟨A,ma,sa,pa,pl⟩ := plateau (ν := ν) hs hf
    ⟨-M,fun x hx => (abs_le.mp (bound x hx)).1⟩
    (fun h => mid h (sub (by
      change dist (π h) 0 < r
      rw [show π h = 0 from h.property,dist_self]
      exact rp))) (thick ν hv hhaar)
  obtain ⟨B,b,cb,_,pb,cont,_,plate⟩ := descend μ π pc ν hs hf ma sa pa pl
  have cr : Continuous π.rangeRestrict := pc.subtype_mk _
  have ca := cb.image cr
  have pos : μ.map π.rangeRestrict (π.rangeRestrict '' B) ≠ 0 := by
    rw [Measure.map_apply cr.measurable ca.measurableSet]
    exact ne_of_gt ((pos_iff_ne_zero.mpr pb).trans_le (measure_mono (subset_preimage_image _ _)))
  obtain ⟨D,md,sd,pd,L,hl⟩ := range_reg μ π pc hd ca pos cont rp
    (fun h hh => projected μ π pc ν hs hf ca.measurableSet cont plate h (mid h (sub hh)))
  obtain ⟨C,mc,sc,pC,eq⟩ := back μ π pc ν hs hf ca.measurableSet cont plate sd md (pos_iff_ne_zero.mpr pd)
  refine ⟨m,L,π,C,mc,sc,pC,?_⟩
  intro x hx y hy s h
  rw [(eq x hx).2,(eq y hy).2]
  exact hl _ (eq x hx).1 _ (eq y hy).1 s h
#print axioms holder
end SymHolder
