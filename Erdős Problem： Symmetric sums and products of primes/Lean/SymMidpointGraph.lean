import Mathlib
open MeasureTheory Filter Set
namespace Sym.Midpoint
variable {Ω K : Type*} [MeasurableSpace Ω] [MeasurableSpace K] {P : Measure Ω} {μ : Measure K}
    {f : Ω → ℝ} {E : Set Ω} {z : Ω → K} {q : Set Ω → K → ℝ} {M : ℝ}

theorem graph (hf : Measurable f) (he : MeasurableSet E)
    (hz : MeasurePreserving z P μ) (hq : ∀ A, MeasurableSet A → Measurable (q A))
    (hm : ∀ x ∈ E, |f x| ≤ M)
    (pos : ∀ A, MeasurableSet A → ∀ᵐ x ∂P, x ∈ A → 0 < q A (z x))
    (sep : ∀ c : ℚ, ∀ᵐ y ∂μ, q (E ∩ {x | (c:ℝ) < f x}) y * q (E ∩ {x | f x < (c:ℝ)}) y = 0) :
    ∃ φ : K → ℝ, Measurable φ ∧ ∀ᵐ x ∂P, x ∈ E → f x = φ (z x) := by
  classical
  have high (c : ℚ) := he.inter (measurableSet_lt (measurable_const (a := (c : ℝ))) hf)
  have low (c : ℚ) := he.inter (measurableSet_lt hf (measurable_const (a := (c : ℝ))))
  let u (c : ℚ) (y : K) : ℝ :=
    if 0 < q (E ∩ {x | (c : ℝ) < f x}) y then min M c else -M
  have bd (y : K) : BddAbove (range fun c => u c y) := by
    refine ⟨|M|, ?_⟩
    rintro _ ⟨c,rfl⟩
    change u c y ≤ |M|
    unfold u
    split
    · exact (min_le_left _ _).trans (le_abs_self M)
    · exact neg_le_abs M
  refine ⟨fun y => ⨆ c : ℚ, u c y, ?_, ?_⟩
  · apply Measurable.iSup
    intro c
    exact Measurable.ite (measurableSet_lt measurable_const (hq _ (high c))) measurable_const measurable_const
  filter_upwards [ae_all_iff.mpr (fun c : ℚ => pos _ (high c)),
    ae_all_iff.mpr (fun c : ℚ => pos _ (low c)),
    hz.quasiMeasurePreserving.ae (ae_all_iff.mpr sep)] with x hi lo hs hx
  apply le_antisymm
  · by_contra! h
    obtain ⟨c,hc,cf⟩ := exists_rat_btwn h
    apply hc.not_ge
    have hcu : u c (z x) = c := by
      unfold u
      rw [ite_eq_left (hi c ⟨hx,cf⟩), min_eq_right (cf.le.trans (abs_le.mp (hm x hx)).2)]
    exact hcu ▸ le_ciSup (bd (z x)) c
  · apply ciSup_le
    intro c
    unfold u
    split
    · next hp =>
      apply (min_le_right _ _).trans
      by_contra! h
      exact (mul_pos hp (lo c ⟨hx,h⟩)).ne' (hs c)
    · exact (abs_le.mp (hm x hx)).1

theorem graph_set {φ : K → ℝ} (he : MeasurableSet E) (hf : Measurable f)
    (hz : Measurable z) (hφ : Measurable φ) (eq : ∀ᵐ x ∂P, x ∈ E → f x = φ (z x)) :
    ∃ E' : Set Ω, MeasurableSet E' ∧ E' ⊆ E ∧ E' =ᵐ[P] E ∧ ∀ x ∈ E', f x = φ (z x) := by
  refine ⟨E ∩ {x | f x = φ (z x)}, he.inter (measurableSet_eq_fun hf (hφ.comp hz)),
    inter_subset_left, ?_, fun _ hx => hx.2⟩
  filter_upwards [eq] with x hx
  exact ⟨fun h => h.1, fun h => ⟨h,hx h⟩⟩

#print axioms graph
#print axioms graph_set
end Sym.Midpoint
