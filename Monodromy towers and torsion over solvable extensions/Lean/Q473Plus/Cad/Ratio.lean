import Mathlib

open MeasureTheory Set

namespace Q473Plus.Cad

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- Counting a finite union of fibres of a homogeneous quotient. -/
theorem fibre_mass {X : Type*} (μ : Measure G) (q : G → X)
    (hm : ∀ x, MeasurableSet {g | q g = x})
    (m : ENNReal) (he : ∀ x, μ {g | q g = x} = m) (F : Finset X) :
    μ {g | q g ∈ F} = F.card * m := by
  classical
  have h : {g | q g ∈ F} = ⋃ x ∈ F, {g | q g = x} := by
    ext g
    simp
  rw [h]
  have hd : (F : Set X).PairwiseDisjoint (fun x => {g | q g = x}) := by
    intro x _ y _ hne
    exact disjoint_left.mpr fun g hx hy => hne ((show q g = x from hx).symm.trans hy)
  rw [measure_biUnion_finset hd (fun x _ => hm x)]
  simp [he, nsmul_eq_mul]

/-- Left invariance and transitivity give equal mass to every sheet. -/
theorem sheet_mass (μ : Measure G) (H : Subgroup G)
    (hi : ∀ a : G, ∀ S : Set G, μ ((fun x => a * x) ⁻¹' S) = μ S)
    (q : G ⧸ H) :
    μ {g : G | (QuotientGroup.mk g : G ⧸ H) = q} = μ (H : Set G) := by
  rw [← QuotientGroup.out_eq' q]
  have he : {g : G | (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk q.out} =
      (fun g : G => q.out⁻¹ * g) ⁻¹' (H : Set G) := by
    ext g
    change (QuotientGroup.mk g : G ⧸ H) = QuotientGroup.mk q.out ↔ q.out⁻¹ * g ∈ H
    rw [eq_comm, QuotientGroup.eq]
  rw [he, hi]

theorem sheet_ratio (μ : Measure G) [IsProbabilityMeasure μ]
    (H : Subgroup G) [Fintype (G ⧸ H)] (γ : G)
    (hi : ∀ a : G, ∀ S : Set G, μ ((fun x => a * x) ⁻¹' S) = μ S)
    (hm : ∀ q : G ⧸ H, MeasurableSet {g : G | (QuotientGroup.mk g : G ⧸ H) = q})
    (F : Finset (G ⧸ H)) (hf : ∀ q, q ∈ F ↔ γ • q = q) :
    μ {g : G | g⁻¹ * γ * g ∈ H} =
      (F.card : ENNReal) / (Fintype.card (G ⧸ H) : ENNReal) := by
  classical
  have mass := fibre_mass μ (fun g : G => (QuotientGroup.mk g : G ⧸ H)) hm
    (μ (H : Set G)) (sheet_mass μ H hi)
  have hall := mass Finset.univ
  simp only [Finset.mem_univ, ofPred_true, measure_univ, Finset.card_univ] at hall
  have hset : {g : G | g⁻¹ * γ * g ∈ H} =
      {g : G | (QuotientGroup.mk g : G ⧸ H) ∈ F} := by
    ext g
    simp only [mem_ofPred_eq, hf]
    change g⁻¹ * γ * g ∈ H ↔ (QuotientGroup.mk (γ * g) : G ⧸ H) = QuotientGroup.mk g
    rw [eq_comm, QuotientGroup.eq, mul_assoc]
  rw [hset, mass]
  have hn : (Fintype.card (G ⧸ H) : ENNReal) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  apply (ENNReal.eq_div_iff hn (ENNReal.natCast_ne_top _)).2
  rw [mul_left_comm, ← hall, mul_one]

end Q473Plus.Cad
