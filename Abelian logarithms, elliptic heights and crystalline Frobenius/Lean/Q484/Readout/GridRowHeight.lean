import Q484.Readout.RowFiniteIdeal
import Q484.Readout.RowHeightEquiv
import Q484.Smooth.Principal

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Readout
open Q484.Geometry Q484.Smooth Q484.Local NumberField

theorem gridRowHeight {K L : Type} [Field K] [Field L] [NumberField L] [Algebra K L]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {n N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total} (C : RegularChart E.total base ρ)
    (Q : fieldRows E.total L) (label : (Fin n → ZMod N) →+ fieldRows E.total L)
    {H : ℝ} (hH : 0 ≤ H)
    (hg : ∀ x (hx : chartKeep C Q label x),
      ∃ (f : FinitePlace L → ℝ) (a : InfinitePlace L → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ w, 0 ≤ a w) ∧
      (∀ v : FinitePlace L, ∀ j u,
        v (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j)) ≤ Real.exp (f v)) ∧
      (∀ w : InfinitePlace L, ∀ j u,
        ‖w.embedding (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j))‖ ≤ Real.exp (a w)) ∧
      ∀ s, coefficientCost s f a ≤ H * (1 + Real.log N)) :
    ∃ (I : FullGrid (Fin n) N → Ideal (𝓞 L)) (a : FullGrid (Fin n) N → InfinitePlace L → ℝ),
      (∀ x, I x ≠ ⊥) ∧ (∀ x, normalizedLogNorm (I x) ≤ H * (1 + Real.log N) + Real.log N) ∧
      (∀ x, chartKeep C Q label x → IdealClears (I x) ((x.1.val : L) / N)) ∧
      (∀ x (hx : chartKeep C Q label x) j u, IdealClears (I x)
        (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j))) ∧
      (∀ x w, 0 ≤ a x w) ∧
      (∀ x, coefficientCost ∅ (fun _ => 0) (a x) ≤ H * (1 + Real.log N)) ∧
      ∀ x (w : InfinitePlace L), rowHeight C Q label x w.embedding ≤ 2 * Real.exp (a x w) := by
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hn' := Real.log_nonneg (show (1 : ℝ) ≤ N by exact_mod_cast (show 1 ≤ N from hn))
  have hall (x : FullGrid (Fin n) N) :
      ∃ (f : FinitePlace L → ℝ) (a : InfinitePlace L → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ w, 0 ≤ a w) ∧
      (∀ (hx : chartKeep C Q label x) (v : FinitePlace L) j u,
        v (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j)) ≤ Real.exp (f v)) ∧
      (∀ (hx : chartKeep C Q label x) (w : InfinitePlace L) j u,
        ‖w.embedding (sectionValue C.U (C.coord u) (gridBlock Q label x j).toMul.left (hx j))‖ ≤ Real.exp (a w)) ∧
      ∀ s, coefficientCost s f a ≤ H * (1 + Real.log N) := by
    by_cases h : chartKeep C Q label x
    · obtain ⟨f,a,hf,ha,hv,hw,hc⟩ := hg x h
      exact ⟨f,a,hf,ha,fun _ => hv,fun _ => hw,hc⟩
    · refine ⟨fun _ => 0,fun _ => 0,fun _ => le_rfl,fun _ => le_rfl,
        fun hx => (h hx).elim,fun hx => (h hx).elim,?_⟩
      intro s
      simpa [coefficientCost] using (show 0 ≤ H * (1 + Real.log N) by positivity)
  choose f a hf ha hv hw hc using hall
  obtain ⟨D,hd,hcost,clear⟩ := rowFiniteIdeals f a (fun _ => H * (1 + Real.log N)) hf ha hc
  have hN : Ideal.span {(N : 𝓞 L)} ≠ ⊥ := natCast_span_ne_bot hn
  refine ⟨fun x => D x * Ideal.span {(N : 𝓞 L)},a,fun x => mul_ne_zero (hd x) hN,?_,?_,?_,ha,?_,?_⟩
  · intro x
    have hm : normalizedLogNorm (D x * Ideal.span {(N : 𝓞 L)}) =
        normalizedLogNorm (D x) + normalizedLogNorm (Ideal.span {(N : 𝓞 L)}) := by
      unfold normalizedLogNorm
      rw [map_mul, Nat.cast_mul, Real.log_mul
        (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (hd x)))
        (Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hN)), add_div]
    rw [hm, normalizedLogNorm_natCast]
    exact add_le_add (hcost x) le_rfl
  · intro x _
    apply IdealClears.restrict (D := Ideal.span {(N : 𝓞 L)}) _ Ideal.mul_le_right
    apply idealClears_natCast
    rw [div_eq_mul_inv, mul_comm (N : L), mul_assoc, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), mul_one]
    let S := (integralClosure ℤ L).toSubring
    have h : x.1.val • (1 : L) ∈ S := S.toAddSubgroup.nsmul_mem S.one_mem x.1.val
    rw [nsmul_eq_mul, mul_one] at h
    exact h
  · intro x hx j u
    exact (clear x _ (fun v => hv x hx v j u)).restrict Ideal.mul_le_left
  · intro x
    simpa only [coefficientCost, Finset.sum_empty] using hc x ∅
  · intro x w
    have h := Real.one_le_exp_iff.mpr (ha x w)
    apply rowHeight_le
    · linarith
    · intro hx j u
      exact (hw x hx w j u).trans (by linarith)

end Q484.Readout


