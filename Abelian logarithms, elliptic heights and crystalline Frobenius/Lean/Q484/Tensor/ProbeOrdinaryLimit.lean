import Q484.Spectral.OrdinarySystem

namespace Q484.Tensor
open Q484.Spectral Q484.Criterion Filter Topology
open scoped Classical

variable {α : Type*} {S : Type} [Fintype S]

noncomputable def probeOrdinaryLimit (U : Ultrafilter α) (Q : α → OrdinarySystem S)
    (v : ∀ (D : S → Type) [∀ i, Fintype (D i)], ((∀ i, D i) → ℂ) → ℝ)
    (h : ∀ (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ),
      Tendsto (fun a => (Q a).value D V) (U : Filter α) (𝓝 (v D V))) :
    OrdinarySystem S where
  value := v
  nonneg := by
    intro D inst V
    exact ge_of_tendsto (h D V) (.of_forall fun a => (Q a).nonneg D V)
  unit c hc := by
    have hu := h (fun _ => Unit) (fun _ => c)
    simp only [fun a => (Q a).unit c hc] at hu
    exact tendsto_nhds_unique hu tendsto_const_nhds
  mono := by
    intro D E instD instE M V
    exact le_of_tendsto_of_tendsto (h D (contractSites M V)) (h E V)
      (.of_forall fun a => (Q a).mono D E M V)
  add := by
    intro D instD J instJ V
    have ha := h (fun i => J × D i) (blockTensor V)
    simp only [fun a => (Q a).add D J V] at ha
    have hs (t : Finset J) :
        Tendsto (fun a => ∑ j ∈ t, (Q a).value D (V j)) (U : Filter α)
          (𝓝 (∑ j ∈ t, v D (V j))) := by
      induction t using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | @insert j t hj ih =>
        simp only [Finset.sum_insert hj]
        exact (h D (V j)).add ih
    exact tendsto_nhds_unique ha (hs Finset.univ)
  mult := by
    intro J instJ decJ D instD V
    have hm := h (fun i => ∀ j, D j i) (siteProduct V)
    simp only [fun a => (Q a).mult J D V] at hm
    have hp (t : Finset J) :
        Tendsto (fun a => ∏ j ∈ t, (Q a).value (D j) (V j)) (U : Filter α)
          (𝓝 (∏ j ∈ t, v (D j) (V j))) := by
      induction t using Finset.induction_on with
      | empty => simp only [Finset.prod_empty]; exact tendsto_const_nhds
      | @insert j t hj ih =>
        simp only [Finset.prod_insert hj]
        exact (h (D j) (V j)).mul ih
    exact tendsto_nhds_unique hm (hp Finset.univ)

end Q484.Tensor
