import Q484.Tensor.ProbeGlobalLimit
import Q484.Tensor.ProbeLimitNormal
import Q484.Tensor.ProbeFlatModel
import Q484.Spectral.TargetPullback

namespace Q484.Tensor
open Q484.Spectral Filter Topology Real
open scoped Classical
noncomputable section

theorem probeLimitOrdinary {α : Type*} (T : α → ImageTarget) (a : α → ℝ)
    (p : ∀ i, ℝ × ℝ → (T i).Y) (U : Ultrafilter α)
    (ha : ∀ i, 0 < a i)
    (short : ∀ i x y, a i * (T i).dist (p i x) (p i y) ≤ cartesianLength x y)
    (ord : ∀ i, (T i).ordinary)
    (hd : ∀ x y, Tendsto (fun i => a i * (T i).dist (p i x) (p i y))
      (U : Filter α) (𝓝 (cartesianLength x y))) :
    (probeEuclideanTarget (probePriceLimit T a p U)).ordinary := by
  have hc := probePriceLimit_tendsto T a p U ha short ord
  refine ⟨fun _ _ => Real.sqrt_nonneg _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    change cartesianLength x x = 0
    simp [cartesianLength]
  · intro S _ x D _
    refine tendsto_nhds_unique (hc S x D 0) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => ?_))
    exact ((congrArg (a i * ·) ((ord i).zero S (p i ∘ x) D)).trans (mul_zero _)).symm
  · intro S _ y D _ V hv
    refine tendsto_nhds_unique (hc S (fun _ => y) D V) (tendsto_const_nhds.congr'
      (Eventually.of_forall fun i => ?_))
    exact ((congrArg (a i * ·) ((ord i).collapse S (p i y) D V hv)).trans
      (mul_zero _)).symm
  · intro S _ x y D _ V hv
    refine le_of_tendsto_of_tendsto (hc S y D V)
      ((hc S x D V).add tendsto_const_nhds) (Eventually.of_forall fun i => ?_)
    obtain ⟨f,hf⟩ := targetPullback (T i) (ord i) (a i) (ha i) (p i) (short i)
    have hm := f.move S x y D V hv
    exact (hf.value S y D V).symm.le.trans (hm.trans (add_le_add (hf.value S x D V).le le_rfl))
  · intro S _ _ x
    let F : α → ProbeGlobalCost := fun i Y _ y D _ V => a i * (T i).cost Y (p i ∘ y) D V
    have hn (i : α) : ∃ Q t, ProbeNormal (F i) x Q t := by
      obtain ⟨Q,t,ht,hv,he⟩ := (ord i).normal S (p i ∘ x)
      refine ⟨Q,a i * t,mul_nonneg (ha i).le ht,?_,?_⟩
      · intro D _ V hV
        exact (congrArg (a i * ·) (hv D V hV)).trans (mul_assoc _ _ _).symm
      · intro I _ e D _ V hV
        exact (congrArg (a i * ·) (he I e D V hV)).trans (mul_assoc _ _ _).symm
    obtain ⟨Q,t,h⟩ := probeLimitNormal U F (probePriceLimit T a p U) hc x hn
    exact ⟨Q,t,h.nonneg,h.value,fun I _ e => h.placed e⟩
  · intro r x i j hij
    refine tendsto_nhds_unique (hc (Fin r) x _ _) ((hd (x i) (x j)).congr'
      (Eventually.of_forall fun u => ?_))
    exact congrArg (a u * ·) ((ord u).wire (p u ∘ x) i j hij).symm

end
end Q484.Tensor

