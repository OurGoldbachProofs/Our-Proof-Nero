import Q484.Local.WeightedLetterIdentity
import Q484.Local.DiscCollapse
import Q484.Readout.ShiftBasis

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
open Q484.Readout Q484.Geometry Q484.Arch Q484.Spread Q484.TangentBase MvPolynomial
noncomputable section
variable {n d : ℕ} {F L σ : Type} [Field F] [NormedField L]
    [CompleteSpace L] [IsUltrametricDist L]

private theorem disc_small {I : Type} {f : I → L} (hf : Summable f)
    (ε : ℝ) (hε : 0 < ε) : {i | ¬ ‖f i‖ < ε}.Finite := by
  apply eventually_cofinite.mp
  simpa only [dist_zero_right] using (Metric.tendsto_nhds.mp hf.tendsto_cofinite_zero ε hε)

private theorem disc_bounded {I : Type} {f : I → L} (hf : Summable f) :
    ∃ B : ℝ, 0 < B ∧ ∀ i, ‖f i‖ ≤ B := by
  obtain ⟨b,hb⟩ := ((disc_small hf 1 one_pos).image (fun i => ‖f i‖)).bddAbove
  refine ⟨max 1 b, lt_of_lt_of_le one_pos (le_max_left _ _), fun i => ?_⟩
  by_cases hi : ‖f i‖ < 1
  · exact hi.le.trans (le_max_left _ _)
  exact (hb ⟨i,hi,rfl⟩).trans (le_max_right _ _)

private theorem disc_pair {I : Type} {f g : I → L} (hf : Summable f) (hg : Summable g) :
    Summable (fun ij : I × I => f ij.1 * g ij.2) := by
  obtain ⟨B,hB,b⟩ := disc_bounded hf
  obtain ⟨C,hC,c⟩ := disc_bounded hg
  rw [NonarchimedeanAddGroup.summable_iff_tendsto_cofinite_zero]
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  apply eventually_cofinite.mpr
  refine ((disc_small hf (ε/C) (div_pos hε hC)).prod
    (disc_small hg (ε/B) (div_pos hε hB))).subset ?_
  rintro ⟨i,j⟩ h
  change ¬ dist (f i * g j) 0 < ε at h
  rw [dist_zero_right, norm_mul] at h
  constructor
  · intro hi
    exact h ((mul_le_mul_of_nonneg_left (c j) (norm_nonneg _)).trans_lt ((lt_div_iff₀ hC).mp hi))
  · intro hj
    exact h ((mul_le_mul_of_nonneg_right (b i) (norm_nonneg _)).trans_lt ((lt_div_iff₀' hB).mp hj))

attribute [local instance] Q484.Readout.jetAntidiagonal
theorem discConvolution_hasSum (σ : F →+* L) (a b : (Fin d → ℕ) → F)
    (w : Fin d → L) {x y : L}
    (ha : HasSum (fun k => σ (a k) * ∏ i, w i ^ k i) x)
    (hb : HasSum (fun k => σ (b k) * ∏ i, w i ^ k i) y) :
    HasSum (fun k => σ (jetConvolution a b k) * ∏ i, w i ^ k i) (x*y) := by
  have hp := ha.mul hb (disc_pair ha.summable hb.summable)
  convert hp.tsum_fiberwise (fun ij => ij.1 + ij.2) using 1
  funext k
  have he : ((fun ij : (Fin d → ℕ) × (Fin d → ℕ) => ij.1 + ij.2) ⁻¹' {k}) =
      (Finset.HasAntidiagonal.antidiagonal k : Set ((Fin d → ℕ) × (Fin d → ℕ))) := by
    ext ij
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal]
  let f := fun ij : (Fin d → ℕ) × (Fin d → ℕ) =>
    (σ (a ij.1) * ∏ i, w i ^ ij.1 i) * (σ (b ij.2) * ∏ i, w i ^ ij.2 i)
  change _ = ∑' ij : ↥((fun ij : (Fin d → ℕ) × (Fin d → ℕ) => ij.1 + ij.2) ⁻¹' {k}), f ij.val
  rw [he, tsum_fintype]
  refine Eq.trans ?_ (Finset.sum_coe_sort (Finset.HasAntidiagonal.antidiagonal k) f).symm
  rw [jetConvolution, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro ij hij
  unfold f
  rw [map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.mp hij]
  simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  ring

theorem discInflate_prod (e : Fin n ↪ Fin d) (k : Fin n → ℕ) (w : Fin d → L) :
    ∏ j, w j ^ inflateIndex e k j = ∏ i, w (e i) ^ k i := by
  rw [← Finset.prod_subset (f := fun j => w j ^ inflateIndex e k j) (Finset.subset_univ (Finset.univ.map e)) (by
    intro j _ hj
    have hn : j ∉ Set.range e := by simpa using hj
    rw [inflateIndex, Function.extend_apply' _ _ _ hn, Pi.zero_apply, pow_zero])]
  simp only [Finset.prod_map, inflateIndex, e.injective.extend_apply]

theorem discInflate_hasSum (σ : F →+* L) (e : Fin n ↪ Fin d) (a : (Fin n → ℕ) → F)
    (w : Fin d → L) {b : L}
    (h : HasSum (fun k => σ (a k) * ∏ i, w (e i) ^ k i) b) :
    HasSum (fun k => σ (inflateJet e a k) * ∏ i, w i ^ k i) b := by
  convert (hasSum_extend_zero (inflateIndex_injective e)).mpr h using 1
  funext k
  by_cases hk : k ∈ Set.range (inflateIndex e)
  · obtain ⟨l, rfl⟩ := hk
    rw [inflateJet, (inflateIndex_injective e).extend_apply, (inflateIndex_injective e).extend_apply,
      discInflate_prod]
  · rw [inflateJet, Function.extend_apply' _ _ _ hk, Function.extend_apply' _ _ _ hk]
    simp

theorem discAffine_hasSum (x : F) (i : Fin d) (σ : F →+* L) (z : Fin d → L) :
    HasSum (fun k => σ (affineJet x i k) * ∏ j, z j ^ k j) (σ x + z i) := by
  have hn : (Pi.single i 1 : Fin d → ℕ) ≠ 0 := by
    intro h
    simpa using congrFun h i
  have hp : (∏ j, z j ^ (Pi.single i 1 : Fin d → ℕ) j) = z i := by
    rw [Finset.prod_eq_single i]
    · simp
    · intro j _ hj
      simp [hj]
    · simp
  refine ((hasSum_ite_eq (0 : Fin d → ℕ) (σ x)).add
    (hasSum_ite_eq (Pi.single i 1 : Fin d → ℕ) (z i))).congr_fun ?_
  intro k
  by_cases h : k = 0
  · subst k
    simp [affineJet, hn, Ne.symm hn]
  by_cases hk : k = Pi.single i 1
  · subst k
    simp [affineJet, hn, Ne.symm hn, hp]
  · simp [affineJet, h, Ne.symm h, hk, Ne.symm hk]

theorem discCoeff_hasSum (ψ : F →+* L) (q : MvPolynomial σ F) (a : σ → (Fin d → ℕ) → F)
    (w : Fin d → L) (z : σ → L)
    (ha : ∀ i, HasSum (fun k => ψ (a i k) * ∏ j, w j ^ k j) (z i)) :
    HasSum (fun k => ψ (letterCoeff q a k) * ∏ j, w j ^ k j)
      (eval z (MvPolynomial.map ψ q)) := by
  have one : HasSum (fun k : Fin d → ℕ => ψ (if k = 0 then 1 else 0) *
      ∏ j, w j ^ k j) 1 := by
    refine (hasSum_ite_eq (0 : Fin d → ℕ) (1 : L)).congr_fun ?_
    intro k
    by_cases h : k = 0
    · subst k; simp
    · simp [h, Ne.symm h]
  have hp (i : σ) (n : ℕ) : HasSum (fun k => ψ (letterPower (a i) n k) *
      ∏ j, w j ^ k j) (z i ^ n) := by
    induction n with
    | zero => rw [pow_zero]; exact one
    | succ n ih => rw [pow_succ]; exact discConvolution_hasSum ψ _ _ w ih (ha i)
  have hm (m : σ →₀ ℕ) (l : List σ) : HasSum (fun k => ψ (letterProduct a m l k) *
      ∏ j, w j ^ k j) ((l.map fun i => z i ^ m i).prod) := by
    induction l with
    | nil => exact one
    | cons i l ih => exact discConvolution_hasSum ψ _ _ w (hp i (m i)) ih
  have ht (m : σ →₀ ℕ) : HasSum (fun k => ψ (letterProduct a m m.support.toList k) *
      ∏ j, w j ^ k j) (∏ i ∈ m.support, z i ^ m i) := by
    simpa using hm m m.support.toList
  have he : eval z (MvPolynomial.map ψ q) =
      ∑ m ∈ q.support, ψ (q.coeff m) * ∏ i ∈ m.support, z i ^ m i := by
    conv_lhs => rw [MvPolynomial.as_sum q]
    simp only [map_sum, MvPolynomial.map_monomial, MvPolynomial.eval_monomial]
    rfl
  rw [he]
  simpa only [letterCoeff, map_sum, map_mul, Finset.sum_mul, mul_assoc] using
    hasSum_sum (s := q.support) (fun m _ => (ht m).mul_left (ψ (q.coeff m)))


variable {K : Type} [Field K] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {ρ : Type} [Fintype ρ]
    {N : ℕ} [NeZero N] {base : fieldSource K ⟶ E.total}
    (h : Fin d ≃ Unit ⊕ (Option (Fin n) × Fin n))
    (C : RegularChart E.total base ρ)
    (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (D : Fin n → Γ(E.total.left,C.U) → Γ(E.total.left,C.U))
    (ψ : F →+* L) (q : MvPolynomial (Unit ⊕ (Option (Fin n) × ρ)) F)
    (z : Unit ⊕ (Option (Fin n) × ρ) → L)

theorem discCoordinateEval_one (Q : fieldRows E.total F) (x : FullGrid (Fin n) N)
    (hx : chartKeep C Q label x) (w : Fin d → L)
    (hz : z (.inl ()) = ψ ((x.1.val : F) / N) + w (h.symm (.inl ())))
    (hs : ∀ j t, HasSum (fun k => ψ (sectionJet C D (gridBlock Q label x j)
      (hx j) (C.coord t) k) * ∏ a, w (shiftBlock h j a) ^ k a) (z (.inr (j,t)))) :
    HasSum (fun k => ψ (letterCoeff q (letterCoordinates C Q label
      (h.symm (.inl ())) (shiftBlock h) D x) k) * ∏ a, w a ^ k a)
      (eval z (MvPolynomial.map ψ q)) := by
  apply discCoeff_hasSum
  intro u
  rw [letterCoordinates, dif_pos hx]
  rcases u with ⟨⟩ | ⟨j,t⟩
  · rw [hz]
    exact discAffine_hasSum _ _ _ _
  · exact discInflate_hasSum ψ (shiftBlock h j) _ w (hs j t)

theorem discCoordinateEval (Q₁ Q₂ : fieldRows E.total F) (x₁ x₂ : FullGrid (Fin n) N)
    (hx₁ : chartKeep C Q₁ label x₁) (hx₂ : chartKeep C Q₂ label x₂)
    (hx : x₁.1 = x₂.1) (ξ : Fin d → L) (v : Fin n → L)
    (hz : z (.inl ()) = ψ ((x₁.1.val : F) / N) + ξ (h.symm (.inl ())))
    (hs₁ : ∀ j t, HasSum (fun k => ψ (sectionJet C D (gridBlock Q₁ label x₁ j)
      (hx₁ j) (C.coord t) k) * ∏ a, ξ (shiftBlock h j a) ^ k a) (z (.inr (j,t))))
    (hs₂ : ∀ j t, HasSum (fun k => ψ (sectionJet C D (gridBlock Q₂ label x₂ j)
      (hx₂ j) (C.coord t) k) * ∏ a, (ξ + discOffset h (ψ ((x₁.1.val : F) / N)) v)
        (shiftBlock h j a) ^ k a) (z (.inr (j,t)))) :
    HasSum (fun k => ψ (letterCoeff q (letterCoordinates C Q₁ label
      (h.symm (.inl ())) (shiftBlock h) D x₁) k) * ∏ a, ξ a ^ k a)
      (eval z (MvPolynomial.map ψ q)) ∧
    HasSum (fun k => ψ (letterCoeff q (letterCoordinates C Q₂ label
      (h.symm (.inl ())) (shiftBlock h) D x₂) k) *
        ∏ a, (ξ + discOffset h (ψ ((x₁.1.val : F) / N)) v) a ^ k a)
      (eval z (MvPolynomial.map ψ q)) := by
  refine ⟨discCoordinateEval_one h C label D ψ q z Q₁ x₁ hx₁ ξ hz hs₁,
    discCoordinateEval_one h C label D ψ q z Q₂ x₂ hx₂ _ ?_ hs₂⟩
  simp [hz, hx, discOffset]

end
end Q484.Local
