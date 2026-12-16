import Q484.Compression.DownsetCorner

namespace Q484.Compression
open Finset MvPolynomial

variable {ι : Type*} [DecidableEq ι] (S : Finset (Finset ι)) (ρ Δ : ι → ℂ)

theorem cornerDown_partial (η : ↥S → ℂ) (q : ↥S) :
    (cornerDownMatrix S ρ).mulVec η q =
      ∑ c : ↥S with q.val ⊆ c.val, (∏ i ∈ c.val \ q.val, ρ i) * η c := by
  simp [Matrix.mulVec, dotProduct, cornerDownMatrix, cornerWeight, Finset.sum_filter, ite_mul]

theorem cornerDown_column (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S) (c : ↥S) :
    (∏ i ∈ c.val, (ρ i + Δ i)) =
      ∑ q : ↥S, (∏ i ∈ q.val, Δ i) * cornerDownMatrix S ρ q c := by
  let f := fun q : Finset ι => (∏ i ∈ q, Δ i) * cornerWeight ρ q c.val
  symm
  calc
    _ = ∑ q ∈ S, f q := by
      refine sum_bij (fun t _ => t.val) ?_ ?_ ?_ ?_
      · exact fun t _ => t.property
      · exact fun _ _ _ _ h => Subtype.ext h
      · exact fun t ht => ⟨⟨t, ht⟩, mem_univ _, rfl⟩
      · exact fun _ _ => rfl
    _ = ∑ q ∈ c.val.powerset, f q := by
      symm
      have hsub : c.val.powerset ⊆ S := fun q hq =>
        hS c.val c.property q (mem_powerset.mp hq)
      refine sum_subset hsub ?_
      intro t _ ht
      have hn : ¬ t ⊆ c.val := mt mem_powerset.mpr ht
      simp [f, cornerWeight, hn]
    _ = _ := by
      simp only [add_comm (ρ _) (Δ _), Finset.prod_add]
      exact sum_congr rfl fun q hq => by simp [f, cornerWeight, mem_powerset.mp hq]

theorem cornerDown_eval (hS : ∀ c ∈ S, ∀ q ⊆ c, q ∈ S) (η : ↥S → ℂ) :
    (∑ c : ↥S, (∏ i ∈ c.val, (ρ i + Δ i)) * η c) =
      ∑ q : ↥S, (∏ i ∈ q.val, Δ i) * (cornerDownMatrix S ρ).mulVec η q := by
  simp only [cornerDown_column S ρ Δ hS, Finset.sum_mul, Matrix.mulVec, dotProduct,
    Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem cornerDown_aeval (η : ↥S → ℂ) (q : ↥S) :
    aeval η (linearFormSub (cornerDownMatrix S ρ) q) =
      (cornerDownMatrix S ρ).mulVec η q := by
  simp [linearFormSub, Matrix.mulVec, dotProduct]

end Q484.Compression
