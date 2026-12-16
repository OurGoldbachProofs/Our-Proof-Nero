import Q473Plus.Exact.FlattenBlocks
import Q473Plus.Exact.ScalarInverse
namespace Q473Plus.Exact
open Finset FormalMultilinearSeries
variable {p : ℕ} [Fact p.Prime] {A : Type*} [NormedRing A] [NormedAlgebra ℚ_[p] A]

theorem scalar_product_list {I : Type*} (u : List I) (c : I → ℚ_[p]) (v : I → A) :
    (u.map fun i => c i • v i).prod = (u.map c).prod • (u.map v).prod := by
  induction u with
  | nil => simp
  | cons i u ih =>
    simp only [List.map_cons,List.prod_cons,ih,smul_mul_assoc,mul_smul_comm,mul_smul]
    exact smul_comm _ _ _

theorem ordered_scalar {n : ℕ} (f g : ℕ → ℚ_[p]) (c : Composition n) (v : Fin n → A) :
    (ofScalars A f).compAlongComposition (ofScalars A g) c v =
      (f c.length * (c.blocks.map g).prod) • (List.ofFn v).prod := by
  rw [compAlongComposition_apply,ofScalars,ContinuousMultilinearMap.smul_apply,
    ContinuousMultilinearMap.mkPiAlgebraFin_apply]
  let w := fun i => List.ofFn (v ∘ c.embedding i)
  have e : (ofScalars A g).applyComposition c v =
      fun i => g (c.blocksFun i) • (w i).prod := by
    funext i
    simp only [applyComposition,ofScalars,ContinuousMultilinearMap.smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply,w]
  rw [e, List.ofFn_eq_map,scalar_product_list _ (fun i => g (c.blocksFun i)) (fun i => (w i).prod)]
  rw [← List.ofFn_eq_map,← List.ofFn_eq_map]
  have eg : List.ofFn (fun i => g (c.blocksFun i)) = c.blocks.map g := by rw [← c.ofFn_blocksFun,List.map_ofFn]; rfl
  rw [eg]
  have h : (List.ofFn (fun i => (w i).prod)).prod = (List.ofFn v).prod := by
    have h0 := congrArg List.prod (flatten_blocks c v)
    rw [List.prod_flatten,List.map_ofFn] at h0
    exact h0
  rw [h,mul_smul]
end Q473Plus.Exact
