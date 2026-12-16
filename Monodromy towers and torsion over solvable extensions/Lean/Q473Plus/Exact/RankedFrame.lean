import Q473Plus.Exact.MinColumns
import Q473Plus.Exact.PivotRank
import Q473Plus.Exact.BlockSpan
namespace Q473Plus.Exact
open Matrix
variable {N J I S K : Type} [Fintype N] [DecidableEq N] [Field K]
    [Fintype J] [Fintype I] [DecidableEq I] [Fintype S]
theorem ranked_frame [CharZero K] (P : Module.End K (N → K)) (proj : ∀ x, P (P x) = P x) (v : S → J → I → N → K) (r : I → ℚ)
    (eig : ∀ s j i, P (v s j i) = if 0 < r i then v s j i else 0)
    (full : Submodule.span K (Set.range fun t : S × J × I => v t.1 t.2.1 t.2.2) = ⊤)
    (common : ∀ s t j i, isolate i (v t j i) ∈ Submodule.span K (Set.range (v s))) :
    ∃ (A U : Matrix N N K) (a : N → I), U * A = 1 ∧
      Fintype.card {l // 0 < r (a l)} = Module.finrank K (LinearMap.range P) ∧
      (∀ s j i l, (U *ᵥ v s j i) l ≠ 0 → r (a l) ≤ r i) ∧
      ∀ s l, ∃ b : J → K, ∀ i, ∑ j, b j • (U *ᵥ v s j i) =
        if i = a l then Pi.single l 1 else 0 := by
  classical
  let w := fun t : S × J × I => v t.1 t.2.1 t.2.2
  obtain ⟨f,U,eq,supp⟩ := min_columns w full (fun t => r t.2.2)
  refine ⟨_,U,fun l => (f l).2.2,eq,pivot_rank P proj _ U eq _ (fun l => eig (f l).1 (f l).2.1 (f l).2.2),fun s j i l => supp (s,j,i) l,?_⟩
  intro s l
  have h := common s (f l).1 (f l).2.1 (f l).2.2
  obtain ⟨b,hb⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp h
  have hl : U *ᵥ w (f l) = Pi.single l 1 := by
    funext k
    have e := congrArg (fun M : Matrix N N K => M k l) eq
    change (U * (Matrix.of fun i j => w (f j) i)) k l = (1 : Matrix N N K) k l at e
    simpa [Matrix.mul_apply,mulVec,dotProduct,Matrix.one_apply,Pi.single_apply,eq_comm] using e
  refine ⟨b,fun i => ?_⟩
  have hi := congrFun hb i
  simp only [Finset.sum_apply,Pi.smul_apply,isolate,LinearMap.coe_mk,AddHom.coe_mk] at hi
  rw [← show U *ᵥ (∑ j, b j • v s j i) = ∑ j, b j • (U *ᵥ v s j i) by
    simp only [mulVec_sum,mulVec_smul], hi]
  split
  · exact hl
  · simp
end Q473Plus.Exact
