import Q484.QuantFull.GridCorrected
import Q484.Quant.Norm

namespace Q484.QuantTheta
open Q484.Main Q484.Readout Q484.Quant MvPolynomial
open scoped Matrix

noncomputable def gridAdjDegree (ι : Type) [Fintype ι] [DecidableEq ι] : ℕ :=
  Finset.univ.sup fun i : Letter ι => Finset.univ.sup fun j : Letter ι =>
    ((jetPolynomial ι).adjugate i j).totalDegree

noncomputable def gridJetDegree (ι : Type) [Fintype ι] [DecidableEq ι] (r : ℕ) : ℕ :=
  r + (Fintype.card ι * r) * gridAdjDegree ι

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {r u d : ℕ} {E : ℝ} {z : ι → K}

private theorem gridAdj_bound (v : Letter ι → ℚ) (i : Letter ι) :
    (((jetPolynomial ι).adjugate *ᵥ (fun j => C (v j))) i).totalDegree ≤ gridAdjDegree ι := by
  rw [Matrix.mulVec, dotProduct]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro j _
  refine (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, Nat.add_zero]
  unfold gridAdjDegree
  exact (Finset.le_sup (f := fun j : Letter ι =>
    ((jetPolynomial ι).adjugate i j).totalDegree) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun i : Letter ι => Finset.univ.sup fun j : Letter ι =>
      ((jetPolynomial ι).adjugate i j).totalDegree) (Finset.mem_univ i))

theorem gridJets_degree (B : Type) [Field B] [CharZero B]
    (x : QuantitativeInput r u E z) (n : ℕ) (e : Fin d ≃ Letter ι)
    (j : Fin (Fintype.card ι * r) → Fin d) :
    (gridJets B x n e j).totalDegree ≤ gridJetDegree ι r := by
  have hf : (MvPolynomial.map (algebraMap ℤ ℚ) (x.f n)).totalDegree ≤ r := by
    unfold totalDegree
    rw [support_map_of_injective _ (FaithfulSMul.algebraMap_injective ℤ ℚ)]
    exact (x.hf n).2
  unfold gridJets
  rw [normDegree_map, jetTensor]
  refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (totalDegree_finsetProd _ _).trans ?_
    simp
  · refine (totalDegree_mul _ _).trans (Nat.add_le_add ?_ ?_)
    · exact (totalDegree_mul _ _).trans (by rw [totalDegree_C, Nat.add_zero]; exact hf)
    · refine (totalDegree_finsetProd _ _).trans ?_
      refine (Finset.sum_le_sum fun i _ => gridAdj_bound _ _).trans ?_
      simp

theorem gridJets_map_degree (B F : Type) [Field B] [CharZero B] [Field F] [Algebra B F]
    (x : QuantitativeInput r u E z) (n : ℕ) (e : Fin d ≃ Letter ι)
    (j : Fin (Fintype.card ι * r) → Fin d) :
    (MvPolynomial.map (algebraMap B F) (gridJets B x n e j)).totalDegree ≤
      gridJetDegree ι r := by
  rw [normDegree_map]
  exact gridJets_degree B x n e j

#print axioms gridJets_map_degree
end Q484.QuantTheta
