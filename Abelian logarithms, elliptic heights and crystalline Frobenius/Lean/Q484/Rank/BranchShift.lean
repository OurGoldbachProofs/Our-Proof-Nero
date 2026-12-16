import Q484.Rank.JointToricRank

namespace Q484.Rank
open CategoryTheory Q484.Geometry Q484.Mixed MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section

section
variable {K L I : Type*} [Field K] [Field L] [Algebra K L]

private def shiftHom (c : I → K) : MvPolynomial I K →ₐ[K] MvPolynomial I K :=
  aeval (fun i => X i + C (c i))

private theorem shiftHom_cancel (c d : I → K) (h : d = -c) :
    (shiftHom c).comp (shiftHom d) = AlgHom.id K _ := by
  subst d
  ext i : 1
  simp [shiftHom]

def branchShift (c : I → K) : MvPolynomial I K ≃ₐ[K] MvPolynomial I K :=
  AlgEquiv.ofAlgHom (shiftHom c) (shiftHom (-c))
    (shiftHom_cancel c (-c) rfl) (shiftHom_cancel (-c) c (neg_neg c).symm)

@[simp] theorem branchShift_X (c : I → K) (i : I) :
    branchShift c (X i) = X i + C (c i) :=
  aeval_X (fun j => X j + C (c j)) i

theorem branchShift_ker (y : I → L) (c : I → K) :
    RingHom.ker (aeval (fun i => y i + algebraMap K L (c i)) : MvPolynomial I K →ₐ[K] L) =
      Ideal.comap (branchShift c).toAlgHom
        (RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] L)) := by
  have he : (aeval (fun i => y i + algebraMap K L (c i)) : MvPolynomial I K →ₐ[K] L) =
      (aeval y).comp (branchShift c).toAlgHom := by
    ext i : 1
    rw [aeval_X, AlgHom.comp_apply]
    change _ = aeval y (branchShift c (X i))
    rw [branchShift_X, map_add, aeval_X, aeval_C]
  rw [he]
  rfl

theorem branchShift_adjoin (y : I → L) (c : I → K) :
    IntermediateField.adjoin K (Set.range (fun i => y i + algebraMap K L (c i))) =
      IntermediateField.adjoin K (Set.range y) := by
  apply le_antisymm
  · let E := IntermediateField.adjoin K (Set.range y)
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    exact E.add_mem (IntermediateField.subset_adjoin K _ ⟨i, rfl⟩) (E.algebraMap_mem (c i))
  · let E := IntermediateField.adjoin K (Set.range (fun i => y i + algebraMap K L (c i)))
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨i, rfl⟩
    have hi : y i + algebraMap K L (c i) ∈ E := IntermediateField.subset_adjoin K _ ⟨i, rfl⟩
    change y i ∈ E
    simpa only [add_sub_cancel_right] using E.sub_mem hi (E.algebraMap_mem (c i))

end

variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
  {d n t : ℕ} {A B : AbelianVariety K}

theorem joint_toric_rank_shift (main : allPlacesMixedLogarithm)
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (hd : Dense {z : L | IsAlgebraic ℚ_[p] z})
    (E : VectorExtension B) (G : VectorExtension A) (hE : E.universal)
    (j : E.total ⟶ G.total) [IsMonHom j]
    (C : E.parameters (Fin d)) (hc : E.goodParameters C)
    (D : G.parameters (Fin n)) (hg : G.goodParameters D)
    (log : G.points →+ (Fin n → L)) (hl : G.normalizedLog p D log)
    (R : G.points) (Q : E.points) (hy : B.cyclicDense (E.project (fieldSource K) Q))
    (a : ℕ) (ha : 0 < a) (c : Fin n → K)
    (hv : log (a • R - E.pointMap G j Q) = algebraMap K L ∘ c)
    (u : Kˣ) (hu : (u : K) = p) (α : Fin t → Kˣ)
    (f : Kˣ →* Multiplicative L) (hnf : NormalizedLog p (algebraMap K L) f)
    (δ : Fin n ⊕ Fin t → K) :
    let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
    let w := fun i => (f (α i)).toAdd
    let y := fun i => Sum.elim (log R) w i + algebraMap K L (δ i)
    RingHom.ker (aeval y : MvPolynomial (Fin n ⊕ Fin t) K →ₐ[K] L) =
      Ideal.comap (branchShift δ).toAlgHom
        (Ideal.span (rename Sum.inl '' (affineEquation (fun i => (a : K)⁻¹ * c i) ''
          {v | v ᵥ* M = 0}) ∪ rename Sum.inr '' ((fun v : Fin t → ℤ =>
            affineEquation (0 : Fin t → K) (fun i => (v i : K))) ''
              {v | ∃ (r : ℕ) (m : ℤ), 0 < r ∧ (∏ i, α i ^ v i) ^ r = u ^ m}))) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) =
      ↑(M.rank + toricRank f α) := by
  intro M w y
  obtain ⟨hi, ht⟩ := joint_toric_rank main p hd E G hE j C hc D hg log hl R Q hy a ha c hv u hu α f hnf
  unfold y
  rw [branchShift_ker, branchShift_adjoin]
  exact ⟨congrArg (Ideal.comap (branchShift δ).toAlgHom) hi, ht⟩

end
end Q484.Rank
