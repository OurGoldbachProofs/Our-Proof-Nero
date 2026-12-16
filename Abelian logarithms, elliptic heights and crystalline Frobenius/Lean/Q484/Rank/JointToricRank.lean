import Q484.Rank.JointRelations
import Q484.Rank.ToricRank

namespace Q484.Rank
open CategoryTheory Q484.Geometry Q484.Mixed MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section

/-- The integral rank of the multiplicative subgroup modulo the logarithm kernel. -/
def toricRank {K L : Type*} [Field K] [Field L] {t : ℕ}
    (f : Kˣ →* Multiplicative L) (α : Fin t → Kˣ) : ℕ :=
  Module.finrank ℤ ((Subgroup.closure (Set.range α)).toAddSubgroup ⧸
    (toricRestriction f α).ker)

variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
  {d n t : ℕ} {A B : AbelianVariety K}

theorem joint_toric_rank (main : allPlacesMixedLogarithm)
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
    (f : Kˣ →* Multiplicative L) (hnf : NormalizedLog p (algebraMap K L) f) :
    let M := E.coordinateMatrix C hc (D.pull j (MonObj.one_comp (X := fieldSource K) j))
    let w := fun i => (f (α i)).toAdd
    RingHom.ker (aeval (Sum.elim (log R) w) : MvPolynomial (Fin n ⊕ Fin t) K →ₐ[K] L) =
      Ideal.span (rename Sum.inl '' (affineEquation (fun i => (a : K)⁻¹ * c i) ''
        {v | v ᵥ* M = 0}) ∪ rename Sum.inr '' ((fun v : Fin t → ℤ =>
          affineEquation (0 : Fin t → K) (fun i => (v i : K))) ''
            {v | ∃ (r : ℕ) (m : ℤ), 0 < r ∧ (∏ i, α i ^ v i) ^ r = u ^ m})) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim (log R) w))) =
      ↑(M.rank + toricRank f α) := by
  intro M w
  obtain ⟨hI,s,e,hi,hs,ht⟩ := joint_relations main p hd E G hE j C hc D hg log hl R Q hy
    a ha c hv u hu α f hnf
  letI : IsUltrametricDist L := (local_norm p L).1
  have hker : ∀ y, f y = 1 ↔ ∃ (r : ℕ) (m : ℤ), 0 < r ∧ y ^ r = u ^ m := by
    intro y
    rw [hnf.kill_iff u hu y]
    exact ⟨fun ⟨r,hr,m,hm⟩ => ⟨r,m,hr,hm⟩, fun ⟨r,m,hr,hm⟩ => ⟨r,hr,m,hm⟩⟩
  have hr : s = toricRank f α :=
    (toric_rank f u hker α e hi hs).trans (toric_quotient_finrank f α).symm
  exact ⟨hI, ht.trans (congrArg (fun r : ℕ => (↑(M.rank + r) : Cardinal)) hr)⟩

end
end Q484.Rank
