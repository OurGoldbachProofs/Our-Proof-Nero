import Q484.Rank.MixedRelations
import Q484.Rank.IndependentColumns
import Q484.Rank.ScaleLeft
import Q484.Rank.ExtensionRelations
import Q484.Mixed.Statement
import Q484.Mixed.LogKernel

namespace Q484.Rank
open CategoryTheory Q484.Geometry Q484.Mixed MvPolynomial Matrix
open scoped Classical CategoryTheory.MonObj
noncomputable section
variable {K L : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
  [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [IsAlgClosed L] [Algebra K L]
  {d n t : ℕ} {A B : AbelianVariety K}

theorem joint_relations (main : allPlacesMixedLogarithm)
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
    ∃ (s : ℕ) (e : Fin s ↪ Fin t), independentModP u (α ∘ e) ∧
      (∀ i, ∃ b : Fin s → ℚ, w i = ∑ k, algebraMap ℚ L (b k) * w (e k)) ∧
      Algebra.trdeg K (IntermediateField.adjoin K (Set.range (Sum.elim (log R) w))) =
        ↑(M.rank + s) := by
  intro M w
  letI : IsUltrametricDist L := (local_norm p L).1
  have hker : ∀ y, f y = 1 ↔ ∃ (r : ℕ) (m : ℤ), 0 < r ∧ y ^ r = u ^ m := by
    intro y
    rw [hnf.kill_iff u hu y]
    exact ⟨fun ⟨r,hr,m,hm⟩ => ⟨r,m,hr,hm⟩,fun ⟨r,m,hr,hm⟩ => ⟨r,hr,m,hm⟩⟩
  obtain ⟨s,e,T,ht,hT,hw,hm⟩ := independent_columns f u hker α
  obtain ⟨l,hn,hi⟩ := (main K p L hd B E hE).2 d C hc
  have hs := scale_left_independent _ _ (hi Q hy (Fin s) u hu (α ∘ e) ht f hnf)
    (a : K)⁻¹ (inv_ne_zero (Nat.cast_ne_zero.mpr ha.ne'))
  have h := E.normalizedLog_natural C hc G j D hg p l hn log hl Q
  rw [map_sub, map_nsmul, h, sub_eq_iff_eq_add] at hv
  have he : log R = fun i => algebraMap K L ((a : K)⁻¹ * c i) +
      ∑ k, algebraMap K L (M i k) * (algebraMap K L (a : K)⁻¹ * l Q k) := by
    funext i
    have eqn := congrFun hv i
    rw [Pi.smul_apply, ← Nat.cast_smul_eq_nsmul L, smul_eq_mul] at eqn
    rw [← inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr ha.ne' : (a : L) ≠ 0) (log R i), eqn]
    simp only [Pi.add_apply, Function.comp_apply, mul_add, map_mul, map_inv₀, map_natCast,
      Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Matrix.map_apply, Finset.mul_sum]
    exact congrArg (_ + ·) (Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _)
  obtain ⟨hI,hD⟩ := mixed_relations_integral M T (fun i => (a : K)⁻¹ * c i)
    (log R) w _ _ hs he (funext hw)
  rw [hT] at hD
  refine ⟨?_,s,e,ht,fun i => ⟨T i,hw i⟩,hD⟩
  simp_rw [← hm]
  exact hI

end
end Q484.Rank
