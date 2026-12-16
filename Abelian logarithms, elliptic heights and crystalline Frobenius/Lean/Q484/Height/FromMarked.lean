import Q484.Height.Fine
import Q484.Height.Restriction

namespace Q484.Height
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]

/-- Lines 2364–2366. Undo a common multiplication of the points without
changing the joint algebraic independence of logarithms and heights. -/
theorem unscale_joint (q : ι → L) (h : Sym2 ι → L) (a : K) (ha : a ≠ 0)
    (hi : AlgebraicIndependent K (Sum.elim (fun i => algebraMap K L a * q i)
      (fun j => algebraMap K L (a^2) * h j))) :
    AlgebraicIndependent K (Sum.elim q h) := by
  let factors : ι ⊕ Sym2 ι → K := Sum.elim (fun _ => a⁻¹) (fun _ => (a^2)⁻¹)
  have nz : ∀ i, factors i ≠ 0 := by
    rintro (i | j) <;> simp [factors, ha]
  have scaled := jointScale _ factors nz hi
  have e : (fun i => algebraMap K L (factors i) *
      Sum.elim (fun k => algebraMap K L a * q k)
        (fun j => algebraMap K L (a^2) * h j) i) = Sum.elim q h := by
    funext i
    cases i <;> simp only [factors, Sum.elim_inl, Sum.elim_inr, ← mul_assoc,
      ← map_mul, inv_mul_cancel₀ ha, inv_mul_cancel₀ (pow_ne_zero 2 ha), map_one, one_mul]
  rw [e] at scaled
  exact scaled

/-- Algebraic part of the fine regulator theorem after marked independence. -/
theorem fine_from_marked [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (q t : Option ι → L) (g h : Sym2 (Option ι) → L)
    (i j : Sym2 (Option ι) → Option ι) (a b : K) (ha : a ≠ 0)
    (formula : ∀ z, algebraMap K L (a^2) * h z =
      g z - t (i z) * (algebraMap K L a * q (j z)) -
      algebraMap K L b * (algebraMap K L a * q (i z)) * (algebraMap K L a * q (j z)))
    (marked : AlgebraicIndependent K
      (Sum.elim (Sum.elim (fun k => algebraMap K L a * q k) t) g)) :
    AlgebraicIndependent K (Sum.elim q h) ∧
      Transcendental (IntermediateField.adjoin K (Set.range q))
        (Matrix.of (restrictedHeight q h)).det ∧
      ∃ c : L, Transcendental K c ∧ ∀ d : L,
        ((Matrix.of fun m n => h s(m,n)) + d • Matrix.vecMulVec q q).det = 0 ↔ d = c := by
  have hi := unscale_joint q h a ha (fine_joint _ t g _ i j b formula marked)
  exact ⟨hi, restricted_transcendental hi, fine_exception q h hi⟩

end Q484.Height
