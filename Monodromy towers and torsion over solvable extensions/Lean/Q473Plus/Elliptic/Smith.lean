import Q473Plus.Elliptic.Period
import Q473Plus.Exact.QuotientPresentation

noncomputable section
namespace Q473Plus.Elliptic
open Q473Plus.Exact Matrix Module Filter
variable {p m : ℕ} [Fact p.Prime]

def dilate (c : ℚ_[p]) : (Fin m → ℚ_[p]) →ₗ[ℤ_[p]] (Fin m → ℚ_[p]) where
  toFun v := c • v
  map_add' := smul_add c
  map_smul' a v := smul_comm c a v

theorem columnDilate (D : Matrix (Fin m) (Fin m) ℚ_[p]) (c : ℚ_[p]) :
    columnLattice (c • D) = (columnLattice D).map (dilate c) := by
  unfold columnLattice
  rw [Submodule.map_span, ← Set.range_comp]
  rfl

def minors (k : ℕ) (D : Matrix (Fin m) (Fin m) ℚ_[p]) : Set ℚ_[p] :=
  Set.range fun z : (Fin k → Fin m) × (Fin k → Fin m) => (D.submatrix z.1 z.2).det

theorem scaledMinors (k : ℕ) (D : Matrix (Fin m) (Fin m) ℚ_[p]) (c : ℚ_[p]) :
    minors k (c • D) = (fun x => c^k*x) '' minors k D := by
  unfold minors
  rw [← Set.range_comp]
  apply congrArg Set.range
  funext z
  change (c • D.submatrix z.1 z.2).det = c^k * (D.submatrix z.1 z.2).det
  rw [Matrix.det_smul, Fintype.card_fin]

theorem attainedSmith (k : ℕ) (hk : k ≤ m) (D : Matrix (Fin m) (Fin m) ℚ_[p])
    (e : Fin m → ℤ) (hs : smithPresentation D e) :
    attained (minors k D) (∑ i, (e (firstIndices hk i) : ℚ)) := by
  obtain ⟨he,A,B,U,V,hu,hv,ha,hb,hU,hV,rfl⟩ := hs
  obtain ⟨⟨z,hz,hval⟩,lo⟩ := smithMinimum k hk A B U V hu hv ha hb hU hV e he
  refine ⟨⟨_,⟨z,rfl⟩,hz,hval⟩,?_⟩
  rintro _ ⟨j,rfl⟩ hj
  exact lo j hj

theorem smithShift (D : Matrix (Fin m) (Fin m) ℚ_[p]) (c : ℚ_[p]) (hc : c ≠ 0)
    (a b : Fin m → ℤ) (ha : smithPresentation D a) (hb : smithPresentation (c • D) b)
    (j : Fin m) : (b j : ℚ) - (a j : ℚ) = (c.valuation : ℚ) := by
  have sums (k : ℕ) (hk : k ≤ m) :
      (∑ i, (b (firstIndices hk i) : ℚ)) - (∑ i, (a (firstIndices hk i) : ℚ)) =
        ((c^k).valuation : ℚ) :=
    shift (attainedSmith k hk D a ha) (attainedSmith k hk _ b hb) _
      (pow_ne_zero _ hc) (scaledMinors k D c)
  have h := sums (j.val+1) j.isLt
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, pow_succ,
    Padic.valuation_mul (pow_ne_zero _ hc) hc, Int.cast_add] at h
  change (∑ i, (b (firstIndices j.isLt.le i) : ℚ)) + b j -
    ((∑ i, (a (firstIndices j.isLt.le i) : ℚ)) + a j) =
    ((c^j.val).valuation : ℚ) + c.valuation at h
  linarith only [h,sums j.val j.isLt.le]

end Q473Plus.Elliptic
