import Q484.Height.Regulator

namespace Q484.Signed
open Matrix

variable {K L ι κ : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype κ] [DecidableEq κ]

private theorem strictAnnihilator (q w : ι → L) (j : ι) (hj : q j ≠ 0)
    (hw : ∀ z : ι → L, q ⬝ᵥ z = 0 → z ⬝ᵥ w = 0) :
    w = (w j / q j) • q := by
  funext i
  have e := hw (q j • Pi.single i 1 - q i • Pi.single j 1) (by
    rw [dotProduct_comm, sub_dotProduct, smul_dotProduct, smul_dotProduct,
      single_dotProduct, single_dotProduct]
    simp [mul_comm])
  rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, single_dotProduct, single_dotProduct,
    smul_eq_mul, smul_eq_mul, one_mul, one_mul] at e
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hj]
  linear_combination e

/-- Every full lattice basis in the logarithmic kernel gives a nonzero
strict determinant, for every rank-one correction. This includes rank one
of the ambient group, when the determinant is empty. -/
theorem strictAC (q : ι → L) (H : Sym2 ι → L)
    (hi : AlgebraicIndependent K (Sum.elim q H))
    (l : L) (hl : l ≠ 0) (c : L) (C : Matrix ι κ L)
    (hinj : Function.Injective C.mulVec)
    (hker : ∀ x, q ⬝ᵥ x = 0 ↔ ∃ y, C *ᵥ y = x) :
    (Cᵀ * (l • ((Matrix.of fun i j => H s(i,j)) + c • Matrix.vecMulVec q q)) * C).det ≠ 0 := by
  let M : Matrix ι ι L := Matrix.of fun i j => H s(i,j)
  have hind := Q484.Height.regulator_independent K q H hi
  have nonzero {z : L} (h : Transcendental K z) : z ≠ 0 := by
    intro he
    rw [he] at h
    exact h (show IsIntegral K (0 : L) from isIntegral_zero).isAlgebraic
  have hd : M.det ≠ 0 := by
    have h : Transcendental K M.det := hind.transcendental false
    exact nonzero h
  have ha : q ⬝ᵥ (M.adjugate *ᵥ q) ≠ 0 := by
    have h : Transcendental K (q ⬝ᵥ (M.adjugate *ᵥ q)) := hind.transcendental true
    exact nonzero h
  obtain ⟨j⟩ := ‹Nonempty ι›
  have hj : q j ≠ 0 := nonzero (hi.transcendental (.inl j))
  intro hz
  obtain ⟨v,hv,hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  let x := C *ᵥ v
  have hx : q ⬝ᵥ x = 0 := (hker x).mpr ⟨v,rfl⟩
  have hr : vecMulVec q q *ᵥ x = 0 := by
    funext i
    change (q i • q) ⬝ᵥ x = 0
    rw [smul_dotProduct, hx, smul_zero]
  change (Cᵀ * (l • (M + c • vecMulVec q q)) * C) *ᵥ v = 0 at hzero
  rw [← mulVec_mulVec, ← mulVec_mulVec] at hzero
  change Cᵀ *ᵥ ((l • (M + c • vecMulVec q q)) *ᵥ x) = 0 at hzero
  rw [smul_mulVec, add_mulVec, smul_mulVec, hr, smul_zero, add_zero, mulVec_smul] at hzero
  have orth := (smul_eq_zero.mp hzero).resolve_left hl
  have hw (z : ι → L) (hz' : q ⬝ᵥ z = 0) : z ⬝ᵥ (M *ᵥ x) = 0 := by
    obtain ⟨y,rfl⟩ := (hker z).mp hz'
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, orth, zero_dotProduct]
  have e := congrArg M.adjugate.mulVec (strictAnnihilator q _ j hj hw)
  rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec, mulVec_smul] at e
  have t := congrArg (fun u => q ⬝ᵥ u) e
  simp only [dotProduct_smul, hx, smul_zero, smul_eq_mul, mul_zero] at t
  have ht := (mul_eq_zero.mp t.symm).resolve_right ha
  rw [ht, zero_smul] at e
  apply hv
  apply hinj
  rw [mulVec_zero]
  exact (smul_eq_zero.mp e).resolve_left hd

end Q484.Signed
