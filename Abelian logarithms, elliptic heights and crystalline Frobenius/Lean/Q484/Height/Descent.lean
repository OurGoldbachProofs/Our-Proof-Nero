import Q484.Height.Fine

namespace Q484.Height

variable {L ι : Type*} [Field L] [Fintype ι] [DecidableEq ι]

private theorem det_in_subfield (F : Subfield L) (B : Matrix ι ι L)
    (hB : ∀ i j, B i j ∈ F) : B.det ∈ F := by
  let A : Matrix ι ι F := Matrix.of fun i j => ⟨B i j, hB i j⟩
  have e : F.subtype.mapMatrix A = B := by ext; rfl
  have h := F.subtype.map_det A
  rw [e] at h
  rw [← h]
  exact A.det.property

/-- Recover both coefficients over the field of definition by evaluating at 0 and 1. -/
theorem pencil_coefficients_mem (F : Subfield L) (B : Matrix ι ι L) (q : ι → L)
    (hB : ∀ i j, B i j ∈ F) (hq : ∀ i, q i ∈ F) :
    B.det ∈ F ∧ dotProduct q (B.adjugate.mulVec q) ∈ F := by
  have h0 := det_in_subfield F B hB
  have h1 := det_in_subfield F (B + (1 : L) • Matrix.vecMulVec q q) (by
    intro i j
    rw [one_smul]
    exact F.add_mem (hB i j) (F.mul_mem (hq i) (hq j)))
  rw [pencil_det, one_mul] at h1
  exact ⟨h0, by simpa using F.sub_mem h1 h0⟩

/-- Lines 2410–2428. The parameter is defined over F, with transcendence
measured in the ambient field, even if F does not contain the base field. -/
theorem fine_exception_descent {K : Type*} [Field K] [Algebra K L] [Nonempty ι]
    (F : Subfield L) (q : ι → L) (h : Sym2 ι → L)
    (hq : ∀ i, q i ∈ F) (hh : ∀ z, h z ∈ F)
    (hi : AlgebraicIndependent K (Sum.elim q h)) :
    let B := Matrix.of fun i j => h s(i,j)
    let c := -B.det / dotProduct q (B.adjugate.mulVec q)
    c ∈ F ∧ Transcendental K c ∧ ∀ d : L,
      (B + d • Matrix.vecMulVec q q).det = 0 ↔ d = c := by
  intro B c
  obtain ⟨ha, hb⟩ := pencil_coefficients_mem F B q (fun i j => hh s(i,j)) hq
  refine ⟨F.div_mem (F.neg_mem ha) hb, ?_⟩
  have hn : dotProduct q (B.adjugate.mulVec q) ≠ 0 := by
    have ht : Transcendental K (dotProduct q (B.adjugate.mulVec q)) :=
      (regulator_independent K q h hi).transcendental true
    intro hz
    rw [hz] at ht
    exact ht (show IsIntegral K (0 : L) from isIntegral_zero).isAlgebraic
  obtain ⟨a, ht, he⟩ := fine_exception q h hi
  have e : c = a := by
    apply (he c).mp
    change (B + c • Matrix.vecMulVec q q).det = 0
    unfold c
    rw [pencil_det, div_mul_cancel₀ _ hn, add_neg_cancel]
  rw [e]
  exact ⟨ht, he⟩

end Q484.Height
