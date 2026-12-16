import Mathlib

namespace Q484.Curve
open Module
open scoped TensorProduct

set_option maxHeartbeats 1200000 in
theorem central_division_tensor_simple (K D F : Type*) [Field K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D]
    [Field F] [Algebra K F] : IsSimpleRing (F ⊗[K] D) := by
  classical
  let b := Module.Free.chooseBasis K F
  let e := TensorProduct.equivFinsuppOfBasisLeft (N := D) b
  have hl (d : D) (x : F ⊗[K] D) (i) : e ((1 ⊗ₜ[K] d) * x) i = d * e x i := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [mul_add, map_add, Finsupp.add_apply, hx, hy]
    | tmul a c =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, e,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, mul_smul_comm]
  have hr (d : D) (x : F ⊗[K] D) (i) : e (x * (1 ⊗ₜ[K] d)) i = e x i * d := by
    induction x using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [add_mul, map_add, Finsupp.add_apply, hx, hy]
    | tmul a c =>
      simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, e,
        TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply, smul_mul_assoc]
  apply IsSimpleRing.of_eq_bot_or_eq_top
  intro I
  rw [or_iff_not_imp_left, ← I.one_mem_iff]
  intro H
  obtain ⟨x₀,h₀,hx₀ : x₀ ≠ 0⟩ := SetLike.exists_of_lt (bot_lt_iff_ne_bot.mpr H : ⊥ < I)
  let S := {x : F ⊗[K] D | x ∈ I ∧ x ≠ 0}
  have hex : ∃ n : ℕ, ∃ x ∈ S, (e x).support.card = n := ⟨_,x₀,⟨h₀,hx₀⟩,rfl⟩
  obtain ⟨x,⟨hx,hne⟩,hxcard⟩ := Nat.find_spec hex
  have hmin (w : F ⊗[K] D) (hw : w ∈ S) : (e x).support.card ≤ (e w).support.card := by
    rw [hxcard]
    exact Nat.find_min' hex ⟨w,hw,rfl⟩
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr ((map_ne_zero_iff e e.injective).mpr hne)
  let y := (1 ⊗ₜ[K] (e x i)⁻¹) * x
  have hy : y ∈ I := I.mul_mem_left _ _ hx
  have hyi : e y i = 1 := by
    unfold y
    rw [hl,inv_mul_cancel₀ (Finsupp.mem_support_iff.mp hi)]
  have hc (d : D) : (1 ⊗ₜ[K] d) * y - y * (1 ⊗ₜ[K] d) = 0 := by
    by_contra h
    apply (not_lt_of_ge (hmin _ ⟨I.sub_mem (I.mul_mem_left _ _ hy) (I.mul_mem_right _ _ hy),h⟩))
    apply Finset.card_lt_card
    constructor
    · intro j hj
      simp only [Finsupp.mem_support_iff,map_sub,Finsupp.sub_apply,hl,hr] at hj
      rw [Finsupp.mem_support_iff]
      intro hj0
      apply hj
      simp [y,hl,hj0]
    · intro hsub
      have := hsub hi
      simp [Finsupp.mem_support_iff,hl,hr,hyi] at this
  have hscalar (j) : ∃ a : K, e y j = algebraMap K D a := by
    apply (Algebra.IsCentral.mem_center_iff K).mp
    rw [Subalgebra.mem_center_iff]
    intro d
    have h := congrArg (fun z => e z j) (sub_eq_zero.mp (hc d))
    simpa only [hl,hr] using h
  choose a ha using hscalar
  let v := ∑ j ∈ (e y).support, a j • b j
  have hv : y = v ⊗ₜ[K] (1 : D) := by
    apply e.injective
    ext j
    rw [show e (v ⊗ₜ[K] (1 : D)) j = b.repr v j • (1 : D) from
      TensorProduct.equivFinsuppOfBasisLeft_apply_tmul_apply b v 1 j]
    by_cases hj : j ∈ (e y).support
    · have hjv : b.repr v j = a j := by
        simp [v, Finsupp.finsetSum_apply, Finsupp.single_apply, hj]
      rw [hjv,Algebra.smul_def,mul_one,ha j]
    · have hz := Finsupp.notMem_support_iff.mp hj
      simp [v, Finsupp.finsetSum_apply, Finsupp.single_apply, hj, hz]
  have hv0 : v ≠ 0 := by
    intro h
    simp [hv,h] at hyi
  have hi' := I.mul_mem_left (v⁻¹ ⊗ₜ[K] (1 : D)) _ hy
  simpa only [hv,Algebra.TensorProduct.tmul_mul_tmul,inv_mul_cancel₀ hv0,one_mul,
    Algebra.TensorProduct.one_def] using hi'

theorem division_central_split (K D F : Type*) [Field K] [CharZero K]
    [DivisionRing D] [Algebra K D] [Algebra.IsCentral K D] [FiniteDimensional K D]
    [Field F] [IsAlgClosed F] [Algebra K F] :
    ∃ n : ℕ, Nonempty ((F ⊗[K] D) ≃ₐ[F] Matrix (Fin n) (Fin n) F) ∧
      n ^ 2 = finrank K D := by
  letI := central_division_tensor_simple K D F
  obtain ⟨n,_,⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed F (F ⊗[K] D)
  refine ⟨n,⟨e⟩,?_⟩
  have h := e.toLinearEquiv.finrank_eq
  rw [Module.finrank_baseChange] at h
  have hm : finrank F (Matrix (Fin n) (Fin n) F) = n * n := by
    change finrank F (Fin n → Fin n → F) = _
    rw [Module.finrank_pi_fintype]
    simp [Module.finrank_pi]
  simpa [sq,hm] using h.symm

end Q484.Curve


