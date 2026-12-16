import Mathlib

/-! Q484, lines 2292–2298 and 2368–2383. The final coordinate is none.
The logarithm is expressed in the given rationalized coordinates. -/
namespace Q484.Height

noncomputable section
variable {ι K : Type*} [Field K] [DecidableEq ι]

def kernelExtend (x : ι → K) : Option ι → K
  | none => 0
  | some i => x i

variable (L : (Option ι → K) →ₗ[K] K)
  (h : L (Pi.single none 1) ≠ 0)

def kernelLift (x : ι → K) : Option ι → K :=
  kernelExtend x - (L (kernelExtend x) / L (Pi.single none 1)) • Pi.single none 1

include h in
theorem kernelLift_mem (x : ι → K) : kernelLift L x ∈ LinearMap.ker L := by
  rw [LinearMap.mem_ker, kernelLift, map_sub, map_smul, smul_eq_mul,
    div_mul_cancel₀ _ h, sub_self]

theorem kernelLift_some (x : ι → K) (i : ι) : kernelLift L x (some i) = x i := by
  simp [kernelLift, kernelExtend, Pi.single_apply]

include h in
theorem kernel_tail_injective :
    Function.Injective (fun x : LinearMap.ker L => fun i : ι => x.val (some i)) := by
  intro x y he
  have hd : x.val - y.val = (x.val none - y.val none) • Pi.single none 1 := by
    funext j
    cases j with
    | none => simp
    | some i =>
      have hi : x.val (some i) = y.val (some i) := congrFun he i
      simp [hi, Pi.single_apply]
  have hz := congrArg L hd
  rw [map_sub, LinearMap.mem_ker.mp x.property, LinearMap.mem_ker.mp y.property,
    sub_zero, map_smul, smul_eq_mul] at hz
  have hc := (mul_eq_zero.mp hz.symm).resolve_right h
  apply Subtype.ext
  exact sub_eq_zero.mp (hd.trans (by rw [hc, zero_smul]))

def kernelCoordinates (hL : L (Pi.single none 1) ≠ 0) :
    (ι → K) ≃ₗ[K] LinearMap.ker L where
  toFun x := ⟨kernelLift L x, kernelLift_mem L hL x⟩
  invFun x i := x.val (some i)
  left_inv x := funext (kernelLift_some L x)
  right_inv x := by
    apply kernel_tail_injective L hL
    exact funext (kernelLift_some L (fun i => x.val (some i)))
  map_add' x y := by
    apply kernel_tail_injective L hL
    funext i
    change kernelLift L (x + y) (some i) =
      kernelLift L x (some i) + kernelLift L y (some i)
    simp only [kernelLift_some, Pi.add_apply]
  map_smul' a x := by
    apply kernel_tail_injective L hL
    funext i
    change kernelLift L (a • x) (some i) = a • kernelLift L x (some i)
    simp only [kernelLift_some, Pi.smul_apply]

variable [Fintype ι]

def logKernelBasis (hL : L (Pi.single none 1) ≠ 0) :
    Module.Basis ι K (LinearMap.ker L) :=
  (Pi.basisFun K ι).map (kernelCoordinates L hL)

theorem logKernelBasis_apply (i : ι) :
    (logKernelBasis L h i).val = Pi.single (some i) 1 -
      (L (Pi.single (some i) 1) / L (Pi.single none 1)) • Pi.single none 1 := by
  have he : kernelExtend (Pi.basisFun K ι i) = Pi.single (some i) 1 := by
    funext j
    cases j <;> simp [kernelExtend, Pi.basisFun_apply, Pi.single_apply]
  rw [logKernelBasis, Module.Basis.map_apply]
  change kernelLift L (Pi.basisFun K ι i) = _
  rw [kernelLift, he]

theorem logKernelBasis_pairing
    (B : (Option ι → K) →ₗ[K] (Option ι → K) →ₗ[K] K) (i j : ι) :
    B (logKernelBasis L h i).val (logKernelBasis L h j).val =
      B (Pi.single (some i) 1) (Pi.single (some j) 1) -
      L (Pi.single (some i) 1) / L (Pi.single none 1) *
        B (Pi.single none 1) (Pi.single (some j) 1) -
      L (Pi.single (some j) 1) / L (Pi.single none 1) *
        B (Pi.single (some i) 1) (Pi.single none 1) +
      L (Pi.single (some i) 1) / L (Pi.single none 1) *
        (L (Pi.single (some j) 1) / L (Pi.single none 1)) *
        B (Pi.single none 1) (Pi.single none 1) := by
  simp only [logKernelBasis_apply, map_sub, map_smul, LinearMap.sub_apply,
    LinearMap.smul_apply, smul_eq_mul]
  ring

end
end Q484.Height
