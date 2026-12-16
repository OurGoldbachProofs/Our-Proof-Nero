import Q484.Signed.Normalization
import Q484.Signed.DirectionPR

namespace Q484.Signed
open Module

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι] (q : ι → L) (H : Sym2 ι → L)

theorem pair_ac
    (α β l m : K) (x y : L)
    (h0 : x + y * algebraMap K L α =
      (algebraMap K L l • (Matrix.of fun i j => H s(i,j))).det / (algebraMap K L m)^2)
    (h1 : x + y * (algebraMap K L α - algebraMap K L β) =
      (algebraMap K L l • ((Matrix.of fun i j => H s(i,j)) +
        Matrix.vecMulVec q q)).det / (algebraMap K L m)^2) :
    ∀ c : K, x + y * (algebraMap K L α - algebraMap K L β * algebraMap K L c) =
      signedRegulator q H (l ^ Fintype.card ι / m ^ 2) c := by
  have e0 := signedRegulator_det q H l m 0
  have e1 := signedRegulator_det q H l m 1
  simp only [map_zero, zero_smul, add_zero] at e0
  simp only [map_one, one_smul] at e1
  have a := h0.trans e0.symm
  have b := h1.trans e1.symm
  intro c
  simp only [signedRegulator, map_zero, map_one, zero_mul, add_zero, one_mul] at a b ⊢
  linear_combination (1 - algebraMap K L c) * a + algebraMap K L c * b

theorem pair_det
    (α β l m : K) (x y : L)
    (h0 : x + y * algebraMap K L α =
      (algebraMap K L l • (Matrix.of fun i j => H s(i,j))).det / (algebraMap K L m)^2)
    (h1 : x + y * (algebraMap K L α - algebraMap K L β) =
      (algebraMap K L l • ((Matrix.of fun i j => H s(i,j)) +
        Matrix.vecMulVec q q)).det / (algebraMap K L m)^2) :
    ∀ c : K, x + y * (algebraMap K L α - algebraMap K L β * algebraMap K L c) =
      (algebraMap K L l • ((Matrix.of fun i j => H s(i,j)) +
        algebraMap K L c • Matrix.vecMulVec q q)).det / (algebraMap K L m)^2 := by
  intro c
  exact (pair_ac q H α β l m x y h0 h1 c).trans (signedRegulator_det q H l m c)

variable {E ν : Type*} [CharZero L] [AddCommGroup E] [Module ℚ E]
  {U : Submodule ℚ E} (Q : E →ₗ[ℚ] L) (B : E →ₗ[ℚ] E →ₗ[ℚ] L)
  (d : Basis ι ℚ U)

theorem pair_basis
    (hq : ∀ i, q i = Q (d i)) (hH : ∀ i j, H s(i,j) = B (d i) (d j))
    (α β l m : K) (x y : L)
    (h0 : x + y * algebraMap K L α =
      (algebraMap K L l • (Matrix.of fun i j => H s(i,j))).det / (algebraMap K L m)^2)
    (h1 : x + y * (algebraMap K L α - algebraMap K L β) =
      (algebraMap K L l • ((Matrix.of fun i j => H s(i,j)) +
        Matrix.vecMulVec q q)).det / (algebraMap K L m)^2) :
    ∀ c : K, x + y * (algebraMap K L α - algebraMap K L β * algebraMap K L c) =
      algebraMap K L (l ^ Fintype.card ι / m ^ 2) *
        (basisPR Q B d false + algebraMap K L c * basisPR Q B d true) := by
  intro c
  rw [pair_ac q H α β l m x y h0 h1 c, signedRegulator, funext hq]
  have he : (Matrix.of fun i j => H s(i,j)) = (Matrix.of fun i j => B (d i) (d j)) := by
    ext i j
    exact hH i j
  rw [he]
  rfl

theorem pair_change [FiniteDimensional ℚ E] [Fintype ν] [DecidableEq ν]
    (d' : Basis ν ℚ U) :
    ∃ a : ℚ, a ≠ 0 ∧ ∀ c : L,
      basisPR Q B d false + c * basisPR Q B d true =
      algebraMap ℚ L (a ^ 2) * (basisPR Q B d' false + c * basisPR Q B d' true) := by
  obtain ⟨a, ha, he⟩ := basisPR_same Q B d d'
  refine ⟨a, ha, fun c => ?_⟩
  rw [he false, he true]
  ring

end Q484.Signed
