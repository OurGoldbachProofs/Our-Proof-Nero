import Q473Plus.Exact.LeadingIterate
import Q473Plus.CostBlocks
import Q473Plus.Surface.BlockSymplectic
namespace Q473Plus.Exact.Words
open Matrix Q473Plus.Surface
variable {p n t : ℕ} [Fact p.Prime]

def lieBlocks (R : Type*) [CommRing R] (n : ℕ) :
    Matrix (Fin n) (Fin n) R →ₗ[R] Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) R where
  toFun X := fromBlocks X 0 0 (-X.transpose)
  map_add' := by intro X Y; ext (i|i) (j|j) <;> simp [add_comm]
  map_smul' := by intro a X; ext (i|i) (j|j) <;> simp

theorem lieBlocks_bracket {R : Type*} [CommRing R] (X Y : Matrix (Fin n) (Fin n) R) :
    lieBlocks R n (X*Y-Y*X) =
    lieBlocks R n X * lieBlocks R n Y - lieBlocks R n Y * lieBlocks R n X := by
  simp only [lieBlocks,LinearMap.coe_mk,AddHom.coe_mk,fromBlocks_multiply,
    transpose_sub,transpose_mul,neg_mul_neg,neg_sub]
  ext (i|i) (j|j) <;> simp

theorem inverse_quadratic {R : Type*} [Ring R] (X : R) (u : Rˣ) (e : u.val = 1+X) :
    (u⁻¹).val - 1 + X = X*X*(u⁻¹).val := by
  have h : X * (u⁻¹).val = 1 - (u⁻¹).val := by
    have h := u.mul_inv
    rw [e,add_mul,one_mul] at h
    exact eq_sub_of_add_eq' h
  rw [mul_assoc,h,mul_sub,mul_one,h]
  abel

theorem unit_one_weight {X : Matrix (Fin n) (Fin n) ℤ_[p]}
    (ht : 30*n ≤ t) (hx : X ∈ weightSL (p : ℤ_[p]) n t) :
    ∃ u : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ, u.val = 1+X ∧
      ∃ Y, (u⁻¹).val - 1 + X = (p : ℤ_[p])^(t/n+12) • Y := by
  have div (i j : Fin n) : (p : ℤ_[p])^(t/n) ∣ X i j := by
    apply dvd_trans _ (hx.2 i j)
    apply pow_dvd_pow
    unfold cost entryDepth
    omega
  choose A ha using div
  let M := Matrix.of A
  have eq : X = (p : ℤ_[p])^(t/n) • M := Matrix.ext fun i j => ha i j
  have pos (i : Fin n) : 30 ≤ t/n := (Nat.le_div_iff_mul_le (Nat.zero_lt_of_lt i.isLt : 0 < n)).mpr ht
  have reduced : (PadicInt.toZMod (p := p)).mapMatrix (1+X) = 1 := by
    rw [map_add,map_one,add_eq_left]
    ext i j
    change PadicInt.toZMod (X i j) = 0
    rw [ha,map_mul,map_pow,map_natCast,CharP.cast_eq_zero (ZMod p) p,
      zero_pow (by have := pos i; omega),zero_mul]
  have unit : IsUnit (1+X).det := by
    rw [← IsLocalRing.notMem_maximalIdeal, ← PadicInt.ker_toZMod, RingHom.mem_ker,
      RingHom.map_det,reduced,Matrix.det_one]
    exact one_ne_zero
  let u : (Matrix (Fin n) (Fin n) ℤ_[p])ˣ :=
    ⟨1+X,(1+X)⁻¹,Matrix.mul_nonsing_inv _ unit,Matrix.nonsing_inv_mul _ unit⟩
  refine ⟨u,rfl,?_⟩
  rw [inverse_quadratic X u rfl]
  by_cases hn : 0 < n
  · have a := pos ⟨0,hn⟩
    refine ⟨(p : ℤ_[p])^(t/n-12) • (M*M*(u⁻¹).val),?_⟩
    rw [eq,smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,smul_smul,smul_smul,
      ← pow_add,← pow_add,show t/n+12+(t/n-12)=t/n+t/n by omega]
  · refine ⟨0,?_⟩
    ext i
    exact (hn (Nat.zero_lt_of_lt i.isLt)).elim
end Q473Plus.Exact.Words
