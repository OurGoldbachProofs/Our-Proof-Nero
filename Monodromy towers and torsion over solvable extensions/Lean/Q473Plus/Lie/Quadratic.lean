import Q473Plus.Lie.Tangent

namespace Q473Plus.Lie
open MvPolynomial
noncomputable section
variable {K V W ι : Type*} [Field K] [AddCommGroup V] [Module K V]
    [AddCommGroup W] [Module K W] [Fintype ι] (e : Module.Basis ι K V)

def linPoly (f : V →ₗ[K] K) : MvPolynomial ι K :=
  ∑ i, f (e i) • X i

theorem linEval (f : V →ₗ[K] K) (x : ι → K) :
    aeval x (linPoly e f) = f (e.equivFun.symm x) := by
  simp [linPoly,Module.Basis.equivFun_symm_apply,smul_eq_mul,mul_comm]

def vecDeriv (A : V →ₗ[K] V) : Derivation K (MvPolynomial ι K) (MvPolynomial ι K) :=
  mkDerivation K (fun i => linPoly e ((e.coord i).comp A))

theorem linTangent (f : V →ₗ[K] K) (A : V →ₗ[K] V) (x : ι → K) :
    aeval x (vecDeriv e A (linPoly e f)) = f (A (e.equivFun.symm x)) := by
  unfold linPoly
  have he (g : V →ₗ[K] K) : eval x (linPoly e g) = g (e.equivFun.symm x) := linEval e g x
  have expand (z : V) : (∑ i, f (e i) * e.repr z i) = f z := by
    simpa only [map_sum,map_smul,smul_eq_mul,mul_comm] using congrArg f (e.sum_repr z)
  simpa [vecDeriv,he] using expand (A (e.equivFun.symm x))

def quadPoly (B : V →ₗ[K] V →ₗ[K] K) : MvPolynomial ι K :=
  ∑ i, X i * linPoly e (B (e i))

theorem quadEval (B : V →ₗ[K] V →ₗ[K] K) (x : ι → K) :
    aeval x (quadPoly e B) = B (e.equivFun.symm x) (e.equivFun.symm x) := by
  simp only [quadPoly,map_sum,map_mul,aeval_X,linEval]
  simpa only [map_sum,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,smul_eq_mul] using
    congrArg (fun z => B z (e.equivFun.symm x)) (e.equivFun_symm_apply x).symm

theorem quadTangent (B : V →ₗ[K] V →ₗ[K] K) (A : V →ₗ[K] V) (x : ι → K) :
    aeval x (vecDeriv e A (quadPoly e B)) =
      B (A (e.equivFun.symm x)) (e.equivFun.symm x) +
      B (e.equivFun.symm x) (A (e.equivFun.symm x)) := by
  have hx (i : ι) : vecDeriv e A (X i) = linPoly e ((e.coord i).comp A) :=
    mkDerivation_X K (fun j => linPoly e ((e.coord j).comp A)) i
  simp only [quadPoly,map_sum,Derivation.leibniz,smul_eq_mul,map_add,map_mul,
    aeval_X,hx,linEval,linTangent,LinearMap.comp_apply,Finset.sum_add_distrib]
  rw [add_comm]
  have expand (z y : V) : B z y = ∑ i, e.coord i z * B (e i) y := by
    simpa only [map_sum,map_smul,LinearMap.smul_apply,LinearMap.sum_apply,smul_eq_mul,
      Module.Basis.coord_apply] using
      congrArg (fun w => B w y) (e.sum_repr z).symm
  rw [expand (A _),expand (e.equivFun.symm x)]
  have ev (i : ι) : e.coord i (e.equivFun.symm x) = x i :=
    congrFun (e.equivFun.apply_symm_apply x) i
  simp only [ev,mul_comm]

end
end Q473Plus.Lie

