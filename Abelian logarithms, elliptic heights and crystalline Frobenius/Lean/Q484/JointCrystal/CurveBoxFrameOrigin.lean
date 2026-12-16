import Q484.JointCrystal.CurveBoxRegularFrame

namespace Q484.JointCrystal
open Q484.Crystal MvPolynomial Filter Topology WeierstrassCurve.Affine.CoordinateRing
open scoped nonZeroDivisors
noncomputable section
set_option maxHeartbeats 3000000

variable {K : Type} [NontriviallyNormedField K] [CharZero K] [DecidableEq K]
    {W : WeierstrassCurve.Affine K}
    {F G : W.FunctionField} {P : W.Point} {z z' : K}

theorem curveBoxAtNeg.unique (h : curveBoxAtNeg F P z) (h' : curveBoxAtNeg F P z') :
    z = z' := by
  obtain ⟨e,a,b,ha,hb,rfl⟩ := h
  obtain ⟨_,c,d,hc,hd,rfl⟩ := h'
  have eq : a*d = c*b := by
    apply IsFractionRing.injective W.CoordinateRing W.FunctionField
    rw [map_mul,map_mul,← ha,← hc]
    ring
  apply (div_eq_div_iff hb hd).mpr
  simpa only [map_mul] using congrArg (curveBoxPointEval e) eq

theorem curveBoxAtNeg.mul (h : curveBoxAtNeg F P z) (h' : curveBoxAtNeg G P z') :
    curveBoxAtNeg (F*G) P (z*z') := by
  obtain ⟨e,a,b,ha,hb,rfl⟩ := h
  obtain ⟨_,c,d,hc,hd,rfl⟩ := h'
  refine ⟨e,a*c,b*d,?_,by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
  · rw [map_mul,map_mul,mul_mul_mul_comm,ha,hc]
  · rw [map_mul,map_mul,div_mul_div_comm]

theorem curveBoxAtNeg.add (h : curveBoxAtNeg F P z) (h' : curveBoxAtNeg G P z') :
    curveBoxAtNeg (F+G) P (z+z') := by
  obtain ⟨e,a,b,ha,hb,rfl⟩ := h
  obtain ⟨_,c,d,hc,hd,rfl⟩ := h'
  refine ⟨e,a*d+c*b,b*d,?_,by rw [map_mul]; exact mul_ne_zero hb hd,?_⟩
  · rw [map_add,map_mul,map_mul,map_mul,← ha,← hc]
    ring
  · rw [map_add,map_mul,map_mul,map_mul]
    field_simp

theorem curveBoxAtNeg.const
    (e : W.Equation (affineCoords W P false) (-(affineCoords W P true))) (a : K) :
    curveBoxAtNeg (algebraMap K W.FunctionField a) P a := by
  refine ⟨e,algebraMap K W.CoordinateRing a,1,?_,by simp,?_⟩
  · rw [map_one,mul_one,IsScalarTower.algebraMap_apply K W.CoordinateRing W.FunctionField]
  · simp

def curveBoxOriginCoords (W : WeierstrassCurve.Affine K) : Bool → W.FunctionField :=
  let ρ := algebraMap W.CoordinateRing W.FunctionField
  fun j => (if j then 1 else ρ (XClass W 0)) / ρ (AdjoinRoot.root W.polynomial)

def curveBoxPointPair (W : WeierstrassCurve.Affine K) (P : W.Point) : Bool → K :=
  curveBoxOriginPair (-2 * affineCoords W P false / (2 * affineCoords W P true))
    (-2 * (2 * affineCoords W P true)⁻¹)

theorem curveBoxAtNeg.coord
    (e : W.Equation (affineCoords W P false) (-(affineCoords W P true)))
    (hn : affineCoords W P true ≠ 0) (j : Bool) :
    curveBoxAtNeg (curveBoxOriginCoords W j) P (curveBoxPointPair W P j) := by
  have hy : curveBoxPointEval e (AdjoinRoot.root W.polynomial) = -(affineCoords W P true) := by
    unfold curveBoxPointEval
    rw [AdjoinRoot.liftAlgHom_root]
  have hne : curveBoxPointEval e (AdjoinRoot.root W.polynomial) ≠ 0 := by
    rw [hy]; exact neg_ne_zero.mpr hn
  have nr : algebraMap W.CoordinateRing W.FunctionField (AdjoinRoot.root W.polynomial) ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective W.CoordinateRing W.FunctionField)).mpr
      (fun h => hne (by rw [h,map_zero]))
  refine ⟨e,if j then 1 else XClass W 0,AdjoinRoot.root W.polynomial,?_,hne,?_⟩
  · simp only [curveBoxOriginCoords,div_mul_cancel₀ _ nr,apply_ite (algebraMap W.CoordinateRing W.FunctionField),map_one]
  · rw [hy]
    cases j <;> simp [curveBoxPointPair,curveBoxOriginPair,curveBoxPointEval_X] <;> field_simp <;> ring

theorem curveBoxAtNeg.poly
    (e : W.Equation (affineCoords W P false) (-(affineCoords W P true)))
    (hn : affineCoords W P true ≠ 0) (f : MvPolynomial Bool K) :
    curveBoxAtNeg (aeval (curveBoxOriginCoords W) f) P (eval (curveBoxPointPair W P) f) := by
  induction f using MvPolynomial.induction_on with
  | C a => rw [aeval_C,eval_C]; exact curveBoxAtNeg.const e a
  | add f g hf hg => rw [map_add,map_add]; exact hf.add hg
  | mul_X f j hf => rw [map_mul,map_mul,aeval_X,eval_X]; exact hf.mul (curveBoxAtNeg.coord e hn j)

theorem curveBoxFrameOrigin {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    {M : Submonoid R} [IsLocalization M S]
    (π : MvPolynomial Bool K →+* R) (hs : Function.Surjective π)
    (φ : R →+* K) (hφ : ∀ b : M, φ b ≠ 0) (h0 : ∀ f, φ (π f) = eval 0 f)
    (ρ : S →+* W.FunctionField)
    (hρ : ∀ f, ρ (algebraMap R S (π f)) = aeval (curveBoxOriginCoords W) f)
    (u : S) (hu : curveBoxOriginValue φ hφ u = 1)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (U Q : W.Point) (q : K) (T : K → W.Point) (c : W.Point → K)
    (e : CurveBoxSectionIso U Q) (law : CurveBoxTestLaw U Q e c)
    (F : W.FunctionField)
    (hf : ∀ x : (curveBoxIdeal Q : Submodule W.CoordinateRing W.FunctionField),
      (e x : W.FunctionField) = F * (x : W.FunctionField))
    (reg : algebraMap K W.FunctionField q * F = curveBoxOriginCoords W false * ρ u)
    (ht : ∀ᶠ t in 𝓝[≠] (0 : K), T t ≠ 0 ∧ affineCoords W (T t) true ≠ 0 ∧
      affineCoords W (T t) false ≠ affineCoords W U false ∧
      affineCoords W (T t) false ≠ affineCoords W Q false) :
    CurveBoxRegularFrame U Q q T c := by
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj M u
  change u * algebraMap R S b.val = algebraMap R S a at hab
  obtain ⟨f,hf'⟩ := hs a
  obtain ⟨g,hg⟩ := hs b.val
  rw [← hf',← hg] at hab
  have hval (x : R) : curveBoxOriginValue φ hφ (algebraMap R S x) = φ x :=
    IsLocalization.lift_eq (fun b : M => isUnit_iff_ne_zero.mpr (hφ b)) x
  refine ⟨⟨e,law⟩,f,g,by rw [← h0,hg]; exact hφ b,?_,?_⟩
  · have h := congrArg (curveBoxOriginValue φ hφ : S →+* K) hab
    rw [map_mul,hu,one_mul,hval,hval,h0,h0] at h
    exact h.symm
  have h := congrArg ρ hab
  rw [map_mul,hρ,hρ] at h
  have eq : algebraMap K W.FunctionField q * F * aeval (curveBoxOriginCoords W) g =
      curveBoxOriginCoords W false * aeval (curveBoxOriginCoords W) f := by
    rw [reg,mul_assoc,h]
  filter_upwards [ht] with t ht'
  obtain ⟨nt,ny,du,dq⟩ := ht'
  have ep := curveBoxSlopeNegEquation W h₁ h₃ (T t) nt
  have atF := curveBoxSectionAt.eval U Q e F hf (T t) _ (law.read h₁ h₃ _ nt du dq)
  have left := ((curveBoxAtNeg.const ep q).mul atF).mul (curveBoxAtNeg.poly ep ny g)
  rw [eq] at left
  exact left.unique ((curveBoxAtNeg.coord ep ny false).mul (curveBoxAtNeg.poly ep ny f))

end
end Q484.JointCrystal
