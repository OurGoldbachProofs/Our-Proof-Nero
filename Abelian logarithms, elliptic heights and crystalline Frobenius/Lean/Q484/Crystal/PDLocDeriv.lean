import Q484.Crystal.PDAwayGen

namespace Q484.Crystal
open Polynomial TrivSqZeroExt
variable {R : Type*} [CommRing R] (V : WeierstrassCurve.Affine R)
    (A : Type*) [CommRing A] [Algebra R A] [Algebra V.CoordinateRing A]
    [IsScalarTower R V.CoordinateRing A]

theorem pdLocTangent (a b : A)
    (ht : algebraMap V.CoordinateRing A (pdFx V) * a +
      algebraMap V.CoordinateRing A (pdFy V) * b = 0) :
    ∃ f : V.CoordinateRing →ₐ[R] TrivSqZeroExt A A,
      (∀ t, (f t).fst = algebraMap V.CoordinateRing A t) ∧
      (f (AdjoinRoot.of V.polynomial X)).snd = a ∧
      (f (AdjoinRoot.root V.polynomial)).snd = b := by
  let u : TrivSqZeroExt A A := ⟨pdLocX V A,a⟩
  let v : TrivSqZeroExt A A := ⟨pdLocY V A,b⟩
  have uf : u.fst = pdLocX V A := rfl
  have vf : v.fst = pdLocY V A := rfl
  have us : u.snd = a := rfl
  have vs : v.snd = b := rfl
  have he : V.polynomial.eval₂ (aeval u : R[X] →ₐ[R] TrivSqZeroExt A A).toRingHom v = 0 := by
    simp only [WeierstrassCurve.Affine.polynomial,eval₂_sub,eval₂_add,eval₂_mul,
      eval₂_pow,eval₂_X,eval₂_C]
    change v^2 + aeval u (C V.a₁ * X + C V.a₃) * v -
      aeval u (X^3 + C V.a₂ * X^2 + C V.a₄ * X + C V.a₆) = 0
    simp only [map_add,map_mul,map_pow,aeval_X,aeval_C,pow_succ,pow_zero,one_mul]
    apply TrivSqZeroExt.ext
    · have eq := ((V.map (algebraMap R A)).equation_iff' _ _).mp (pdLocEquation V A)
      have fm (r s : TrivSqZeroExt A A) : (r*s).fst = r.fst*s.fst := rfl
      simp only [algebraMap_eq_inl',fst_sub,fst_add,fm,fst_inl,fst_zero]
      simp only [uf,vf]
      simp only [WeierstrassCurve.Affine.map,WeierstrassCurve.map_a₁,
        WeierstrassCurve.map_a₂,WeierstrassCurve.map_a₃,WeierstrassCurve.map_a₄,
        WeierstrassCurve.map_a₆] at eq
      linear_combination eq
    · have fm (r s : TrivSqZeroExt A A) : (r*s).fst = r.fst*s.fst := rfl
      have sm (r s : TrivSqZeroExt A A) : (r*s).snd = r.fst*s.snd + s.fst*r.snd := by
        rw [TrivSqZeroExt.snd_mul,op_smul_eq_smul,smul_eq_mul,smul_eq_mul]
      simp only [algebraMap_eq_inl',snd_sub,snd_add,sm,fst_add,fm,
        fst_inl,snd_inl,snd_zero]
      simp only [uf,vf,us,vs,pdLocX,pdLocY]
      simp only [pdFx,pdFy,map_add,map_sub,map_mul,map_pow,map_ofNat,
        ← IsScalarTower.algebraMap_apply] at ht
      linear_combination ht
  let f := AdjoinRoot.liftAlgHom V.polynomial (aeval u) v he
  have hx : f (AdjoinRoot.of V.polynomial X) = u :=
    (AdjoinRoot.liftAlgHom_of V.polynomial (aeval u) v he X).trans (aeval_X u)
  have hy : f (AdjoinRoot.root V.polynomial) = v :=
    AdjoinRoot.liftAlgHom_root V.polynomial (aeval u) v he
  refine ⟨f,?_,by rw [hx]; rfl,by rw [hy]; rfl⟩
  have e : (fstHom R A A).comp f = IsScalarTower.toAlgHom R V.CoordinateRing A := by
    apply AdjoinRoot.algHom_ext'
    · apply Polynomial.algHom_ext
      change (f (AdjoinRoot.of V.polynomial X)).fst = pdLocX V A
      rw [hx]
      rfl
    · change (f (AdjoinRoot.root V.polynomial)).fst = pdLocY V A
      rw [hy]
      rfl
  exact fun t => DFunLike.congr_fun e t

theorem pdLocDeriv (M : Submonoid V.CoordinateRing) [IsLocalization M A] (a b : A)
    (ht : algebraMap V.CoordinateRing A (pdFx V) * a +
      algebraMap V.CoordinateRing A (pdFy V) * b = 0) :
    ∃ d : Derivation R A A, d (pdLocX V A) = a ∧ d (pdLocY V A) = b := by
  obtain ⟨f,hf,hx,hy⟩ := pdLocTangent V A a b ht
  have hu : ∀ m : M, IsUnit (f.toRingHom m) := by
    intro m
    change IsUnit (f m)
    rw [isUnit_iff_isUnit_fst,hf]
    exact IsLocalization.map_units A m
  let g : A →+* TrivSqZeroExt A A := IsLocalization.lift hu
  have hg (t : V.CoordinateRing) : g (algebraMap V.CoordinateRing A t) = f t :=
    IsLocalization.lift_eq hu t
  have e : (fstHom R A A).toRingHom.comp g = RingHom.id A := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro t
    change (g (algebraMap V.CoordinateRing A t)).fst = algebraMap V.CoordinateRing A t
    rw [hg,hf]
  have first (x : A) : (g x).fst = x := DFunLike.congr_fun e x
  let G : A →ₐ[R] TrivSqZeroExt A A := { g with
    commutes' := fun r => by
      change g (algebraMap R A r) = _
      rw [IsScalarTower.algebraMap_apply R V.CoordinateRing A,hg,f.commutes] }
  let d : Derivation R A A := Derivation.mk'
    (((sndHom A A).restrictScalars R).comp G.toLinearMap) (by
      intro x y
      change (g (x*y)).snd = x * (g y).snd + y * (g x).snd
      rw [map_mul,snd_mul,first,first,op_smul_eq_smul,smul_eq_mul,smul_eq_mul])
  refine ⟨d,?_,?_⟩
  · change (g (algebraMap V.CoordinateRing A (AdjoinRoot.of V.polynomial X))).snd = a
    rw [hg,hx]
  · change (g (algebraMap V.CoordinateRing A (AdjoinRoot.root V.polynomial))).snd = b
    rw [hg,hy]

theorem pdLocDeriv_x (M : Submonoid V.CoordinateRing) [IsLocalization M A]
    (hy : IsUnit (algebraMap V.CoordinateRing A (pdFy V))) :
    ∃ d : Derivation R A A, d (pdLocX V A) = 1 := by
  obtain ⟨d,hd,_⟩ := pdLocDeriv V A M 1
    (-(↑hy.unit⁻¹ : A) * algebraMap V.CoordinateRing A (pdFx V)) (by
      rw [← mul_assoc,mul_neg,hy.mul_val_inv]; ring)
  exact ⟨d,hd⟩

theorem pdLocDeriv_y (M : Submonoid V.CoordinateRing) [IsLocalization M A]
    (hx : IsUnit (algebraMap V.CoordinateRing A (pdFx V))) :
    ∃ d : Derivation R A A, d (pdLocY V A) = 1 := by
  obtain ⟨d,_,hd⟩ := pdLocDeriv V A M
    (-(↑hx.unit⁻¹ : A) * algebraMap V.CoordinateRing A (pdFy V)) 1 (by
      rw [← mul_assoc,mul_neg,hx.mul_val_inv]; ring)
  exact ⟨d,hd⟩

end Q484.Crystal
