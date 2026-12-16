import Q484.Crystal.PDInfinityRing

namespace Q484.Crystal
open Polynomial TrivSqZeroExt
variable {R : Type*} [CommRing R] (V : WeierstrassCurve.Affine R)
    (A : Type*) [CommRing A] [Algebra R A] [Algebra (pdInfinityRing V) A]
    [IsScalarTower R (pdInfinityRing V) A]

theorem pdInfTangent (a b : A)
    (ht : pdInfinityFx V (pdInfX V A) (pdInfZ V A) * a +
      pdInfinityFz V (pdInfX V A) (pdInfZ V A) * b = 0) :
    ∃ f : (pdInfinityRing V) →ₐ[R] TrivSqZeroExt A A,
      (∀ t, (f t).fst = algebraMap (pdInfinityRing V) A t) ∧
      (f (AdjoinRoot.of (pdInfinityPolynomial V) X)).snd = a ∧
      (f (AdjoinRoot.root (pdInfinityPolynomial V))).snd = b := by
  let u : TrivSqZeroExt A A := ⟨pdInfX V A,a⟩
  let v : TrivSqZeroExt A A := ⟨pdInfZ V A,b⟩
  have uf : u.fst = pdInfX V A := rfl
  have vf : v.fst = pdInfZ V A := rfl
  have us : u.snd = a := rfl
  have vs : v.snd = b := rfl
  have he : (pdInfinityPolynomial V).eval₂ (aeval u : R[X] →ₐ[R] TrivSqZeroExt A A).toRingHom v = 0 := by
    rw [pdInfinity_eval]
    simp only [pdInfinityEq,pow_succ,pow_zero,one_mul]
    have fm (r s : TrivSqZeroExt A A) : (r*s).fst = r.fst*s.fst := rfl
    apply TrivSqZeroExt.ext
    · have eq := pdInfEquation V A
      simp only [algebraMap_eq_inl',fst_sub,fst_add,fm,fst_inl,fst_zero,uf,vf]
      unfold pdInfinityEq at eq
      linear_combination eq
    · have sm (r s : TrivSqZeroExt A A) : (r*s).snd = r.fst*s.snd + s.fst*r.snd := by
        rw [TrivSqZeroExt.snd_mul,op_smul_eq_smul,smul_eq_mul,smul_eq_mul]
      simp only [algebraMap_eq_inl',snd_sub,snd_add,sm,fst_add,fm,
        fst_inl,snd_inl,snd_zero,uf,vf,us,vs]
      unfold pdInfinityFx pdInfinityFz at ht
      linear_combination ht
  let f := AdjoinRoot.liftAlgHom (pdInfinityPolynomial V) (aeval u) v he
  have hx : f (AdjoinRoot.of (pdInfinityPolynomial V) X) = u :=
    (AdjoinRoot.liftAlgHom_of (pdInfinityPolynomial V) (aeval u) v he X).trans (aeval_X u)
  have hy : f (AdjoinRoot.root (pdInfinityPolynomial V)) = v :=
    AdjoinRoot.liftAlgHom_root (pdInfinityPolynomial V) (aeval u) v he
  refine ⟨f,?_,by rw [hx]; rfl,by rw [hy]; rfl⟩
  have e : (fstHom R A A).comp f = IsScalarTower.toAlgHom R (pdInfinityRing V) A := by
    apply AdjoinRoot.algHom_ext'
    · apply Polynomial.algHom_ext
      change (f (AdjoinRoot.of (pdInfinityPolynomial V) X)).fst = pdInfX V A
      rw [hx]
      rfl
    · change (f (AdjoinRoot.root (pdInfinityPolynomial V))).fst = pdInfZ V A
      rw [hy]
      rfl
  exact fun t => DFunLike.congr_fun e t

theorem pdInfDeriv (M : Submonoid (pdInfinityRing V)) [IsLocalization M A] (a b : A)
    (ht : pdInfinityFx V (pdInfX V A) (pdInfZ V A) * a +
      pdInfinityFz V (pdInfX V A) (pdInfZ V A) * b = 0) :
    ∃ d : Derivation R A A, d (pdInfX V A) = a ∧ d (pdInfZ V A) = b := by
  obtain ⟨f,hf,hx,hy⟩ := pdInfTangent V A a b ht
  have hu : ∀ m : M, IsUnit (f.toRingHom m) := by
    intro m
    change IsUnit (f m)
    rw [isUnit_iff_isUnit_fst,hf]
    exact IsLocalization.map_units A m
  let g : A →+* TrivSqZeroExt A A := IsLocalization.lift hu
  have hg (t : (pdInfinityRing V)) : g (algebraMap (pdInfinityRing V) A t) = f t :=
    IsLocalization.lift_eq hu t
  have e : (fstHom R A A).toRingHom.comp g = RingHom.id A := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro t
    change (g (algebraMap (pdInfinityRing V) A t)).fst = algebraMap (pdInfinityRing V) A t
    rw [hg,hf]
  have first (x : A) : (g x).fst = x := DFunLike.congr_fun e x
  let G : A →ₐ[R] TrivSqZeroExt A A := { g with
    commutes' := fun r => by
      change g (algebraMap R A r) = _
      rw [IsScalarTower.algebraMap_apply R (pdInfinityRing V) A,hg,f.commutes] }
  let d : Derivation R A A := Derivation.mk'
    (((sndHom A A).restrictScalars R).comp G.toLinearMap) (by
      intro x y
      change (g (x*y)).snd = x * (g y).snd + y * (g x).snd
      rw [map_mul,snd_mul,first,first,op_smul_eq_smul,smul_eq_mul,smul_eq_mul])
  refine ⟨d,?_,?_⟩
  · change (g (algebraMap (pdInfinityRing V) A (AdjoinRoot.of (pdInfinityPolynomial V) X))).snd = a
    rw [hg,hx]
  · change (g (algebraMap (pdInfinityRing V) A (AdjoinRoot.root (pdInfinityPolynomial V)))).snd = b
    rw [hg,hy]

theorem pdInfDeriv_x [IsLocalization.Away (pdInfPartial V) A] :
    ∃ d : Derivation R A A, d (pdInfX V A) = 1 := by
  have hz := pdInfUnit V A
  obtain ⟨d,hd,_⟩ := pdInfDeriv V A (Submonoid.powers (pdInfPartial V)) 1
    (-(↑hz.unit⁻¹ : A) * pdInfinityFx V (pdInfX V A) (pdInfZ V A)) (by
      rw [← mul_assoc,mul_neg,hz.mul_val_inv]; ring)
  exact ⟨d,hd⟩

end Q484.Crystal
