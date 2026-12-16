import Q484.Curve.QuotientEvaluation
import Q484.Geometry.Milne
import Q484.Geometry.MonHom
import Q484.Rank.TangentMono

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Spread Q484.Local
open scoped CategoryTheory.MonObj
noncomputable section
variable {K : Type} [Field K] [IsAlgClosed K]

private theorem quasi_of_etale {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : f.Etale) : f.QuasiFinite := by
  letI := f.toAlgebra
  haveI : Algebra.Etale R S := hf
  change Algebra.QuasiFinite R S
  infer_instance

omit [IsAlgClosed K] in
theorem augmented_isogeny (C B : AbelianVariety K) (π : C.variety ⟶ B.variety)
    [Etale π.left] : IsFinite π.left ∧ Surjective π.left := by
  have : LocallyQuasiFinite π.left := by
    constructor
    intro U hU V hV e
    exact quasi_of_etale _ (π.left.etale_appLE hU hV e)
  have : IsProper (π.left ≫ B.variety.hom) := by rw [Over.w]; infer_instance
  have : IsProper π.left := IsProper.of_comp π.left B.variety.hom
  have : ConnectedSpace ↥B.variety.left := B.connected_base
  have : ConnectedSpace ↥C.variety.left := C.connected_base
  have hc : IsClopen (Set.range π.left) := by
    rw [← Set.image_univ]
    exact ⟨π.left.isClosedMap _ isClosed_univ, π.left.isOpenMap _ isOpen_univ⟩
  exact ⟨IsFinite.of_isProper_of_locallyQuasiFinite _,
    ⟨Set.range_eq_univ.mp (hc.eq_univ (Set.range_nonempty _))⟩⟩

set_option backward.isDefEq.respectTransparency false in
theorem augmented_evaluation (C B Q : AbelianVariety K)
    (π : C.variety ⟶ B.variety) [IsMonHom π] [Etale π.left]
    (r : C.variety ⟶ Q.variety) [IsMonHom r]
    (P : B.points) (y : Q.points) (z : C.points) (m : ℕ) (hm : 0 < m)
    (hp : mapPoints C B π z = m • P) (hy : mapPoints C Q r z = m • y) :
    ∃ (f : B.variety ⟶ Q.variety) (_ : IsMonHom f) (n : ℕ), 0 < n ∧
      mapPoints B Q f P = n • y := by
  obtain ⟨hfin,hs⟩ := augmented_isogeny C B π
  obtain ⟨n,g,u,hn,hg,hcomp,_,_⟩ := quotient_isogeny_inverse C B π
  have : IsMonHom (B.multiplication m) := by
      apply isMonHom_of_additive
      intro T x y
      rw [B.multiplication_apply,B.multiplication_apply,B.multiplication_apply,smul_add]
      rfl
  refine ⟨B.multiplication m ≫ g ≫ r,inferInstance,n*m,Nat.mul_pos hn hm,?_⟩
  · have e : P.toMul ≫ B.multiplication m = z.toMul ≫ π := by
      rw [B.multiplication_apply,natCast_zsmul]
      exact congrArg Additive.toMul hp.symm
    apply Additive.toMul.injective
    change P.toMul ≫ B.multiplication m ≫ g ≫ r = _
    rw [← Category.assoc,e,Category.assoc,← Category.assoc π,hcomp,
      ← Category.assoc,C.multiplication_apply,natCast_zsmul]
    exact congrArg Additive.toMul ((map_nsmul (mapPoints C Q r) n z).trans
      (by rw [hy,mul_smul]))

open MvPolynomial
set_option maxHeartbeats 900000 in
theorem augmented_chart_bijective [CharZero K]
    {L : Type} [Field L] [Algebra K L] {d b : ℕ} {J τ : Type} [Fintype J]
    (C B Q : AbelianVariety K)
    (π : C.variety ⟶ B.variety) [IsMonHom π]
    (r : C.variety ⟶ Q.variety) [IsMonHom r]
    (D : B.parameters (Fin d)) (E : Q.parameters (Fin b))
    (M : Matrix (Fin b) J (MvPolynomial (Fin d) K))
    {x : Fin d → L} (hx : AlgebraicIndependent K x)
    (N : Matrix (Fin b) (Option J) (MvPolynomial τ K))
    {u : τ → L} (hu : AlgebraicIndependent K u)
    (orig : ∀ i j, aeval u (N i (some j)) = aeval x (M i j))
    (added : (fun i => aeval u (N i none)) ∈ columnsAt M x) :
    let a := chartDerivative (D.pull π (MonObj.one_comp (X := fieldSource K) π))
    let c := chartDerivative (E.pull r (MonObj.one_comp (X := fieldSource K) r))
    Function.Surjective a →
    Function.Injective (a.prod c) →
    (∀ v, ∃ w : τ → K, (∀ i j, aeval w (N i (some j)) = aeval (a v) (M i j)) ∧
      ∀ i, aeval w (N i none) = c v i) →
    ((∀ v, a v = 0 → (fun i => algebraMap K L (c v i)) ∈ columnsAt M x) →
      ∀ v, a v = 0 → c v = 0) →
    Function.Bijective a := by
  intro a c onto joint param maximal
  let T := LinearMap.range (a.prod c)
  let U := (LinearMap.ker a).map c
  have h := vertical_of_augmented_parameters M hx N hu orig added T U
    (by
      intro y
      obtain ⟨v,rfl⟩ := onto y
      exact ⟨c v,v,rfl⟩)
    (by
      rintro _ ⟨v,hv,rfl⟩
      exact ⟨v,Prod.ext (LinearMap.mem_ker.mp hv) rfl⟩)
    (by
      rintro y z ⟨v,hv⟩
      have he : a v = y ∧ c v = z := Prod.mk.inj hv
      rw [← he.1,← he.2]
      exact param v)
  have kill := maximal (fun v hv => h _ ⟨v,LinearMap.mem_ker.mpr hv,rfl⟩)
  refine ⟨(injective_iff_map_eq_zero a).mpr ?_,onto⟩
  intro v hv
  apply joint
  rw [map_zero]
  exact Prod.ext hv (kill v hv)

#print axioms augmented_chart_bijective
#print axioms augmented_evaluation
end
end Q484.Curve
