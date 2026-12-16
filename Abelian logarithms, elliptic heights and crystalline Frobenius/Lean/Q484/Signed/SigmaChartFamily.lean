import Q484.Signed.SigmaFiniteChart
import Q484.Signed.SigmaCoordinate
import Q484.Crystal.TraceQuadraticBasis

namespace Q484.Signed
open WeierstrassCurve.Affine Q484.Crystal

variable {K : Type*} [Field K]

private theorem sigma_algebraic_constant [IsAlgClosed K] {L : Type*} [Field L] [Algebra K L]
    (r : L) (hr : IsAlgebraic K r) : ∃ a : K, algebraMap K L a = r := by
  have hm : r ∈ algebraicClosure K L := mem_algebraicClosure_iff.mpr hr
  letI : Algebra.IsAlgebraic K (algebraicClosure K L) := by
    constructor
    intro z
    obtain ⟨p,hp,he⟩ := mem_algebraicClosure_iff.mp z.property
    refine ⟨p,hp,?_⟩
    let j : (algebraicClosure K L) →ₐ[K] L := (algebraicClosure K L).toSubalgebra.val
    refine (show Function.Injective j from Subtype.val_injective) ?_
    rw [map_zero, ← Polynomial.aeval_algHom_apply]
    exact he
  have hs : Function.Bijective (algebraMap K (algebraicClosure K L)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  obtain ⟨a,ha⟩ := hs.2 ⟨r,hm⟩
  exact ⟨a,congrArg Subtype.val ha⟩

set_option maxHeartbeats 1400000 in
theorem sigma_chord_transcendental [IsAlgClosed K] (E : WeierstrassCurve K)
    (u w : LaurentSeries K) (ou : u.order = -2) (ow : w.order = -3)
    (src : (E.map (algebraMap K (LaurentSeries K))).toAffine.Equation u w)
    (x y : K) (h : E.toAffine.Nonsingular x y) (r s : LaurentSeries K)
    (hc : chordEquations (E.map (algebraMap K (LaurentSeries K))) u w
        (algebraMap K (LaurentSeries K) x) (algebraMap K (LaurentSeries K) y) r s) :
    Transcendental K r := by
  intro hr
  obtain ⟨a,he⟩ := sigma_algebraic_constant r hr
  have eq := hc.1
  rw [← he] at eq
  rw [equation_iff] at src
  simp only [WeierstrassCurve.map] at eq src
  obtain ⟨_,hb,hc',_,_,hf⟩ := trace_quadratic_basis (AlgHom.id K (LaurentSeries K)) u w ou ow
    0 (a-x) (-(2*x*a + E.a₄ - E.a₁*y + 2*E.a₂*x + x^2))
    (x^2*a - (E.a₆ + y^2 + E.a₁*y*x - E.a₂*x^2 - x^3)) 0 (E.a₃ + 2*y + E.a₁*x) (by
      simp only [map_zero, map_neg, map_mul, map_add, map_sub, map_pow, map_ofNat]
      linear_combination eq + src)
  have ha' := sub_eq_zero.mp hb
  rw [ha'] at hc'
  exact ((nonsingular_iff' ..).mp h).2.elim
    (fun hn => hn (by linear_combination hc')) (fun hn => hn (by linear_combination hf))

variable (E : WeierstrassCurve K) (U : Type*) [Field U] [Algebra K U]
    [Algebra E.toAffine.CoordinateRing U] [IsScalarTower K E.toAffine.CoordinateRing U]
    [IsFractionRing E.toAffine.CoordinateRing U]

set_option maxHeartbeats 900000 in
theorem sigma_chart_lift (r s : LaurentSeries K) (ht : Transcendental K r)
    (hr : (E.map (algebraMap K (LaurentSeries K))).toAffine.Equation r s) :
    ∃ f : U →ₐ[K] LaurentSeries K,
      f (algebraMap E.toAffine.CoordinateRing U
        (AdjoinRoot.of E.toAffine.polynomial Polynomial.X)) = r ∧
      f (algebraMap E.toAffine.CoordinateRing U (AdjoinRoot.root E.toAffine.polynomial)) = s := by
  rw [equation_iff] at hr
  obtain ⟨e,ex,ey⟩ := primeToPChartEquiv E.toAffine r s ht hr
  let g := (Algebra.adjoin K ({r,s} : Set (LaurentSeries K))).val.comp e.toAlgHom
  have hi : Function.Injective g := Subtype.val_injective.comp e.injective
  let f : U →ₐ[K] LaurentSeries K := IsFractionRing.liftAlgHom (g := g) hi
  have h (a : E.toAffine.CoordinateRing) : f (algebraMap E.toAffine.CoordinateRing U a) = g a :=
    IsFractionRing.lift_algebraMap (K := U) (g := g.toRingHom) hi a
  exact ⟨f,(h _).trans ex,(h _).trans ey⟩

set_option maxHeartbeats 1300000 in
theorem sigma_chart_family [IsAlgClosed K] [E.IsElliptic]
    (u w : LaurentSeries K) (ou : u.order = -2) (ow : w.order = -3)
    (src : (E.map (algebraMap K (LaurentSeries K))).toAffine.Equation u w) :
    let X₀ := algebraMap E.toAffine.CoordinateRing U (AdjoinRoot.of E.toAffine.polynomial Polynomial.X)
    let Y₀ := algebraMap E.toAffine.CoordinateRing U (AdjoinRoot.root E.toAffine.polynomial)
    ∃ F : E.toAffine.Point → U →ₐ[K] LaurentSeries K,
      F 0 X₀ = u ∧ F 0 Y₀ = w ∧ ∀ x y : K, ∀ h : E.toAffine.Nonsingular x y,
        traceExpansion (F (Point.some x y h) X₀) x ∧ traceExpansion (F (Point.some x y h) Y₀) y := by
  classical
  intro X₀ Y₀
  obtain ⟨f,hx,hy⟩ := sigma_chart_lift E U u w
    (trace_transcendental (AlgHom.id K (LaurentSeries K)) u ou) src
  have fin (x y : K) (h : E.toAffine.Nonsingular x y) :
      ∃ g : U →ₐ[K] LaurentSeries K, traceExpansion (g X₀) x ∧ traceExpansion (g Y₀) y := by
    obtain ⟨r,s,hr,hc,ha,hb⟩ := sigma_finite_chart E u w ou ow src x y h
    obtain ⟨g,hg,hg'⟩ := sigma_chart_lift E U r s
      (sigma_chord_transcendental E u w ou ow src x y h r s hc) hr.1
    exact ⟨g,hg.symm ▸ ha,hg'.symm ▸ hb⟩
  let F : E.toAffine.Point → U →ₐ[K] LaurentSeries K
    | .zero => f
    | .some x y h => (fin x y h).choose
  exact ⟨F,hx,hy,fun x y h => (fin x y h).choose_spec⟩

end Q484.Signed
