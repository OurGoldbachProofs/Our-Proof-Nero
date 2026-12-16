import Q484.Signed.MarkedAC
import Q484.Signed.Reciprocity

namespace Q484.Signed
open PowerSeries
open scoped Matrix

/- The signed initial quotient only needs the common arithmetic fraction,
the two root reciprocity laws and the arithmetic initial vector. -/
set_option maxHeartbeats 1100000 in
theorem direction_ac_ratio {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype ι] [DecidableEq ι] [Nonempty ι] (q : ι → L) (H : Sym2 ι → L)
    (hi : AlgebraicIndependent K (Sum.elim q H))
    (Y z roots f : Fin 2 → PowerSeries L) (A : Matrix (Fin 2) (Fin 2) (PowerSeries L))
    {h g : PowerSeries L} {d : L} (hh : h ≠ 0) (hg : g ≠ 0) (hd : d ≠ 0)
    (arith : ∀ j, Y j * h = z j * g)
    (recip : ∀ j, z j = C d * roots j)
    (decomp : ∀ j, roots j = f 0 * A 0 j + f 1 * A 1 j)
    (P b α β t : K) (s x y : L) (ρ : Fin 2 → L)
    (hp : P ≠ 0) (hu : P - (b - 1)^2 ≠ 0) (hw : 2 - b ≠ 0)
    (hdet : P + 1 - b ≠ 0) (hβ : β ≠ 0) (ht : t ≠ 0) (hn : s ≠ 0)
    (he : ∀ i, algebraMap K L b * ρ i - algebraMap K L P * ρ i ^ 2 = 1)
    (hne : ρ 0 ≠ ρ 1)
    (hA : ∀ j, (fun i => constantCoeff (A i j)) =
      (!![0, 1; -1, -(algebraMap K L b)] *
        (!![algebraMap K L b, algebraMap K L P; -1, 0])⁻¹) *ᵥ ![1, -ρ j])
    (pair : ∀ c : K, x + y * (algebraMap K L α - algebraMap K L β * algebraMap K L c) =
      signedRegulator q H t c)
    (low : ∀ k < Fintype.card ι, signedRowCoeff k Y = 0)
    (lead : ∀ j, coeff (Fintype.card ι) (Y j) = s * ((1 - ρ j) ^ 2 * (x + ρ j * y))) :
    ∃ m : ℕ, (f 0).order = m ∧ (f 1).order = m ∧
      coeff m (f 0) / coeff m (f 1) =
        algebraMap K L (P - (b - 1)^2) *
          signedRegulator q H t (signedSlope α β (P - (b - 1)^2) (2-b)) /
        (algebraMap K L (2-b) * signedRegulator q H t (signedSlope α β (2-b) ((1-P)/P))) ∧
      Transcendental K (coeff m (f 0) / coeff m (f 1)) := by
  obtain ⟨hA', hD, a, h₀, h₁, leading⟩ := signed_ac_inputs q H A Y (Fintype.card ι)
    P b α β t s x y ρ hp hu hw hdet hβ he hne hA pair lead
  have hratio : Transcendental K (a 0 / a 1) := by
    rw [h₀, h₁, mul_div_mul_left _ _ hn]
    exact (signed_regulators_of_marked (A := α) q H hi hu hw hβ hD ht).2
  have hnz : a 0 / a 1 ≠ 0 := by
    intro e
    apply hratio
    rw [e]
    exact isAlgebraic_zero
  have ha₀ : a 0 ≠ 0 := fun e => hnz (by rw [e, zero_div])
  have ha₁ : a 1 ≠ 0 := fun e => hnz (by rw [e, div_zero])
  obtain ⟨v, hv, cross⟩ := signed_regular_decomposition hh hA'
    (signed_root_reciprocity arith recip decomp)
  have huA : IsUnit (A.map constantCoeff) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hA')
  rw [hv] at low leading
  obtain ⟨hl, hc⟩ := (signed_vector_comparison v A huA (Fintype.card ι) a).mpr ⟨low, leading⟩
  have hcoeff (i : Fin 2) : coeff (Fintype.card ι) (v i) = a i := congrFun hc i
  have ho (i : Fin 2) (hi' : a i ≠ 0) : (v i).order = Fintype.card ι :=
    PowerSeries.order_eq_nat.mpr ⟨by rw [hcoeff]; exact hi', fun k hk => congrFun (hl k hk) i⟩
  have hC : (C d : PowerSeries L) ≠ 0 := by
    intro e
    exact hd (by simpa using congrArg (constantCoeff (R := L)) e)
  obtain ⟨m, h₀', h₁', eq⟩ := cleared_signed_orders hh (mul_ne_zero hC hg)
    (cross 0) (cross 1) (ho 0 ha₀) (ho 1 ha₁)
  rw [hcoeff, hcoeff] at eq
  refine ⟨m, h₀', h₁', ?_, by rwa [eq]⟩
  rw [eq, h₀, h₁, mul_div_mul_left _ _ hn]

end Q484.Signed
