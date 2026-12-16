import Q484.Crystal.TraceEvalGerm
import Q484.Crystal.TraceCurveValuations
import Q484.Crystal.AffineChart

namespace Q484.Crystal
open Filter HahnSeries WeierstrassCurve.Affine

variable {P L U : Type*} [Field L] [Field U] [Algebra L U]

theorem trace_coeff_zero_mul (x y : LaurentSeries L) (hx : 0 ≤ x.order)
    (hy : 0 ≤ y.order) : (x*y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  by_cases nx : x = 0
  · simp [nx]
  by_cases ny : y = 0
  · simp [ny]
  by_cases h : x.order + y.order = 0
  · have h₁ : x.order = 0 := by omega
    have h₂ : y.order = 0 := by omega
    simpa only [leadingCoeff_eq, h₁, h₂, add_zero] using coeff_mul_order_add_order x y
  have ht : 0 < (x*y).order := by rw [order_mul nx ny]; omega
  rw [coeff_eq_zero_of_lt_order ht]
  rcases lt_or_eq_of_le hx with hpos|he
  · rw [coeff_eq_zero_of_lt_order hpos, zero_mul]
  · have hp : 0 < y.order := by omega
    rw [coeff_eq_zero_of_lt_order hp, mul_zero]

noncomputable def trace_function_germ (F : P → U →ₐ[L] LaurentSeries L)
    (hreg : ∀ z, ∀ᶠ p in cofinite, 0 ≤ (F p z).order) :
    U →+* Germ (cofinite : Filter P) L where
  toFun z := (fun p => (F p z).coeff 0 : P → L)
  map_zero' := by
    rw [← Germ.coe_zero]
    apply Germ.coe_eq.mpr
    filter_upwards with p
    simp
  map_one' := by
    rw [← Germ.coe_one]
    apply Germ.coe_eq.mpr
    filter_upwards with p
    simp
  map_add' x y := by
    rw [← Germ.coe_add]
    apply Germ.coe_eq.mpr
    filter_upwards with p
    simp [coeff_add]
  map_mul' x y := by
    rw [← Germ.coe_mul]
    apply Germ.coe_eq.mpr
    filter_upwards [hreg x, hreg y] with p hx hy
    exact (congrArg (fun w : LaurentSeries L => w.coeff 0) (map_mul (F p) x y)).trans
      (trace_coeff_zero_mul _ _ hx hy)

theorem trace_function_injective [Infinite P] (F : P → U →ₐ[L] LaurentSeries L)
    (hreg : ∀ z, ∀ᶠ p in cofinite, 0 ≤ (F p z).order) :
    Function.Injective (fun z => ((fun p => (F p z).coeff 0 : P → L) :
      Germ (cofinite : Filter P) L)) :=
  trace_germ_hom_injective (trace_function_germ F hreg)

theorem trace_function_translate [Add P] {H : Type*} [SMul H U]
    (F : P → U →ₐ[L] LaurentSeries L) (kernel : H → P)
    (translate : ∀ p a z, F p (a • z) = F (p + kernel a) z) (a : H) (z : U) :
    ∀ᶠ p in cofinite, (F p (a • z)).coeff 0 = (F (p + kernel a) z).coeff 0 := by
  filter_upwards with p
  rw [translate]


variable {D : Type*} [Field D] [Algebra L D]

private theorem trace_order_coeff_nonzero (s : LaurentSeries L)
    (hs : s ≠ 0) (ho : s.order = 0) : s.coeff 0 ≠ 0 := by
  rw [← ho]
  exact coeff_order_eq_zero.not.mpr hs

theorem trace_function_pull_coeff (f : U →ₐ[L] LaurentSeries L)
    (g g₀ : D →ₐ[L] LaurentSeries L) (pull : D →ₐ[L] U) (e : ℕ)
    (ord : ∀ z, (f (pull z)).order = (e : ℤ) * (g z).order)
    (X : D) (ox : (g₀ X).order < 0) (a : L) (ha : traceExpansion (g X) a) :
    (f (pull X)).coeff 0 = a := by
  have hn (b : L) : X - algebraMap L D b ≠ 0 := by
    intro hz
    rw [sub_eq_zero.mp hz, g₀.commutes] at ox
    apply (not_lt_of_ge _ ox)
    rw [trace_order_regular]
    intro i hi
    rw [LaurentSeries.algebraMap_apply, HahnSeries.C_apply]
    exact coeff_single_of_ne (by omega)
  have he : 0 < (e : ℤ) := by
    by_contra! h
    have he0 : (e : ℤ) = 0 := by omega
    let b := (f (pull X)).coeff 0
    have hz := trace_order_coeff_nonzero (f (pull (X - algebraMap L D b)))
      (fun hz => hn b (pull.injective ((f.injective (hz.trans (map_zero f).symm)).trans (map_zero pull).symm)))
      (by rw [ord, he0, zero_mul])
    rw [map_sub, pull.commutes, map_sub, f.commutes, coeff_sub,
      LaurentSeries.algebraMap_apply, HahnSeries.C_apply, coeff_single_same] at hz
    exact hz (sub_self _)
  have h0 : (g X).coeff 0 = a := by
    obtain ⟨w,hw,hc⟩ := ha
    rw [← hw]
    change (w : LaurentSeries L).coeff 0 = a
    simpa [PowerSeries.coeff_coe] using hc
  have hg : 0 < (g (X - algebraMap L D a)).order := by
    have hr : 0 ≤ (g (X - algebraMap L D a)).order := by
      rw [map_sub, g.commutes, trace_order_regular]
      intro i hi
      rw [coeff_sub, (trace_order_regular _).mp (trace_expansion_regular _ _ ha) i hi,
        LaurentSeries.algebraMap_apply, HahnSeries.C_apply, coeff_single_of_ne (by omega), sub_zero]
    apply lt_of_le_of_ne hr
    intro h
    have hz := trace_order_coeff_nonzero (g (X - algebraMap L D a)) (fun hz => hn a (g.injective (hz.trans (map_zero g).symm))) h.symm
    rw [map_sub, g.commutes, coeff_sub, LaurentSeries.algebraMap_apply,
      HahnSeries.C_apply, coeff_single_same, h0, sub_self] at hz
    exact hz rfl
  have hz := coeff_eq_zero_of_lt_order (x := f (pull (X - algebraMap L D a)))
    (i := 0) (by rw [ord]; exact mul_pos he hg)
  rw [map_sub, pull.commutes, map_sub, f.commutes, coeff_sub,
    LaurentSeries.algebraMap_apply, HahnSeries.C_apply, coeff_single_same] at hz
  exact sub_eq_zero.mp hz

theorem trace_function_eval_pull {H : Type*} [Finite H] (W : WeierstrassCurve L)
    (φ : P → W.toAffine.Point) (kernel : H → P)
    (full : ∀ q, φ q = 0 → q ∈ Set.range kernel)
    (F : P → U →ₐ[L] LaurentSeries L) (G : W.toAffine.Point → D →ₐ[L] LaurentSeries L)
    (pull : D →ₐ[L] U) (e : P → ℕ)
    (ord : ∀ q z, (F q (pull z)).order = (e q : ℤ) * (G (φ q) z).order)
    (X Y : D)
    (target : ∀ x y : L, ∀ hp : W.toAffine.Nonsingular x y,
      traceExpansion (G (Point.some x y hp) X) x ∧ traceExpansion (G (Point.some x y hp) Y) y)
    (ox : (G 0 X).order = -2) (oy : (G 0 Y).order = -3) :
    ∀ᶠ p in cofinite, (F p (pull X)).coeff 0 = affineCoords W.toAffine (φ p) false ∧
      (F p (pull Y)).coeff 0 = affineCoords W.toAffine (φ p) true := by
  filter_upwards [(Set.finite_range kernel).eventually_cofinite_notMem] with p hp
  have h := ord p
  cases hφ : φ p with
  | zero => exact (hp (full p hφ)).elim
  | some x y hxy =>
    rw [hφ] at h
    exact ⟨trace_function_pull_coeff _ _ (G 0) pull _ h X (by rw [ox]; decide) x
      (target x y hxy).1, trace_function_pull_coeff _ _ (G 0) pull _ h Y
      (by rw [oy]; decide) y (target x y hxy).2⟩

end Q484.Crystal

