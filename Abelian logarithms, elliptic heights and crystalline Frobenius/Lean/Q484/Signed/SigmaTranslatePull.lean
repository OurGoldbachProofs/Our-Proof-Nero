import Q484.Signed.SigmaLocalScale
import Q484.Crystal.TraceAtlasChord
import Q484.Crystal.TraceGermPullback
import Q484.Crystal.TraceGermTranslate

namespace Q484.Signed
open WeierstrassCurve.Affine Q484.Crystal Filter PowerSeries

variable {K : Type*} [Field K]

theorem sigma_scale_constant (l : Kˣ) (a : K) :
    sigmaLaurentScale l (algebraMap K (LaurentSeries K) a) =
      algebraMap K (LaurentSeries K) a := by
  have h : algebraMap (PowerSeries K) (LaurentSeries K) (C a) =
      algebraMap K (LaurentSeries K) a := by
    change ((C a : PowerSeries K) : LaurentSeries K) = _
    ext i
    rw [PowerSeries.coeff_coe,LaurentSeries.algebraMap_apply,HahnSeries.C_apply]
    by_cases hi : i = 0
    · subst i
      simp
    · rw [HahnSeries.coeff_single_of_ne (by omega)]
      split_ifs
      · rfl
      · simp [PowerSeries.coeff_C,hi]
  have e : rescale (l : K) (C a) = C a := (Q484.Mixed.scaleSeries l).commutes a
  rw [← h,sigmaLaurentScale_series,e]

noncomputable def sigmaScaleAlg (l : Kˣ) : LaurentSeries K →ₐ[K] LaurentSeries K where
  toRingHom := sigmaLaurentScale l
  commutes' := sigma_scale_constant l

theorem sigma_chord_unique {V : WeierstrassCurve.Affine K} {x y i j r s a b : K}
    (hn : x ≠ i) (h : chordEquations V x y i j r s) (k : chordEquations V x y i j a b) :
    r = a ∧ s = b := by
  have hr := mul_right_cancel₀ (pow_ne_zero 2 (sub_ne_zero.mpr hn)) (h.1.trans k.1.symm)
  have e : r = a := by linear_combination hr
  subst a
  have hs := mul_right_cancel₀ (sub_ne_zero.mpr hn) (h.2.trans k.2.symm)
  exact ⟨rfl,by linear_combination hs⟩

variable [DecidableEq K] {V W : WeierstrassCurve.Affine K} [V.IsElliptic] [W.IsElliptic]
    [DecidableEq V.FunctionField] [DecidableEq W.FunctionField]

def sigmaChartChords (V : WeierstrassCurve.Affine K)
    (F : V.Point → V.FunctionField →ₐ[K] LaurentSeries K) : Prop :=
  ∀ i j : K, ∀ h : V.Nonsingular i j,
    chordEquations (V.map (algebraMap K (LaurentSeries K)))
      (F 0 (traceGenericX V)) (F 0 (traceGenericY V))
      (algebraMap K (LaurentSeries K) i) (algebraMap K (LaurentSeries K) j)
      (F (Point.some i j h) (traceGenericX V)) (F (Point.some i j h) (traceGenericY V))

set_option maxHeartbeats 1200000 in
theorem sigma_chart_translate (A : TraceAtlas V)
    (F : V.Point → V.FunctionField →ₐ[K] LaurentSeries K)
    (ox : (F 0 (traceGenericX V)).order = -2) (ch : sigmaChartChords V F)
    (P : V.Point) : F P = (F 0).comp (A.τ P) := by
  cases P with
  | zero =>
    change F 0 = (F 0).comp (A.τ 0)
    rw [A.zero]
    rfl
  | some i j h =>
    have chord := trace_map_chord V (F 0) _ _ _ _ i j (trace_atlas_chord A i j h)
    have hn : F 0 (traceGenericX V) ≠ algebraMap K (LaurentSeries K) i :=
      trace_ne_constant (AlgHom.id K (LaurentSeries K)) (x := F 0 (traceGenericX V)) ox i
    have he := sigma_chord_unique hn (ch i j h) chord
    exact trace_generic_ext V _ _ he.1 he.2

set_option maxHeartbeats 1400000 in
theorem sigma_translate_pull (A : TraceAtlas V) (B : TraceAtlas W)
    (F : V.Point → V.FunctionField →ₐ[K] LaurentSeries K)
    (G : W.Point → W.FunctionField →ₐ[K] LaurentSeries K)
    (ox : (F 0 (traceGenericX V)).order = -2) (ox' : (G 0 (traceGenericX W)).order = -2)
    (ch : sigmaChartChords V F) (ch' : sigmaChartChords W G)
    (f : V.Point →+ W.Point) (pull : W.FunctionField →ₐ[K] V.FunctionField)
    (tr : ∀ P z, A.τ P (pull z) = pull (B.τ (f P) z)) (l : Kˣ)
    (hx : F 0 (pull (traceGenericX W)) = sigmaLaurentScale l (G 0 (traceGenericX W)))
    (hy : F 0 (pull (traceGenericY W)) = sigmaLaurentScale l (G 0 (traceGenericY W)))
    (P : V.Point) (z : W.FunctionField) :
    F P (pull z) = sigmaLaurentScale l (G (f P) z) := by
  have he := trace_generic_ext W ((F 0).comp pull) ((sigmaScaleAlg l).comp (G 0)) hx hy
  rw [sigma_chart_translate A F ox ch P, sigma_chart_translate B G ox' ch' (f P),
    AlgHom.comp_apply, AlgHom.comp_apply, tr]
  exact DFunLike.congr_fun he (B.τ (f P) z)

set_option maxHeartbeats 1600000 in
theorem sigma_geometric_pull [Infinite V.Point] (A : TraceAtlas V) (B : TraceAtlas W)
    (F : V.Point → V.FunctionField →ₐ[K] LaurentSeries K)
    (G : W.Point → W.FunctionField →ₐ[K] LaurentSeries K)
    (ox : (F 0 (traceGenericX V)).order = -2) (ox' : (G 0 (traceGenericX W)).order = -2)
    (ch : sigmaChartChords V F) (ch' : sigmaChartChords W G)
    (f : V.Point →+ W.Point) [Finite f.ker]
    (pull : W.FunctionField →ₐ[K] V.FunctionField)
    (ex : ∀ᶠ p in cofinite, (A.F p (pull (traceGenericX W))).coeff 0 =
      (B.F (f p) (traceGenericX W)).coeff 0)
    (ey : ∀ᶠ p in cofinite, (A.F p (pull (traceGenericY W))).coeff 0 =
      (B.F (f p) (traceGenericY W)).coeff 0)
    (l : Kˣ)
    (hx : F 0 (pull (traceGenericX W)) = sigmaLaurentScale l (G 0 (traceGenericX W)))
    (hy : F 0 (pull (traceGenericY W)) = sigmaLaurentScale l (G 0 (traceGenericY W))) :
    ∀ P z, F P (pull z) = sigmaLaurentScale l (G (f P) z) :=
  sigma_translate_pull A B F G ox ox' ch ch' f pull
    (trace_germ_translate A.F B.F A.τ B.τ A.translate B.translate f pull A.regular
      (trace_germ_pullback A B f pull ex ey)) l hx hy

end Q484.Signed
