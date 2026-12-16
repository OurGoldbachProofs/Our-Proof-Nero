import Q484.Signed.SigmaCanonicalEval
import Q484.Signed.SigmaChordPole
import Q484.Signed.SigmaOriginPullDX
import Q484.Signed.SigmaParameterOrder

namespace Q484.Signed
open Q484.Crystal Filter WeierstrassCurve.Affine PowerSeries

private theorem sigma_regular_coeff {K : Type*} [Field K] (z : LaurentSeries K) (c : K)
    (hz : 0 ≤ z.order) (hc : z.coeff 0 = c) : traceExpansion z c := by
  refine ⟨PowerSeries.mk (fun n => z.coeff n), ?_, ?_⟩
  · change ((PowerSeries.mk (fun n => z.coeff n) : PowerSeries K) : LaurentSeries K) = z
    ext i
    rw [PowerSeries.coeff_coe]
    split_ifs with hi
    · exact ((trace_order_regular z).mp hz i hi).symm
    · rw [PowerSeries.coeff_mk, Int.natAbs_of_nonneg (le_of_not_gt hi)]
  · simpa only [← coeff_zero_eq_constantCoeff, coeff_mk, Nat.cast_zero] using hc

set_option maxHeartbeats 1800000 in
theorem sigma_rational_pole {K : Type*} [NormedField K] [CharZero K]
    [DecidableEq K] [IsAlgClosed K] [IsUltrametricDist K]
    {E E' : WeierstrassCurve K} [E.IsElliptic] [E'.IsElliptic]
    [Infinite E.toAffine.Point]
    (f : E.toAffine.Point →+ E'.toAffine.Point) [Finite f.ker]
    [DecidableEq E.toAffine.FunctionField] [DecidableEq E'.toAffine.FunctionField]
    (l : Kˣ) {source : PowerSeries K}
    (h1 : E.a₁ = 0) (h3 : E.a₃ = 0) (h1' : E'.a₁ = 0) (h3' : E'.a₃ = 0)
    (d : SigmaFormalChart E source) (A : TraceAtlas E.toAffine)
    (x y : E.toAffine.FunctionField)
    (ev : ∀ᶠ P in cofinite, (A.F P x).coeff 0 = affineCoords E'.toAffine (f P) false ∧
      (A.F P y).coeff 0 = affineCoords E'.toAffine (f P) true)
    (hw : sigmaInvariantForm K x y =
      (l : K) • sigmaInvariantForm K (traceGenericX E.toAffine) (traceGenericY E.toAffine)) :
    (sigmaCanonical h1 h3 d 0 y).order < 0 := by
  let F := sigmaCanonical h1 h3 d
  obtain ⟨B⟩ := trace_atlas E'.toAffine
  obtain ⟨pull,ex,ey,tr⟩ := trace_rational_pullback A B f x y ev
  obtain ⟨ox,_,_,_,_,chart⟩ := sigmaCanonical_spec h1 h3 d
  obtain ⟨P,⟨ax,ay⟩,⟨rx,px⟩,⟨ry,py⟩,ne,off,nj⟩ :=
    (ev.and ((sigma_canonical_eval h1 h3 d A x).and ((sigma_canonical_eval h1 h3 d A y).and
      ((trace_kernel_cofinite f).eventually (trace_no_two_torsion E'.toAffine ((F 0 x).coeff 0)))))).exists
  have hny : affineCoords E'.toAffine (f P) true ≠ 0 := by
    intro h
    apply nj
    simp only [h,show E'.toAffine.a₁ = 0 from h1',show E'.toAffine.a₃ = 0 from h3',
      zero_mul,mul_zero,add_zero]
  have ny : y ≠ 0 := by
    intro hy
    apply hny
    rw [← ay,hy,map_zero,HahnSeries.coeff_zero]
  by_contra! oy
  have reg := sigma_origin_regular (F 0 x) (F 0 y) l oy (sigma_origin_pull_dx h1 h3 d x y l ny hw)
  have trans (z : E'.toAffine.FunctionField) :
      ((F 0).comp pull) (B.τ (f P) z) = F P (pull z) := by
    rw [sigma_chart_translate A F ox (fun i j h => (chart i j h).1) P,
      AlgHom.comp_apply,AlgHom.comp_apply,tr]
  generalize f P = Q at trans ax ay ne off hny
  cases Q with
  | zero => exact ne rfl
  | some i j hp =>
    have hc := trace_map_chord E' ((F 0).comp pull) _ _ _ _ i j (trace_atlas_chord B i j hp)
    rw [trans,trans,AlgHom.comp_apply,AlgHom.comp_apply,ex,ey] at hc
    exact off (sigma_chord_pole E' h1' h3' _ _ _ _ i j hny reg oy
      (sigma_regular_coeff _ _ rx (px.trans ax)) (sigma_regular_coeff _ _ ry (py.trans ay)) hc).symm

end Q484.Signed
