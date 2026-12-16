import Q484.JointCrystal.CurveBoxSigmaZetaDisk
import Q484.JointCrystal.CurveBoxSigmaBase
import Q484.JointCrystal.CurveBoxSigmaLift
import Q484.JointCrystal.CurveBoxSigmaNear
import Q484.JointCrystal.CurveBoxSigmaReadout
import Q484.JointCrystal.CurveBoxSigmaSum
import Q484.JointCrystal.CurveBoxSigmaNeighborhood
import Q484.JointCrystal.CurveBoxSigmaNorm
import Q484.JointCrystal.CurveBoxSigmaFormalValue
import Q484.JointCrystal.CurveBoxShortChord
import Q484.JointCrystal.CurveBoxSigmaChord
import Q484.JointCrystal.CurveBoxSigmaTaylor

namespace Q484.JointCrystal.CurveBoxShort
open Q484.Crystal Q484.HeightGrid Q484.Signed PowerSeries Filter Topology
set_option maxHeartbeats 3600000

variable {K V : Type} [NontriviallyNormedField K] [CharZero K] [IsUltrametricDist K]
    [CompleteSpace K] [DecidableEq K] [AddCommGroup V]
    (D : CurveBoxShort K V) (p : ℕ) [Fact p.Prime] [alg : NormedAlgebra ℚ_[p] K]
    {W : WeierstrassCurve.Affine K} [ell : W.IsElliptic]
    {v : PowerSeries K} (d : SigmaFormalChart W v)
    (h₁ : W.a₁ = 0) (h₃ : W.a₃ = 0)
    (ht : hParameter D.X₀ D.Y₀ = d.t) (hX : D.X₀*d.w = X^2*d.t) (hY : D.Y₀*d.w = X^3)

include alg ell h₁ h₃ ht hX hY in
theorem sigmaVector [IsAlgClosed K] (B : PowerSeries K) (a : K) {M R : ℝ}
    (h₂ : W.a₂ = 0) (hg₂ : D.g₂ = -4 * W.a₄) (hg₃ : D.g₃ = -4 * W.a₆)
    (hb : constantCoeff B = 1)
    (hdb : constantCoeff (derivative B) = 0) (hc : sigmaCurv B = -(v+C a)*B^2)
    (hσ : ∀ n, ‖coeff n (X*B)‖ ≤ M*R^n) (hR : 0 ≤ R)
    {G : Type} [AddCommGroup G] (b : G → K) (π : G →+ W.Point) (κ : K →+ G)
    (hp : Function.Surjective π) (hk : ∀ t, π (κ t) = 0)
    (hex : ∀ x, π x = 0 → ∃ t, κ t = x)
    (vertical : ∀ x, π x ≠ 0 → ∀ t, b (x + κ t) = b x + t)
    (add : ∀ x y, π x ≠ 0 → π y ≠ 0 →
      affineCoords W (π x) false ≠ affineCoords W (π y) false →
      b (x+y) = b x + b y - curveBoxSlope W (π x) (π y)) :
    ∃ U : AddSubgroup K, (U : Set K) ∈ 𝓝 (0 : K) ∧
      ∃ j : U →+ G, Function.Injective (π.comp j) ∧
      (∀ z : U, π (j z) = d.germPoint z) ∧
      ∀ z : U, π (j z) ≠ 0 →
        1 < ‖affineCoords W (π (j z)) false‖ ∧
        ∀ t : K, b (j z + κ t) = t - hValue (derivative (X*B)) (z : K) / hValue (X*B) (z : K) ∧
        (‖t‖ ≤ 1 → ‖b (j z + κ t) - affineCoords W (π (j z)) true /
          affineCoords W (π (j z)) false‖ ≤ 1) := by
  obtain ⟨r,hr,law⟩ := D.sigmaZetaDisk p d h₁ h₃ ht hX hY B a h₂ hg₂ hg₃ hb hdb hc hσ hR
  have near := D.sigmaNear p d h₁ h₃ ht hX hY hb hdb hσ hR
  obtain ⟨s,hs,sub⟩ := Metric.mem_nhds_iff.mp (eventually_nhdsWithin_iff.mp near)
  obtain ⟨U,nh,inf,small,l,inj,eq⟩ := curveBoxSigmaBase p W h₁ h₃ d (lt_min hr hs)
  let _ := inf
  have nz (z : U) (h : l z ≠ 0) : (z : K) ≠ 0 :=
    fun e => h ((congrArg l (show z = 0 from Subtype.ext e)).trans (map_zero l))
  let ζ := fun z : U => hValue (derivative (X*B)) (z : K) / hValue (X*B) (z : K)
  have calcζ (z q : U) (hz : l z ≠ 0) (hq : l q ≠ 0) (ne : l z ≠ l q) (op : l z ≠ -l q) :
      ζ (z+q) - ζ q - ζ z = curveBoxSlope W (l z) (l q) := by
    have nx := (trace_slope_coordinate W _ _ hq hz ne op).symm
    have sum := nz (z+q) (by rw [map_add]; exact fun h => op (eq_neg_of_add_eq_zero_left h))
    rw [eq,eq] at nx ⊢
    have e := law z q (lt_min_iff.mp (small z z.property)).1
      (lt_min_iff.mp (small q q.property)).1 (nz z hz) (nz q hq) nx sum
    change ζ (z+q) = ζ z + ζ q + _ at e
    rw [e]
    abel
  obtain ⟨j,proj,val⟩ := curveBoxSigmaLift W l inj b π κ hp hk hex vertical add ζ calcζ
  refine ⟨U,nh,j,?_,fun z => (proj z).trans (eq z),?_⟩
  · exact (show π.comp j = l from AddMonoidHom.ext proj).symm ▸ inj
  intro z hz
  rw [proj] at hz
  have m : (z : K) ∈ Metric.ball (0 : K) s := by
    rw [Metric.mem_ball,dist_zero_right]
    exact (lt_min_iff.mp (small z z.property)).2
  have H := sub m (nz z hz)
  rw [proj,eq]
  refine ⟨H.1,fun t => ⟨val z hz t,?_⟩⟩
  rw [val z hz t]
  exact H.2 t

end Q484.JointCrystal.CurveBoxShort

