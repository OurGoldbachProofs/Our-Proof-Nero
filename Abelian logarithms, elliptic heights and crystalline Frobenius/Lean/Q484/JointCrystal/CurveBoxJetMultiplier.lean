import Q484.JointCrystal.CurveBoxJetRatio
import Q484.JointCrystal.CurveBoxJetPolynomial
import Q484.JointCrystal.CurveBoxJetAvoid
import Q484.JointCrystal.CurveBoxJetOriginLimit
import Q484.JointCrystal.CurveBoxShiftRigid

namespace Q484.JointCrystal
open Q484.Crystal Filter Topology MvPolynomial
set_option maxHeartbeats 2600000

theorem curveBoxJetMultiplier {K : Type} [NontriviallyNormedField K] [CharZero K]
    [DecidableEq K] (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (T : K → W.Point) (ht : ∀ᶠ t in 𝓝[≠] (0 : K), T t ≠ 0)
    (hx : ∀ᶠ t in 𝓝[≠] (0 : K), affineCoords W (T t) false ≠ 0)
    (hy : ∀ᶠ t in 𝓝[≠] (0 : K), 2 * affineCoords W (T t) true ≠ 0)
    (hqx : Tendsto (fun t => (affineCoords W (T t) false)⁻¹) (𝓝[≠] (0 : K)) (𝓝 0))
    (hry : Tendsto (fun t => (2 * affineCoords W (T t) true)⁻¹) (𝓝[≠] (0 : K)) (𝓝 0))
    (P U : W.Point) (hp : P ≠ 0) (hu : U ≠ 0)
    (pu : affineCoords W P false ≠ affineCoords W U false)
    (f g : MvPolynomial Bool K)
    (reg : ∀ᶠ i in 𝓝[≠] (0 : K),
      let s := -2 * affineCoords W (T i) false / (2 * affineCoords W (T i) true)
      let w := -2 * (2 * affineCoords W (T i) true)⁻¹
      ∃ c : W.Point → K, CurveBoxRegularFrame U (T i) s T c ∧
        c P * eval (curveBoxOriginPair s w) g = eval (curveBoxOriginPair s w) f) :
    eval 0 f = eval 0 g ∧
      (curveBoxJetPolynomial K f).snd - (curveBoxJetPolynomial K g).snd =
        eval 0 g * curveBoxSlope W P U := by
  let s (i : K) := -2 * affineCoords W (T i) false / (2 * affineCoords W (T i) true)
  let w (i : K) := -2 * (2 * affineCoords W (T i) true)⁻¹
  have hs : Tendsto s (𝓝[≠] (0 : K)) (𝓝 0) :=
    curveBoxSlopeParameter (fun t => affineCoords W (T t) false)
      (fun t => 2 * affineCoords W (T t) true) hx hy hqx (-4*W.a₄) (-4*W.a₆)
      (ht.mono fun t h => curveBoxShortEqn W h₁ h₂ h₃ (T t) h)
  have sn : ∀ᶠ i in 𝓝[≠] (0 : K), s i ≠ 0 := by
    filter_upwards [hx,hy] with i nx ny
    exact div_ne_zero (mul_ne_zero (by norm_num) nx) ny
  have hw : Tendsto w (𝓝[≠] (0 : K)) (𝓝 0) := by
    simpa [w] using hry.const_mul (-2 : K)
  have ratio : Tendsto (fun i => w i/s i) (𝓝[≠] (0 : K)) (𝓝 0) := by
    apply hqx.congr'
    filter_upwards [hx,hy] with i nx ny
    have ny' := right_ne_zero_of_mul ny
    dsimp [w,s]
    field_simp
  have rem := curveBoxJetOriginLimit W h₁ h₂ h₃ T ht hx
    (hy.mono fun _ h => right_ne_zero_of_mul h) hqx (P+U)
  refine curveBoxJetRatio hs sn rem (curveBoxPolynomialLimit hs hw f)
    (curveBoxPolynomialLimit hs hw g) (curveBoxJetPolynomialLimit hs sn ratio f)
    (curveBoxJetPolynomialLimit hs sn ratio g) ?_
  filter_upwards [reg,curveBoxJetAvoid W T hx hqx P U hp hu pu,hx,hy,sn]
    with i hi good nx ny ns
  obtain ⟨c,frame,eq⟩ := hi
  obtain ⟨nq,pq,uq,sep,sum⟩ := good
  have law := curveBoxShiftRigid W h₁ h₂ h₃ T ht hx hy hqx hry P U (T i) hp hu nq
    pu pq uq sep sum c (s i) ns frame
  have vy := right_ne_zero_of_mul ny
  have t : s i * (affineCoords W (T i) true / affineCoords W (T i) false) = -1 := by
    dsimp [s]
    field_simp
    <;> ring
  change c P * eval (curveBoxOriginPair (s i) (w i)) g =
    eval (curveBoxOriginPair (s i) (w i)) f at eq
  rw [← eq,mul_right_comm]
  rw [show 1-s i*(curveBoxSlope W P U + (curveBoxSlope W (P+U) (T i) -
    affineCoords W (T i) true / affineCoords W (T i) false)) =
    -(s i)*(curveBoxSlope W P U + curveBoxSlope W (P+U) (T i)) by linear_combination t,
    law,one_mul]

end Q484.JointCrystal

