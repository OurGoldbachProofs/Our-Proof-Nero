import Q484.JointCrystal.CurveBoxJetMultiplier
import Q484.JointCrystal.CurveBoxJetSum
import Q484.JointCrystal.CurveBoxJetPolynomial
import Q484.JointCrystal.CurveBoxJetAvoid
import Q484.JointCrystal.CurveBoxJetOriginLimit
import Q484.JointCrystal.CurveBoxShiftRigid

namespace Q484.JointCrystal
open Q484.Crystal Filter Topology MvPolynomial
set_option maxHeartbeats 2600000

theorem curveBoxJetFrame {K : Type} [NontriviallyNormedField K] [CharZero K]
    [DecidableEq K] (W : WeierstrassCurve.Affine K)
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    (T : K → W.Point) (ht : ∀ᶠ t in 𝓝[≠] (0 : K), T t ≠ 0)
    (hx : ∀ᶠ t in 𝓝[≠] (0 : K), affineCoords W (T t) false ≠ 0)
    (hy : ∀ᶠ t in 𝓝[≠] (0 : K), 2 * affineCoords W (T t) true ≠ 0)
    (hqx : Tendsto (fun t => (affineCoords W (T t) false)⁻¹) (𝓝[≠] (0 : K)) (𝓝 0))
    (hry : Tendsto (fun t => (2 * affineCoords W (T t) true)⁻¹) (𝓝[≠] (0 : K)) (𝓝 0))
    {G : Type} [AddCommGroup G]
    (π : G →+ W.Point) (j : Additive (DualNumber K)ˣ →+ G) (red : G →+ Additive Kˣ)
    (sur : Function.Surjective π) (inj : Function.Injective j)
    (ker : ∀ x, π x = 0 ↔ ∃ u, j u = x)
    (compat : ∀ u, red (j u) = curveBoxJetRed K u)
    (c : G → DualNumber K)
    (special : ∀ x : G, π x ≠ 0 → (c x).fst = (red x).toMul.val)
    (vert : ∀ x : G, π x ≠ 0 → ∀ u : Additive (DualNumber K)ˣ,
      c (x+j u) = c x*u.toMul.val)
    (mul : ∀ x y : G, π x ≠ 0 → π y ≠ 0 →
      affineCoords W (π x) false ≠ affineCoords W (π y) false →
      ∃ f g : MvPolynomial Bool K, eval 0 g ≠ 0 ∧
        c (x+y) * curveBoxJetPolynomial K g = c x*c y*curveBoxJetPolynomial K f ∧
        ∀ᶠ i in 𝓝[≠] (0 : K),
          let s := -2 * affineCoords W (T i) false / (2 * affineCoords W (T i) true)
          let w := -2 * (2 * affineCoords W (T i) true)⁻¹
          ∃ a : W.Point → K, CurveBoxRegularFrame (π y) (T i) s T a ∧
            a (π x) * eval (curveBoxOriginPair s w) g = eval (curveBoxOriginPair s w) f) :
    let ρ := π.comp red.ker.subtype
    let b := fun x : red.ker => -(c x.val).snd
    ∃ κ : K →+ red.ker, (∀ t, (κ t).val = j (curveBoxJetIncl K t)) ∧
      Function.Injective κ ∧ Function.Surjective ρ ∧
      (∀ x, ρ x = 0 ↔ ∃ t, κ t = x) ∧
      (∀ x, ρ x ≠ 0 → ∀ t, b (x+κ t) = b x+t) ∧
      (∀ x y, ρ x ≠ 0 → ρ y ≠ 0 →
        affineCoords W (ρ x) false ≠ affineCoords W (ρ y) false →
        b (x+y) = b x+b y-curveBoxSlope W (ρ x) (ρ y)) := by
  intro ρ b
  obtain ⟨κ,eq,ki,onto,exactK⟩ := curveBoxJetPull π j red sur inj ker compat
  have first (x : red.ker) (hx : ρ x ≠ 0) : (c x.val).fst = 1 := by
    exact (special x.val hx).trans
      (congrArg (fun u : Additive Kˣ => u.toMul.val) (show red x.val = 0 from x.property))
  refine ⟨κ,eq,ki,onto,exactK,?_,?_⟩
  · intro x hx t
    change -(c (x.val + (κ t).val)).snd = -(c x.val).snd + t
    have hv := vert x.val hx (curveBoxJetIncl K t)
    rw [← eq] at hv
    rw [hv]
    exact curveBoxJetVertical _ t (first x hx)
  · intro x y hx' hy' ne
    have nz : ρ (x+y) ≠ 0 := by
      rw [map_add]
      exact fun e => (curveBoxShiftSeparated W hx' hy' ne).2 (eq_neg_of_add_eq_zero_left e)
    obtain ⟨f,g,hg,law,reg⟩ := mul x.val y.val hx' hy' ne
    obtain ⟨v,d⟩ := curveBoxJetMultiplier W h₁ h₂ h₃ T ht hx hy hqx hry
      (ρ x) (ρ y) hx' hy' ne f g reg
    exact curveBoxJetSum _ _ _ (first x hx') (first y hy') (first (x+y) nz) f g hg law _ v d

end Q484.JointCrystal

