import Q484.JointCrystal.CurveBoxJetLaw
import Q484.JointCrystal.CurveBoxGermCompare

namespace Q484.JointCrystal
open Q484.Crystal Filter Topology MvPolynomial
set_option maxHeartbeats 2600000

theorem curveBoxJetCompare {K : Type} [NontriviallyNormedField K] [CharZero K]
    [DecidableEq K] (W : WeierstrassCurve.Affine K) [Infinite W.Point]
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
            a (π x) * eval (curveBoxOriginPair s w) g = eval (curveBoxOriginPair s w) f) 
    {H : Type} [AddCommGroup H] (u : H →+ G) (ρ : H →+ W.Point) (κ : K →+ H)
    (base : ∀ x, π (u x) = ρ x) (unit : ∀ x, red (u x) = 0)
    (kernel : ∀ t, u (κ t) = j (curveBoxJetIncl K t))
    (ki : Function.Injective κ) (onto : Function.Surjective ρ)
    (kerH : ∀ x, ρ x = 0 ↔ ∃ t, κ t = x) :
    let d := fun x => -(c (u x)).snd
    ∃ (G : Type) (_ : AddCommGroup G) (π : G →+ W.Point) (κ₁ : K →+ G) (b : G → K),
      Function.Injective κ₁ ∧ Function.Surjective π ∧ (∀ x, π x = 0 ↔ ∃ t, κ₁ t = x) ∧
      Function.Bijective (fun x => (π x,b x)) ∧
      (∀ x t, b (x+κ₁ t) = b x+t) ∧
      (∀ x y, π x ≠ 0 → π y ≠ 0 → affineCoords W (π x) false ≠ affineCoords W (π y) false →
        b (x+y) = b x + b y - curveBoxSlope W (π x) (π y)) ∧
      ∃! e : G ≃+ H, (∀ x, ρ (e x) = π x) ∧ (∀ t, e (κ₁ t) = κ t) ∧
        (∀ x r, π (x+r) ≠ 0 → d (e x+e r) = b (x+r)) := by
  intro d
  obtain ⟨vertical,law⟩ := curveBoxJetLaw W h₁ h₂ h₃ T ht hx hy hqx hry
    π j red sur inj ker compat c special vert mul u ρ κ base unit kernel
  exact curveBoxGermCompare W h₁ h₂ h₃ ρ κ d ki onto kerH vertical law

end Q484.JointCrystal
