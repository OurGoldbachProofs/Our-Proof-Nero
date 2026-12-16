import Q484.JointCrystal.CurveBoxJetFrame
import Q484.JointCrystal.CurveBoxJetSum
import Q484.JointCrystal.CurveBoxJetPolynomial
import Q484.JointCrystal.CurveBoxJetAvoid
import Q484.JointCrystal.CurveBoxJetOriginLimit
import Q484.JointCrystal.CurveBoxShiftRigid

namespace Q484.JointCrystal
open Q484.Crystal Filter Topology MvPolynomial
set_option maxHeartbeats 2600000

theorem curveBoxJetLaw {K : Type} [NontriviallyNormedField K] [CharZero K]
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
            a (π x) * eval (curveBoxOriginPair s w) g = eval (curveBoxOriginPair s w) f) 
    {H : Type} [AddCommGroup H] (u : H →+ G) (ρ : H →+ W.Point) (κ : K →+ H)
    (base : ∀ x, π (u x) = ρ x) (unit : ∀ x, red (u x) = 0)
    (kernel : ∀ t, u (κ t) = j (curveBoxJetIncl K t)) :
    let b := fun x => -(c (u x)).snd
    (∀ x t, ρ x ≠ 0 → b (x+κ t) = b x+t) ∧
    (∀ x y, ρ x ≠ 0 → ρ y ≠ 0 →
      affineCoords W (ρ x) false ≠ affineCoords W (ρ y) false →
      b (x+y) = b x+b y-curveBoxSlope W (ρ x) (ρ y)) := by
  intro b
  obtain ⟨i,eq,_,_,_,v,law⟩ := curveBoxJetFrame W h₁ h₂ h₃ T ht hx hy hqx hry
    π j red sur inj ker compat c special vert mul
  let e := u.codRestrict red.ker (fun x => unit x)
  have ep (x : H) : (π.comp red.ker.subtype) (e x) = ρ x := base x
  have ei (t : K) : e (κ t) = i t := Subtype.ext ((kernel t).trans (eq t).symm)
  constructor
  · intro x t nx
    have h := v (e x) ((ep _).trans_ne nx) t
    rw [← ei,← map_add] at h
    exact h
  · intro x y nx ny ne
    have h := law (e x) (e y) ((ep _).trans_ne nx) ((ep _).trans_ne ny)
      (by rw [ep,ep]; exact ne)
    rw [← map_add,ep,ep] at h
    exact h

end Q484.JointCrystal
