import Q484.JointCrystal.CurveBoxGermIso
import Q484.JointCrystal.CurveBoxGermVector

namespace Q484.JointCrystal
open Q484.Crystal
set_option maxHeartbeats 2000000

/-- The same point isomorphism is coordinatewise the identity on every translated chart. -/
theorem curveBoxGermCompare {K : Type} [Field K] [CharZero K] [DecidableEq K]
    (W : WeierstrassCurve.Affine K) [Infinite W.Point]
    (h₁ : W.a₁ = 0) (h₂ : W.a₂ = 0) (h₃ : W.a₃ = 0)
    {H : Type} [AddCommGroup H] (ρ : H →+ W.Point) (ι : K →+ H) (c : H → K)
    (ii : Function.Injective ι) (onto : Function.Surjective ρ)
    (kerH : ∀ x, ρ x = 0 ↔ ∃ t, ι t = x)
    (vertical : ∀ x t, ρ x ≠ 0 → c (x+ι t) = c x+t)
    (law : ∀ x y, ρ x ≠ 0 → ρ y ≠ 0 →
      affineCoords W (ρ x) false ≠ affineCoords W (ρ y) false →
      c (x+y) = c x+c y-curveBoxSlope W (ρ x) (ρ y)) :
    ∃ (G : Type) (_ : AddCommGroup G) (π : G →+ W.Point) (κ : K →+ G) (b : G → K),
      Function.Injective κ ∧ Function.Surjective π ∧ (∀ x, π x = 0 ↔ ∃ t, κ t = x) ∧
      Function.Bijective (fun x => (π x,b x)) ∧
      (∀ x t, b (x+κ t) = b x+t) ∧
      (∀ x y, π x ≠ 0 → π y ≠ 0 → affineCoords W (π x) false ≠ affineCoords W (π y) false →
        b (x+y) = b x + b y - curveBoxSlope W (π x) (π y)) ∧
      ∃! e : G ≃+ H, (∀ x, ρ (e x) = π x) ∧ (∀ t, e (κ t) = ι t) ∧
        (∀ x r, π (x+r) ≠ 0 → c (e x+e r) = b (x+r)) := by
  obtain ⟨G,inst,π,κ,b,ki,sur,ker,vert,gen,bij⟩ := curveBoxGermVector W h₁ h₂ h₃
  obtain ⟨e,⟨ep,ek,ec⟩,uniq⟩ := curveBoxGermIso π κ b ρ ι c (curveBoxSlope W)
    ki sur ker (fun x t _ => vert x t)
    (fun x y hx hy ne op => gen x y hx hy (trace_slope_coordinate W _ _ hy hx ne op).symm)
    ii onto kerH vertical
    (fun x y hx hy ne op => law x y hx hy (trace_slope_coordinate W _ _ hy hx ne op).symm)
  refine ⟨G,inst,π,κ,b,ki,sur,ker,bij,vert,gen,e,⟨ep,ek,?_⟩,?_⟩
  · intro x r h
    rw [← map_add]
    exact ec _ h
  · rintro f ⟨fp,fk,fc⟩
    apply uniq f
    refine ⟨fp,fk,?_⟩
    intro x hx
    simpa using fc x 0 (by simpa using hx)

end Q484.JointCrystal

