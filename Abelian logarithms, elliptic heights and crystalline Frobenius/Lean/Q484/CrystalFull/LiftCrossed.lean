import Q484.CrystalFull.LiftValue
import Q484.CrystalFull.LiftIntegral
import Q484.Crystal.TraceResidueCoords

namespace Q484.CrystalFull
open Q484.Crystal MvPolynomial Filter

/-- Specialize after multiplying through by the denominator. No
nonvanishing on the special fibre is assumed at this stage. -/
theorem crossed_reduction {R K k : Type*} [CommRing R] [Field K] [Field k]
    (f : R →+* K) (inj : Function.Injective f) (red : R →+* k)
    (E : WeierstrassCurve.Affine K) (D : WeierstrassCurve.Affine k)
    (r : E.Point → D.Point) (surj : Function.Surjective r)
    (chart : affineReduction f red E D r)
    (a : E.Point → E.Point) (b : D.Point → D.Point)
    (comm : ∀ x, r (a x) = b (r x))
    (finite : ∀ᶠ y in cofinite, y ∈ affineOpen D ∧ b y ∈ affineOpen D)
    (P Q : MvPolynomial Bool R) (j : Bool)
    (gen : ∀ᶠ x in cofinite, affineCoords E (a x) j *
        eval (affineCoords E x) (MvPolynomial.map f Q) =
      eval (affineCoords E x) (MvPolynomial.map f P)) :
    ∀ᶠ y in cofinite, affineCoords D (b y) j *
        eval (affineCoords D y) (MvPolynomial.map red Q) =
      eval (affineCoords D y) (MvPolynomial.map red P) := by
  filter_upwards [finite,trace_cofinite_specialize r gen] with y hy hg
  obtain ⟨x,rfl⟩ := surj y
  obtain ⟨u,hu,hru⟩ := chart.1 x hy.1
  obtain ⟨v,hv,hrv⟩ := chart.1 (a x) (by rw [comm]; exact hy.2)
  have h := hg x rfl
  rw [hu,hv,Function.comp_apply,lift_eval_map,lift_eval_map,← map_mul] at h
  rw [← comm,hrv,hru,Function.comp_apply,lift_eval_map,lift_eval_map,← map_mul,inj h]

/-- One primitive numerator or denominator suffices. At a good point
where the numerator survives, the crossed identity forces the
denominator to survive as well. -/
theorem denominator_of_primitive {G k : Type*} [Field k]
    (a p q : G → k)
    (cross : ∀ᶠ x in cofinite, a x * q x = p x)
    (prim : (∀ᶠ x in cofinite, p x ≠ 0) ∨ (∀ᶠ x in cofinite, q x ≠ 0)) :
    ∀ᶠ x in cofinite, q x ≠ 0 ∧ a x = p x / q x := by
  have good : ∀ᶠ x in cofinite, q x ≠ 0 := by
    rcases prim with hp|hq
    · filter_upwards [cross,hp] with x hx hpx
      intro hz
      exact hpx (hx.symm.trans (by rw [hz,mul_zero]))
    · exact hq
  filter_upwards [good,cross] with x hx he
  exact ⟨hx,(eq_div_iff hx).mpr he⟩

end Q484.CrystalFull
