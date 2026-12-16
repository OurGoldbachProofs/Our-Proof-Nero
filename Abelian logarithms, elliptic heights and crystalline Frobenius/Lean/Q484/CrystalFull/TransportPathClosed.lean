import Q484.Crystal.TraceTransportTruncForms

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R S T : Type u} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T]
  (f : S →ₐ[R] T) (d e : Derivation R T T)

theorem transport_path_direction :
    ∃ F : Ω[S⁄R] →ₗ[R] T, (∀ x y, F (x • D R S y) = f x * d (f y)) ∧
      ∀ (x : S) w, F (x • w) = f x * F w := by
  letI : Algebra S T := f.toRingHom.toAlgebra
  letI : IsScalarTower R S T := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let δ : Derivation R S T := Derivation.mk' (d.toLinearMap.comp f.toLinearMap) (by
    intro x y
    rw [Algebra.smul_def, Algebra.smul_def]
    change d (f (x*y)) = f x * d (f y) + f y * d (f x)
    rw [map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul])
  refine ⟨δ.liftKaehlerDifferential.restrictScalars R,?_,?_⟩
  · intro x y
    rw [LinearMap.restrictScalars_apply,map_smul,δ.liftKaehlerDifferential_comp_D,Algebra.smul_def]
    rfl
  · intro x w
    rw [LinearMap.restrictScalars_apply,map_smul,Algebra.smul_def]
    rfl

theorem transport_path_closed
    (comm : ∀ x, d (e x) = e (d x))
    (w : Ω[S⁄R]) (span : ∀ x : S, ∃ a : S, a • w = D R S x)
    (F G : Ω[S⁄R] →ₗ[R] T)
    (hF : ∀ x y, F (x • D R S y) = f x * d (f y))
    (hG : ∀ x y, G (x • D R S y) = f x * e (f y))
    (a : Ω[S⁄R]) : d (G a) = e (F a) := by
  obtain ⟨U,hU,u⟩ := transport_path_direction f d
  obtain ⟨V,hV,v⟩ := transport_path_direction f e
  have du (x : S) : U (D R S x) = d (f x) := by simpa using hU 1 x
  have dv (x : S) : V (D R S x) = e (f x) := by simpa using hV 1 x
  refine kahler_add_ext (d.toLinearMap.comp G) (e.toLinearMap.comp F) ?_ a
  intro x y
  change d (G (x • D R S y)) = e (F (x • D R S y))
  obtain ⟨b,hb⟩ := span x
  obtain ⟨c,hc⟩ := span y
  rw [hF,hG,Derivation.leibniz,Derivation.leibniz,comm]
  simp only [smul_eq_mul]
  have cross : e (f y) * d (f x) = d (f y) * e (f x) := by
    rw [← dv,← du,← du,← dv,← hb,← hc,u,u,v,v]
    ring
  rw [cross]

end Q484.Crystal
