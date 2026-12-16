import Q473Plus.Effect.Pack
import Q473Plus.Effect.Shear
import Q473Plus.Effect.CoordinateFrame

namespace Q473Plus.Effect.Coleman
open Q473.Polar Module
variable {V Y : Type*} [NormedAddCommGroup V] [NormedSpace ℚ V] {i P : ℕ}

def slicePack (L : AddSubgroup V) (S : Submodule ℚ V)
    (T : Pairs V ≃ₗ[ℚ] Pairs V) :
    slice T ((L.prod L).prod (L.prod L)) ((S.prod S).prod (S.prod S)) ≃+
    slice (reblock T) (fourIntegral L) (Submodule.pi Set.univ (fun _ => S)) where
  toFun x := ⟨pack x.val,(pack_slice L S T _).mpr x.property⟩
  invFun y := ⟨pack.symm y.val,(pack_slice L S T _).mp
    (by rw [LinearEquiv.apply_symm_apply]; exact y.property)⟩
  left_inv x := Subtype.ext (pack.symm_apply_apply _)
  right_inv y := Subtype.ext (pack.apply_symm_apply _)
  map_add' x y := Subtype.ext (map_add pack x.val y.val)

theorem marked_of_coordinates (D : IntersectionCoordinates i)
    (L : AddSubgroup V) (r : ℝ) (point : PolarPrime P → Y)
    (Z : V × V →+ V × V) (hZ : ∀ x ∈ L.prod L, Z x ∈ L.prod L)
    (α : (Fin D.n → ℤ) →+ V × V) (β : (Fin (2*i) → ℤ) →+ V × V)
    (ha : Function.Injective α) (hb : Function.Injective β)
    (ea : ∀ x, x ∈ L.prod L ↔ ∃ a, α a = x)
    (eb : ∀ x, x ∈ L.prod L ⊓ ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup ↔
      ∃ a, β a = x)
    (hj : ∀ a, α (D.j a) = β a) (hz : ∀ a, α (D.Z a) = Z (β a))
    (b : Basis (Fin (4*i)) ℤ (FourLattice i))
    (G : Matrix (Fin (4*i)) (Fin (4*i)) ℝ) (hG : G.det ≠ 0)
    (metric : ∀ x y : FourLattice i, pairing b G x y =
      polarForm (pack ((β.prodMap β) x)) (pack ((β.prodMap β) y)))
    (polar : ∀ s t : PolarPrime P, point s = point t →
      ∃ f : (Fin 4 → V) ≃ₗ[ℚ] (Fin 4 → V),
        (∀ x, f x ∈ fourIntegral L ↔ x ∈ fourIntegral L) ∧
        ∀ x, energy (reblock (polarT t.prime.ne_zero t.a t.c Z) (f x)) =
          energy (reblock (polarT s.prime.ne_zero s.a s.c Z) x)) :
    Nonempty (MarkedIntersections Y L i P r) := by
  choose e he using fun s : PolarPrime P => coordinate_frame D s Z (L.prod L)
    ((shortSpan L r).prod (shortSpan L r)) hZ α β ha hb ea eb hj hz
  refine marked_of_pullback D L r point (fun s => reblock (polarT s.prime.ne_zero s.a s.c Z))
    (fun s => reblock_den L s Z hZ) (fun s => (e s).trans (slicePack L (shortSpan L r) _))
    (fun s => b.map (shear s).symm.toIntLinearEquiv) G hG ?_ polar
  intro s x y
  rw [pairing_shear, metric, shear_natural, shear_natural, ← he, ← he, map_nsmul,
    map_nsmul, polar_scale]
  rfl

end Q473Plus.Effect.Coleman
