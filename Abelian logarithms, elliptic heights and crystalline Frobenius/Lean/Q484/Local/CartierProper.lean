import Q484.Local.CartierIntersection
import Q484.Local.CutRange
import Q484.Geometry.ProjectivePole

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Local
set_option backward.isDefEq.respectTransparency false

theorem cartier_proper {X Y : Scheme.{0}} [AlgebraicGeometry.IsIntegral Y]
    (j : X ⟶ Y) (h : EffectiveCartierImmersion j) : Set.range j ≠ Set.univ := by
  obtain ⟨hj, hloc⟩ := h
  let : IsClosedImmersion j := hj
  obtain ⟨x⟩ := (inferInstance : Nonempty Y)
  obtain ⟨V,hx,hV,a,ha,he⟩ := hloc x
  let : Nonempty V := ⟨⟨x,hx⟩⟩
  have hn : a ≠ 0 := by
    intro hzero
    have hz : (0 : Γ(Y,V)) = 1 := ha (by simp [hzero])
    exact zero_ne_one hz
  let p := (⊥ : PrimeSpectrum Γ(Y,V))
  have hp : hV.fromSpec p ∈ Y.basicOpen a := by
    change p ∈ hV.fromSpec ⁻¹ᵁ Y.basicOpen a
    rw [← fromSpec_basic hV a, specBasic]
    change a ∉ (⊥ : Ideal Γ(Y,V))
    exact fun hmem => hn (Ideal.mem_bot.mp hmem)
  have hv : hV.fromSpec p ∈ V := by
    change p ∈ hV.fromSpec ⁻¹ᵁ V
    rw [hV.fromSpec_preimage_self]
    trivial
  intro hr
  exact ((cut_range j V hV a he _ hv).mp (by rw [hr]; trivial)) hp

end Q484.Local

