import Q484.Curve.SigmaAxis
import Q484.Curve.SigmaComplete
namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Filter Topology Q484.Geometry Q484.Local Q484.Rank Q484.Spread Module
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]

theorem sigma_finite_bijective (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
    [Algebra k L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (X Y : AbelianVariety k) (u : X.variety ⟶ Y.variety) [IsMonHom u]
    (sur : Function.Surjective (mapPoints X Y u)) (fin : Finite (mapPoints X Y u).ker) :
    Function.Bijective (factorDifferential Y X u) := by
  classical
  have hr := subgroup_cover L p X X Y u u (by
    intro x
    obtain ⟨y,rfl⟩ := sur x
    exact ⟨y,0,by rw [map_zero,add_zero]⟩)
  rw [sup_idem] at hr
  have hs := LinearMap.range_eq_top.mp hr
  obtain ⟨d,D,hD⟩ := Y.exists_goodParameters
  obtain ⟨n,C,j,hC,eq⟩ := sigma_complete L X Y u hs D hD
  have hj : Function.Surjective j := by
    intro a
    by_contra h
    obtain ⟨W,hW,zero⟩ := sigma_zero_neighborhood L p X Y u D hD
    obtain ⟨N,hN⟩ := eventually_atTop.1 (sigma_axis (L := L) p X C hC a W hW)
    have hp : 1 < p := (Fact.out : p.Prime).one_lt
    let f := fun x : (mapPoints X Y u).ker => X.parameterValues (L := L) C x.val a
    have sub : Set.range (fun m : ℕ => (p : L)^(N+m)) ⊆ Set.range f := by
      rintro _ ⟨m,rfl⟩
      obtain ⟨x,hx,ex⟩ := hN (N+m) (by omega)
      have he : X.parameterValues (L := L) C x a = (p : L)^(N+m) := by simp [ex]
      have ne : X.parameterValues (L := L) C x ≠ 0 := by
        intro hz
        rw [hz, Pi.zero_apply] at he
        exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega : p ≠ 0)) he.symm
      have hk : x ∈ (mapPoints X Y u).ker := by
        apply AddMonoidHom.mem_ker.mpr
        apply zero x hx
        funext i
        rw [← eq x ne i,ex]
        have hi : j i ≠ a := fun hi => h ⟨i,hi⟩
        simp [Pi.single_apply,hi]
      exact ⟨⟨x,hk⟩,he⟩
    apply (Set.infinite_range_of_injective (f := fun m : ℕ => (p : L)^(N+m)) ?_)
      ((Set.finite_range f).subset sub)
    intro b c he
    change (p : L)^(N+b) = (p : L)^(N+c) at he
    have e : p^(N+b) = p^(N+c) := by exact_mod_cast he
    have := (pow_right_strictMono₀ hp).injective e
    omega
  have := lieSpace_finite X.variety X.origin
  have := lieSpace_finite Y.variety Y.origin
  have he : finrank k (lieSpace X.variety X.origin) = finrank k (lieSpace Y.variety Y.origin) := by
    rw [← card_eq_lie_finrank X C hC,← card_eq_lie_finrank Y D hD]
    exact (Fintype.card_congr (Equiv.ofBijective j ⟨j.injective,hj⟩)).symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs,hs⟩

end Q484.Curve
