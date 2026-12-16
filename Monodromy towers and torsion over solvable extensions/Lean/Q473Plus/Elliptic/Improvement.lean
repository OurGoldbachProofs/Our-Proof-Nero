import Q473Plus.Elliptic.Sandwich

namespace Q473Plus.Elliptic.Theta
open Q473Plus.Exact
variable {R G : Type*} [CommRing R] [Group G]

theorem times_comm {L : Submodule R (Triple R)} {x y : Triple R} {r : R}
    (hx : x ∈ L) (hy : y ∈ times r L) : comm x y ∈ times r (D L) := by
  obtain ⟨v,hv,rfl⟩ := mem_times.mp hy
  exact mem_times.mpr ⟨_,inD hx hv,(map_smul (bracket R x) r v).symm⟩

theorem nested_small (L : Submodule R (Triple R)) (r : R)
    (small : ∀ x ∈ L, ∀ y ∈ L, r ∣ 2 * pairing x y)
    {x y z : Triple R} (hx : x ∈ L) (hy : y ∈ L) (hz : z ∈ L) :
    comm x (comm y z) ∈ times r L := by
  rw [nested]
  obtain ⟨a,h⟩ := small x hx y hy
  obtain ⟨b,k⟩ := small x hx z hz
  rw [h,k]
  exact mem_times.mpr ⟨_,L.sub_mem (L.smul_mem a hz) (L.smul_mem b hy),
    by rw [smul_sub,mul_smul,mul_smul]⟩

theorem bracket_drop (L : Submodule R (Triple R)) (r : R)
    (small : ∀ x ∈ L, ∀ y ∈ L, r ∣ 2 * pairing x y) :
    D (D L) ≤ times r (D L) := by
  apply bracketSpan_le
  rintro _ ⟨x,hx,y,hy,rfl⟩ _ ⟨z,hz,w,hw,rfl⟩
  change comm (comm x y) (comm z w) ∈ times r (D L)
  rw [eq_sub_of_add_eq (jacobi x y (comm z w)).symm]
  exact (times r (D L)).sub_mem
    (times_comm hx (nested_small L r small hy hz hw))
    (times_comm hy (nested_small L r small hx hz hw))

theorem powerful (C : Chart R G) (H : Subgroup G) (r : R)
    (small : ∀ x ∈ moduleOf C H, ∀ y ∈ moduleOf C H, r ∣ 2 * pairing x y) :
    D (moduleOf C ⁅H,H⁆) ≤ times r (moduleOf C ⁅H,H⁆) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨x,hx,y,hy,rfl⟩
  obtain ⟨u,hu,rfl⟩ := mem_times.mp (upper C H hx)
  obtain ⟨v,hv,rfl⟩ := mem_times.mp (upper C H hy)
  obtain ⟨z,hz,e⟩ := mem_times.mp (bracket_drop _ r small (inD hu hv))
  change r • z = bracket R u v at e
  rw [map_smul,map_smul,LinearMap.smul_apply,← e]
  exact mem_times.mpr ⟨_, lower C H
    (mem_times.mpr ⟨_,mem_times.mpr ⟨_,hz,rfl⟩,rfl⟩), by
      rw [smul_comm r (2 : R),smul_comm r (2 : R)]⟩

end Q473Plus.Elliptic.Theta
