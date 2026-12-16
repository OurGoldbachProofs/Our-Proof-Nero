import Q473Plus.Elliptic.Double

namespace Q473Plus.Elliptic.Theta
open Q473Plus.Exact
open scoped commutatorElement

variable {R G : Type*} [CommRing R] [Group G]

def pairing (x y : Triple R) : R :=
  2*x.1*y.1 + x.2.1*y.2.2 + x.2.2*y.2.1

theorem jacobi (x y z : Triple R) :
    comm x (comm y z) = comm (comm x y) z + comm y (comm x z) := by
  ext <;> simp [comm] <;> ring

theorem nested (x y z : Triple R) :
    comm x (comm y z) =
      (2 * pairing x y) • z - (2 * pairing x z) • y := by
  ext <;> simp [comm,pairing] <;> ring

structure Chart (R G : Type*) [CommRing R] [Group G] where
  a : G → R
  t : G → Triple R
  unit : ∀ g, IsUnit (a g)
  one : t 1 = 0
  inv : ∀ g, t g⁻¹ = -t g
  invA : ∀ g, a g⁻¹ = a g
  mul : ∀ g h, t (g*h) = a g • t h + a h • t g + comm (t g) (t h)
  swap : ∀ g h, a (g*h) = a (h*g)

variable (C : Chart R G)

theorem comm_formula (g h : G) :
    C.t ⁅g,h⁆ = (2 : R) •
      (C.a (g*h) • comm (C.t g) (C.t h) +
        comm (C.a g • C.t h + C.a h • C.t g) (comm (C.t g) (C.t h))) := by
  rw [show ⁅g,h⁆ = (g*h)*(h*g)⁻¹ by simp [commutatorElement_def,mul_assoc],
    C.mul (g*h),C.inv,C.invA,C.mul g h,C.mul h g,C.swap h g]
  ext <;> simp [comm] <;> ring

theorem paired (g h : G) :
    C.t ⁅g,h⁆ + C.t ⁅g⁻¹,h⁻¹⁆ =
      C.a (g*h) • ((2 : R) • ((2 : R) • comm (C.t g) (C.t h))) := by
  rw [comm_formula,comm_formula,← mul_inv_rev,C.invA,C.swap h g,
    C.invA g,C.invA h,C.inv g,C.inv h]
  ext <;> simp [comm] <;> ring

def moduleOf (H : Subgroup G) := Submodule.span R (C.t '' (H : Set G))

def D (L : Submodule R (Triple R)) := bracketSpan (bracket R) L

def times (r : R) (L : Submodule R (Triple R)) := L.map (scale R r)

theorem mem_times {r : R} {L : Submodule R (Triple R)} {x : Triple R} :
    x ∈ times r L ↔ ∃ y ∈ L, r • y = x := Iff.rfl

theorem inD {L : Submodule R (Triple R)} {x y : Triple R} (hx : x ∈ L) (hy : y ∈ L) :
    comm x y ∈ D L := Submodule.subset_span ⟨x,hx,y,hy,rfl⟩

theorem inM {H : Subgroup G} {g : G} (hg : g ∈ H) :
    C.t g ∈ moduleOf C H := Submodule.subset_span ⟨g,hg,rfl⟩

theorem lie (H : Subgroup G) : D (moduleOf C H) ≤ moduleOf C H := by
  apply bracketSpan_le
  rintro _ ⟨g,hg,rfl⟩ _ ⟨h,hh,rfl⟩
  have e := inM C (H.mul_mem hg hh)
  rw [C.mul] at e
  exact ((moduleOf C H).add_mem_iff_right
    ((moduleOf C H).add_mem ((moduleOf C H).smul_mem _ (inM C hh))
      ((moduleOf C H).smul_mem _ (inM C hg)))).mp e

end Q473Plus.Elliptic.Theta
