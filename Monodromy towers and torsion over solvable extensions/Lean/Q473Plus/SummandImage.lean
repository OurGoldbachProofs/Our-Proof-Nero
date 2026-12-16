import Q473Plus.Summand

namespace Q473Plus
open Matrix
variable {p : ℕ} [Fact p.Prime] {N M : Type} [Fintype N] [DecidableEq N]
  [Fintype M] [DecidableEq M]
local notation "Small" => Matrix.GeneralLinearGroup N ℤ_[p]
local notation "Large" => Matrix.GeneralLinearGroup M ℤ_[p]

structure ImageSummand (H : Subgroup Small) (G : Subgroup Large) where
  incl : Matrix M N ℤ_[p]
  proj : Matrix N M ℤ_[p]
  retract : proj * incl = 1
  lift : ∀ x ∈ H, ∃ z ∈ G, incl * x.val = z.val * incl
  descend : ∀ z ∈ G, ∃ x ∈ H, proj * z.val = x.val * proj
  stable : ∀ z ∈ G, ∃ x ∈ H, incl * x.val = z.val * incl
  onto : ∀ x ∈ H, ∃ z ∈ G, proj * z.val = x.val * proj

theorem summand_conjugacy {H J : Subgroup Small} {G : Subgroup Large}
    (i : ImageSummand H G) (j : ImageSummand J G)
    (same : i.proj.map PadicInt.toZMod = j.proj.map PadicInt.toZMod) :
    ∃ (a : Small) (e : H ≃* J), ∀ x, a * x.val = (e x).val * a := by
  let a := Matrix.GeneralLinearGroup.mk'' _ (retract_unit i.incl i.proj j.proj i.retract same)
  have intertwine (x y : Small) (z : Large)
      (h : i.incl * x.val = z.val * i.incl)
      (k : j.proj * z.val = y.val * j.proj) : a * x = y * a := by
    apply Units.ext
    change j.proj * i.incl * x.val = y.val * (j.proj * i.incl)
    rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, k, Matrix.mul_assoc]
  refine ⟨a, conjugacy_of_intertwining H J a ?_ ?_⟩
  · intro x hx
    obtain ⟨z,hz,h⟩ := i.lift x hx
    obtain ⟨y,hy,k⟩ := j.descend z hz
    exact ⟨y,hy,intertwine x y z h k⟩
  · intro y hy
    obtain ⟨z,hz,k⟩ := j.onto y hy
    obtain ⟨x,hx,h⟩ := i.stable z hz
    exact ⟨x,hx,intertwine x y z h k⟩

end Q473Plus
