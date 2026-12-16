import Q473Plus.OpenCentralizer

namespace Q473Plus

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

def transvection (B : V →ₗ[R] V →ₗ[R] R) (alt : ∀ x, B x x = 0)
    (x : V) : V ≃ₗ[R] V where
  toFun y := y + B y x • x
  invFun y := y - B y x • x
  left_inv y := by simp [alt]
  right_inv y := by simp [alt]
  map_add' y z := by simp [add_smul]; abel
  map_smul' c y := by simp [smul_add,mul_smul]

theorem transvection_preserves (B : V →ₗ[R] V →ₗ[R] R) (alt : ∀ x, B x x = 0)
    (x y z : V) : B (transvection B alt x y) (transvection B alt x z) = B y z := by
  have h : B x z = -B z x := by
    have e := alt (z + x)
    simp only [map_add,LinearMap.add_apply,alt,zero_add,add_zero] at e
    exact eq_neg_of_add_eq_zero_left e
  change B (y + B y x • x) (z + B z x • x) = B y z
  simp [alt,h]
  ring

theorem centralizer_full [IsDomain R] [CharZero R] [Module.IsTorsionFree R V]
    {G : Type*} [Group G] (B : V →ₗ[R] V →ₗ[R] R) (alt : ∀ x, B x x = 0)
    (w v : V) (hw : B w v = 1) (f : V →ₗ[R] V) (ρ : G →* V ≃ₗ[R] V)
    (full : ∀ e : V ≃ₗ[R] V, (∀ x y, B (e x) (e y) = B x y) → ∃ g, ρ g = e)
    (H : Subgroup G) (finite : H.index ≠ 0)
    (comm : ∀ g ∈ H, ∀ y, f (ρ g y) = ρ g (f y)) :
    ∃ a : R, ∀ x, f x = a • x := by
  apply scalar_of_finite_index B alt w v hw f ρ _ H finite comm
  intro x
  obtain ⟨g,hg⟩ := full _ (transvection_preserves B alt x)
  exact ⟨g,fun y => by rw [hg]; rfl⟩

end Q473Plus
