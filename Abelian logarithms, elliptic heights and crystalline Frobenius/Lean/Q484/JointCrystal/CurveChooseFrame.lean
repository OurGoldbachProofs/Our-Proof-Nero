import Q484.JointCrystal.CurveLocalFramePower

open NumberField
namespace Q484.JointCrystal

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {Y B D : Type} [AddCommGroup Y] [MulAction (L ≃ₐ[K] L) Y]

theorem curve_choose_frame
    (M : IntermediateField K L) [NumberField M] (w : Ideal (𝓞 M)) [w.IsMaximal]
    {R : Type} [CommRing R] [Algebra (𝓞 M) R] [IsLocalization w.primeCompl R]
    (ι : R →ₐ[𝓞 M] M) (N : ℕ)
    (π : Y → B) (inc : Additive Lˣ →+ Y)
    (vertical : ∀ t y, π (y + inc t) = π y)
    (S : Set Y) (chart : D → Y → L)
    (eqv : ∀ d (g : L ≃ₐ[K] L) y, π (g • y) = π y → chart d (g • y) = g (chart d y))
    (cover : ∀ b : B, ∃ d : D, ∀ y ∈ S, π y = b →
      (∃ (transition : R ≃ₗ[R] R) (mark : Rˣ),
        algebraMap M L (ι (transition 1)) * chart d y ^ N = algebraMap M L (ι mark)) ∧
      (∀ t : Additive Lˣ, N • t = 0 → chart d (y + inc t) = chart d y * (t.toMul : L))) :
    ∃ read : Y → L,
      (∀ (g : L ≃ₐ[K] L) y, π (g • y) = π y → read (g • y) = g (read y)) ∧
      (∀ y ∈ S, ∃ z : M, algebraMap M L z = read y ^ N ∧ localPowerUnit w z) ∧
      (∀ y ∈ S, ∀ t : Additive Lˣ, N • t = 0 → read (y + inc t) = read y * (t.toMul : L)) := by
  choose d hd using cover
  refine ⟨fun y => chart (d (π y)) y,?_,?_,?_⟩
  · intro g y hy
    dsimp only
    rw [hy]
    exact eqv _ _ _ hy
  · intro y hy
    obtain ⟨transition,mark,law⟩ := (hd (π y) y hy rfl).1
    exact curve_local_frame_power w ι transition mark _ N law
  · intro y hy t ht
    dsimp only
    rw [vertical t y]
    exact (hd (π y) y hy rfl).2 t ht

end Q484.JointCrystal

