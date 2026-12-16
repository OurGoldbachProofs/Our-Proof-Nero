import Q484.JointCrystal.CurveLocalFramePower

open NumberField
namespace Q484.JointCrystal
variable {L Y B : Type} [Field L] [AddCommGroup Y] [AddCommGroup B]

theorem curve_frame_from_lift
    {F : Type} [Field F] [Algebra F L] {R : Type} [CommRing R]
    (ι : R →+* F) (N : ℕ) (p : Y →+ B) (inc : Additive Lˣ →+ Y)
    (inj : Function.Injective inc) (hex : ∀ y, p y = 0 ↔ ∃ z, inc z = y)
    (e : Y) (read : Y → L) (frame : ∀ t, read (e + inc t) = (t.toMul : L))
    (transition : R ≃ₗ[R] R) (mark : Rˣ) (r : Additive Lˣ)
    (ratio : algebraMap F L (ι (transition 1)) * (r.toMul : L) = algebraMap F L (ι mark))
    (y : Y) (base : p y = p e) (power : N • y = N • e + inc r) :
    algebraMap F L (ι (transition 1)) * read y ^ N = algebraMap F L (ι mark) ∧
      ∀ t : Additive Lˣ, read (y + inc t) = read y * (t.toMul : L) := by
  obtain ⟨s,hs⟩ := (hex (y-e)).mp (by rw [map_sub,base,sub_self])
  have hy : y = e + inc s := by rw [hs,add_comm,sub_add_cancel]
  rw [hy,smul_add,← map_nsmul] at power
  have hr : N • s = r := inj (add_left_cancel power)
  rw [hy,frame]
  constructor
  · have hp : (s.toMul : L)^N = (r.toMul : L) :=
      congrArg (fun v : Additive Lˣ => (v.toMul : L)) hr
    rw [hp,ratio]
  · intro t
    rw [add_assoc,← map_add,frame]
    rfl

end Q484.JointCrystal
