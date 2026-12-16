import Mathlib

namespace Q484.Smooth

variable {V : Type*} [AddCommGroup V] [Module ℂ V] {k : ℕ}

noncomputable def prodPhase (q : V) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Fin k => ℂ) V :=
  MultilinearMap.mkPiRing ℂ (Fin k) q

@[simp] theorem prodPhase_apply (q : V) (x : Fin k → ℂ) :
    prodPhase q x = (∏ i, x i) • q := by
  rfl

end Q484.Smooth
