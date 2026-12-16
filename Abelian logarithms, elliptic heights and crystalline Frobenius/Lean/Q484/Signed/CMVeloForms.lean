import Q484.Signed.Isogeny
import Q484.Height.Quadratic

namespace Q484.Signed
open Q484.Height

variable {G H K ι : Type*} [AddCommGroup G] [AddCommGroup H] [Field K] [CharZero K]

noncomputable def cmVeloForm (h : G → K) (u : G →+ K) (ci : K) (x y : G) : K :=
  heightPolar h x y + ci * u x * u y

theorem cm_velo_form_bilinear (h : G → K) (u : G →+ K) (ci : K)
    (h0 : h 0 = 0) (hp : ∀ x y, h (x+y) + h (x-y) = 2*h x + 2*h y) :
    (∀ x y z, cmVeloForm h u ci (x+y) z = cmVeloForm h u ci x z + cmVeloForm h u ci y z) ∧
    (∀ x y z, cmVeloForm h u ci x (y+z) = cmVeloForm h u ci x y + cmVeloForm h u ci x z) := by
  obtain ⟨_,left,right,_⟩ := heightPolar_bilinear h h0 hp
  constructor
  · intro x y z
    simp only [cmVeloForm,left,map_add]
    ring
  · intro x y z
    simp only [cmVeloForm,right,map_add]
    ring

noncomputable def cmVeloBilinear (h : G → K) (u : G →+ K) (ci : K)
    (h0 : h 0 = 0) (hp : ∀ x y, h (x+y) + h (x-y) = 2*h x + 2*h y) :
    G →+ G →+ K :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (cmVeloForm h u ci x)
    ((cm_velo_form_bilinear h u ci h0 hp).2 x)) (fun x y =>
      AddMonoidHom.ext (fun z => (cm_velo_form_bilinear h u ci h0 hp).1 x y z))

theorem cm_velo_forms (u : G →+ K) (v : H →+ K) (f : G →+ H)
    (h : G → K) (g : H → K) (l μ n c ci : K)
    (pull : ∀ P, v (f P) = l*u P ∧ g (f P) = n*h P + l*μ*(u P)^2)
    (line : l*μ + l^2*c = n*ci) (b : ι → G) :
    Matrix.of (fun i j => cmVeloForm g v c (f (b i)) (f (b j))) =
      n • Matrix.of (fun i j => cmVeloForm h u ci (b i) (b j)) := by
  ext i j
  change cmVeloForm g v c (f (b i)) (f (b j)) = n * cmVeloForm h u ci (b i) (b j)
  unfold cmVeloForm
  rw [(pull _).1,(pull _).1]
  refine iso_signed_pullback ?_ line
  unfold heightPolar
  rw [← map_add f,(pull _).2,(pull _).2,(pull _).2,map_add u]
  ring

end Q484.Signed
