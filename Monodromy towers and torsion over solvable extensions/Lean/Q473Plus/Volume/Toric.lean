import Q473Plus.Volume.Atlas

open scoped Classical
namespace Q473Plus.Volume.Cartier

variable {S : Type} [CommRing S] {r d : ℕ}

/-- Images of the base coordinates on a smooth toric chart. -/
def toricCoordinates (w : Fin r → Fin d → ℕ) (z : Fin d → S) (u : Fin r → S)
    (i : Fin r) : S := u i * ∏ a, z a ^ w i a

noncomputable def toricMap [Algebra ℂ S] (w : Fin r → Fin d → ℕ)
    (z : Fin d → S) (u : Fin r → S) : MvPolynomial (Fin r) ℂ →ₐ[ℂ] S :=
  MvPolynomial.aeval (toricCoordinates w z u)

theorem toricMap_X [Algebra ℂ S] (w : Fin r → Fin d → ℕ)
    (z : Fin d → S) (u : Fin r → S) (i : Fin r) :
    toricMap w z u (MvPolynomial.X i) = toricCoordinates w z u i := by
  simp [toricMap]

theorem toric_factor (w : Fin r → Fin d → ℕ)
    (z : Fin d → S) (u : Fin r → S) (a : Fin d) (i : Fin r) :
    toricCoordinates w z u i =
      (u i * ∏ k ∈ Finset.univ.erase a, z k ^ w i k) * z a ^ w i a := by
  unfold toricCoordinates
  rw [mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ a)]

/-- The distinguished column is the image of the primitive generator
of the chosen one-dimensional cone. The remaining columns need not
be units at its intersections with the other boundary components. -/
structure ToricPatch (ray : Ray) (m : ℕ) (ε : ℚ) (S : Type) [CommRing S] where
  r : ℕ
  d : ℕ
  a : Fin d
  z : Fin d → S
  w : Fin r → Fin d → ℕ
  u : Fin r → S
  v : Fin r → ℕ
  e : ℕ
  column : ∀ i, w i a = e * v i
  hlen : ray.length = (↑(∑ i, v i) : ℚ)
  he : ray.e = e
  n : ℕ
  p : ℕ
  hn : (n : ℚ) = m * ε
  hp : (p : ℚ) = m * (if ε * ray.length < 1 ∧ ray.finiteRay then 1 / ray.order else 0)
  other : S
  residual : S

namespace ToricPatch
variable {ray : Ray} {m : ℕ} {ε : ℚ} (C : ToricPatch ray m ε S)

def extracted : S := C.other * C.z C.a ^ C.e

def multiplier : S :=
  (∏ i, toricCoordinates C.w C.z C.u i) ^ C.n * C.extracted ^ C.p * C.residual

def chart : MonomialChart ray m ε (C.z C.a) C.multiplier where
  rank := C.r
  v := C.v
  e := C.e
  n := C.n
  p := C.p
  hlen := C.hlen
  he := C.he
  hn := C.hn
  hp := C.hp
  y := C.extracted
  coord := toricCoordinates C.w C.z C.u
  unit := fun i => C.u i * ∏ k ∈ Finset.univ.erase C.a, C.z k ^ C.w i k
  hc := by
    intro i
    rw [toric_factor C.w C.z C.u C.a i, C.column]
  hy := fun _ => dvd_mul_left _ _
  hb := dvd_mul_right _ _

theorem divides_extracted : C.z C.a ∣ C.extracted := by
  have h : 1 ≤ C.e := by
    have h' := ray.index_pos
    rw [C.he] at h'
    exact_mod_cast h'
  exact (dvd_pow_self _ (Nat.ne_of_gt h)).trans (dvd_mul_left _ _)

end ToricPatch
end Q473Plus.Volume.Cartier
