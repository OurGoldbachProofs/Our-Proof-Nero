import Q484.Height.EllipticLift
import Q484.Height.ColumnField

namespace Q484.Height
variable {G A T D B U : Type} [AddCommGroup G] [AddCommGroup A] [AddCommGroup T]
    [AddCommGroup D] [AddCommGroup B] [AddCommGroup U]

/-- The integral lift of a division point on the quotient can be corrected
by a toric unit. All other lifts differ by a toric torsion point. -/
theorem integral_division_fibre (N : ℕ)
    (i : T →+ G) (p : G →+ A) (hi : Function.Injective i)
    (hex : ∀ y, p y = 0 ↔ ∃ z, i z = y)
    (ι : U →+ D) (π : D →+ B) (onto : Function.Surjective π)
    (exactO : ∀ y, π y = 0 ↔ ∃ z, ι z = y)
    (div : Function.Surjective (fun u : U => N • u))
    (j : D →+ G) (k : B →+ A) (hk : Function.Injective k)
    (comm : ∀ y, p (j y) = k (π y))
    (tor : ∀ a : T, N • a = 0 → ∃ z, j z = i a)
    (R : D) (base : ∀ a : A, N • a = k (π R) → ∃ b, k b = a)
    (y : G) (hy : N • y = j R) :
    ∃ z : D, j z = y := by
  obtain ⟨b,hb⟩ := base (p y) (by rw [← map_nsmul,hy,comm])
  have hNb : N • b = π R := hk (by rw [map_nsmul,hb,← map_nsmul,hy,comm])
  obtain ⟨z,hz,hπ⟩ := lift_division_point N ι π onto exactO div R b hNb
  obtain ⟨a,ha⟩ := (hex (y - j z)).mp (by rw [map_sub,comm,hπ,hb,sub_self])
  have hNa : N • a = 0 := hi (by
    rw [map_nsmul,ha,smul_sub,hy,← map_nsmul,hz,sub_self,map_zero])
  obtain ⟨z',hz'⟩ := tor a hNa
  exact ⟨z' + z,by rw [map_add,hz',ha,sub_add_cancel]⟩

theorem integral_torus_division {O : Type} [CommRing O] (J : Type) (N : ℕ)
    (roots : ∀ u : Oˣ, ∃ v : Oˣ, v ^ N = u) :
    Function.Surjective (fun a : J → Additive Oˣ => N • a) := by
  intro a
  choose v hv using fun j => roots (a j).toMul
  exact ⟨fun j => Additive.ofMul (v j),funext fun j => congrArg Additive.ofMul (hv j)⟩

theorem integral_torus_torsion {O L J : Type} [CommRing O] [Field L]
    (N : ℕ) (map : O →+* L)
    (roots : ∀ u : Lˣ, u ^ N = 1 → ∃ v : Oˣ, Units.map map.toMonoidHom v = u)
    (i : (J → Additive Lˣ) →+ G) (ι : (J → Additive Oˣ) →+ D) (j : D →+ G)
    (toric : ∀ z, j (ι z) = i (fun s => Additive.ofMul (Units.map map.toMonoidHom (z s).toMul)))
    (a : J → Additive Lˣ) (ha : N • a = 0) : ∃ z, j z = i a := by
  choose v hv using fun s => roots (a s).toMul
    (show (a s).toMul ^ N = 1 from congrArg Additive.toMul (congrFun ha s))
  refine ⟨ι (fun s => Additive.ofMul (v s)),?_⟩
  rw [toric]
  exact congrArg i (funext fun s => congrArg Additive.ofMul (hv s))

end Q484.Height
