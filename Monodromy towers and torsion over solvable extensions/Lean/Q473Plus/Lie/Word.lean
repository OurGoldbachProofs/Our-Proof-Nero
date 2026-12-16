import Q473Plus.Lie.Denominators
import Q473Plus.Lie.Nested

namespace Q473Plus.Lie
variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]

theorem scaled_anti (p : R) (M : Submodule R V) {a b : ℕ} (hle : a ≤ b) :
    scaled p b M ≤ scaled p a M := by
  rintro _ ⟨x,hx,rfl⟩
  refine ⟨_, M.smul_mem (p^(b-a)) hx, ?_⟩
  change p^a • p^(b-a) • x = p^b • x
  rw [← mul_smul, ← pow_add, Nat.add_sub_of_le hle]

/-- An individual homogeneous Dynkin word of degree j at least three,
with a possible extra factor p^a from a scaled argument. -/
theorem word_depth (p : ℕ) [Fact p.Prime]
    (b : V →ₗ[R] V →ₗ[R] V) (L : Submodule R V)
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
    (power : ∀ x ∈ L, ∀ y ∈ L, b x y ∈ scaled (p : R) 12 L)
    {x y : V} (hx : x ∈ L) (hy : y ∈ L)
    (zs : List V) (hz : ∀ z ∈ zs, z ∈ L)
    (m : List ℕ) {j k a d : ℕ} (hj : m.sum = j) (hdeg : zs.length + 2 = j)
    (hk : 0 < k) (hkj : k ≤ j) (h : 3 ≤ j)
    (hd : d = j * k * (m.map Nat.factorial).prod)
    (u : Rˣ) (factor : (d : R) = (p : R)^(multiplicity p d) * (u : R))
    (inj : Function.Injective fun z : V => (p : R)^(multiplicity p d) • z)
    (z : V) (term : (d : R) • z = (p : R)^a • nested b x y zs) :
    z ∈ scaled (p : R) (a+j) (layer b L 1) := by
  apply cancel_denominator (p : R) _ u factor inj
  rw [term]
  have hcost := word_decay p m hj hk hkj h
  rw [← hd] at hcost
  apply scaled_anti (p : R) _ (show multiplicity p d + (a+j) ≤ a+12*zs.length by omega)
  obtain ⟨v,hv,hv'⟩ := nested_depth b L (p : R) jac power hx hy zs hz
  change (p : R)^(12*zs.length) • v = nested b x y zs at hv'
  refine ⟨v,hv,?_⟩
  change (p : R)^(a+12*zs.length) • v = _
  rw [pow_add, mul_smul, hv']

end Q473Plus.Lie
