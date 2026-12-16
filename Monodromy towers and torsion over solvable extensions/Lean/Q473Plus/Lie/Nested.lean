import Q473Plus.Lie.Growth
namespace Q473Plus.Lie

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (b : V →ₗ[R] V →ₗ[R] V) (L : Submodule R V) (p : R)

def scaled (a : ℕ) (M : Submodule R V) : Submodule R V :=
  M.map (p^a • LinearMap.id)

theorem bracket_mem {x y : V} (hx : x ∈ L) (hy : y ∈ L) :
    b x y ∈ layer b L 1 := by
  rw [layer]
  exact Submodule.subset_span ⟨x,hx,y,hy,rfl⟩

theorem bracket_action
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
    (power : ∀ x ∈ L, ∀ y ∈ L, b x y ∈ scaled p 12 L)
    {x : V} (hx : x ∈ L) :
    layer b L 1 ≤ (scaled p 12 (layer b L 1)).comap (b x) := by
  conv_lhs => rw [layer]
  apply Submodule.span_le.mpr
  rintro _ ⟨y,hy,z,hz,rfl⟩
  change b x (b y z) ∈ scaled p 12 (layer b L 1)
  obtain ⟨u,hu,hu'⟩ := power x hx y hy
  obtain ⟨v,hv,hv'⟩ := power x hx z hz
  change p^12 • u = b x y at hu'
  change p^12 • v = b x z at hv'
  rw [jac, ← hu', ← hv', map_smul (b y), map_smul b, LinearMap.smul_apply, ← smul_add]
  exact ⟨_, (layer b L 1).add_mem (bracket_mem b L hu hz) (bracket_mem b L hy hv), rfl⟩

def nested (x y : V) : List V → V
  | [] => b x y
  | z :: zs => b z (nested x y zs)

theorem nested_depth
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
    (power : ∀ x ∈ L, ∀ y ∈ L, b x y ∈ scaled p 12 L)
    {x y : V} (hx : x ∈ L) (hy : y ∈ L)
    (zs : List V) (hz : ∀ z ∈ zs, z ∈ L) :
    nested b x y zs ∈ scaled p (12*zs.length) (layer b L 1) := by
  induction zs with
  | nil =>
    refine ⟨_,bracket_mem b L hx hy,?_⟩
    simp [nested]
  | cons z zs ih =>
    obtain ⟨u,hu,hu'⟩ := ih (fun w hw => hz w (List.mem_cons_of_mem _ hw))
    change p^(12*zs.length) • u = nested b x y zs at hu'
    obtain ⟨v,hv,hv'⟩ := bracket_action b L p jac power (hz z (by simp)) hu
    change p^12 • v = b z u at hv'
    refine ⟨v,hv,?_⟩
    change p^(12*(zs.length+1)) • v = b z (nested b x y zs)
    rw [Nat.mul_succ, pow_add, mul_smul, hv', ← hu', map_smul]

theorem derived_power
    (jac : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z))
    (power : ∀ x ∈ L, ∀ y ∈ L, b x y ∈ scaled p 12 L)
    (x : V) (hx : x ∈ layer b L 1) (y : V) (hy : y ∈ layer b L 1) :
    b x y ∈ scaled p 12 (layer b L 1) := by
  have le : layer b L 1 ≤ L := by
    rw [layer]
    apply Submodule.span_le.mpr
    rintro _ ⟨u,hu,v,hv,rfl⟩
    obtain ⟨w,hw,hw'⟩ := power u hu v hv
    change p^12 • w = b u v at hw'
    rw [← hw']
    exact L.smul_mem _ hw
  exact bracket_action b L p jac power (le hx) hy

theorem cancel_denominator (D : Submodule R V)
    {d v n : ℕ} (u : Rˣ) (factor : (d : R) = p^v * (u : R))
    (inj : Function.Injective fun z : V => p^v • z)
    (z : V) (hz : (d : R) • z ∈ scaled p (v+n) D) :
    z ∈ scaled p n D := by
  obtain ⟨w,hw,hw'⟩ := hz
  change p^(v+n) • w = (d : R) • z at hw'
  rw [pow_add, factor, mul_smul, mul_smul] at hw'
  have he : p^n • w = (u : R) • z := inj hw'
  refine ⟨_,D.smul_mem (↑u⁻¹ : R) hw,?_⟩
  change p^n • ((↑u⁻¹ : R) • w) = z
  rw [smul_comm, he, ← mul_smul, Units.inv_mul, one_smul]

end Q473Plus.Lie
