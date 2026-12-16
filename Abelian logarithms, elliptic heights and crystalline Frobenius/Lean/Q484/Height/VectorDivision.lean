import Q484.Height.VectorTorsion

namespace Q484.Height

variable {V E A : Type*} [AddCommGroup V] [AddCommGroup E] [AddCommGroup A]
  (N : ℕ) (i : V →+ E) (p : E →+ A)
  (hi : Function.Injective i) (hp : Function.Surjective p)
  (hex : ∀ z, p z = 0 ↔ ∃ v, i v = z)
  (hN : Function.Bijective (fun v : V => N • v)) (P : E) (x : ℤ)

def divisionProjection (y : {y : E // N • y = x • P}) :
    {z : A // N • z = x • p P} :=
  ⟨p y.val, by rw [← map_nsmul, y.property, map_zsmul]⟩

include hi hp hex hN in
theorem divisionProjection_bijective :
    Function.Bijective (divisionProjection N p P x) := by
  constructor
  · intro y z he
    have he' : p y.val = p z.val := congrArg Subtype.val he
    obtain ⟨v,hv⟩ := (hex (y.val - z.val)).mp (by rw [map_sub, he', sub_self])
    have hv0 : v = 0 := by
      apply hN.1
      apply hi
      change i (N • v) = i (N • (0 : V))
      rw [map_nsmul, hv, smul_sub, y.property, z.property, sub_self, smul_zero, map_zero]
    rw [hv0, map_zero] at hv
    exact Subtype.ext (sub_eq_zero.mp hv.symm)
  · intro z
    obtain ⟨y,hy⟩ := hp z.val
    obtain ⟨v,hv⟩ := (hex (N • y - x • P)).mp (by
      rw [map_sub, map_nsmul, hy, z.property, map_zsmul, sub_self])
    obtain ⟨w,hw⟩ := hN.2 v
    change N • w = v at hw
    refine ⟨⟨y - i w, ?_⟩, ?_⟩
    · rw [smul_sub, ← map_nsmul, hw, hv, sub_sub_cancel]
    · apply Subtype.ext
      change p (y - i w) = z.val
      rw [map_sub, hy, (hex (i w)).mpr ⟨w,rfl⟩, sub_zero]

/-- Division fibres of the marked point in the vector extension and its quotient. -/
noncomputable def divisionEquiv (N : ℕ) (i : V →+ E) (p : E →+ A)
    (hi : Function.Injective i) (hp : Function.Surjective p)
    (hex : ∀ z, p z = 0 ↔ ∃ v, i v = z)
    (hN : Function.Bijective (fun v : V => N • v)) (P : E) (x : ℤ) :
    {y : E // N • y = x • P} ≃ {z : A // N • z = x • p P} :=
  Equiv.ofBijective _ (divisionProjection_bijective N i p hi hp hex hN P x)

def divisionShift (y : {y : E // N • y = x • P}) :
    {z : E // N • z = (x + (N : ℤ)) • P} :=
  ⟨y.val + P, by rw [smul_add, y.property, add_smul, natCast_zsmul]⟩

theorem divisionEquiv_shift (y : {y : E // N • y = x • P}) :
    divisionEquiv N i p hi hp hex hN P (x + (N : ℤ)) (divisionShift N P x y) =
      divisionShift N (p P) x (divisionEquiv N i p hi hp hex hN P x y) :=
  Subtype.ext (map_add p y.val P)

variable {Γ : Type*} [Group Γ] [DistribMulAction Γ E] [DistribMulAction Γ A]

def divisionTranslate (fixed : ∀ g : Γ, g • P = P) (g : Γ)
    (y : {y : E // N • y = x • P}) : {y : E // N • y = x • P} :=
  ⟨g • y.val, by rw [← smul_comm g N, y.property, smul_comm g x, fixed]⟩

theorem divisionEquiv_equivariant (comm : ∀ (g : Γ) y, p (g • y) = g • p y)
    (fixed : ∀ g : Γ, g • P = P) (g : Γ) (y : {y : E // N • y = x • P}) :
    divisionEquiv N i p hi hp hex hN P x (divisionTranslate N P x fixed g y) =
      divisionTranslate N (p P) x (fun a => (comm a P).symm.trans (congrArg p (fixed a)))
        g (divisionEquiv N i p hi hp hex hN P x y) :=
  Subtype.ext (comm g y.val)

theorem divisionTranslate_one (fixed : ∀ g : Γ, g • P = P)
    (y : {y : E // N • y = x • P}) :
    divisionTranslate N P x fixed 1 y = y :=
  Subtype.ext (one_smul Γ y.val)

theorem divisionTranslate_mul (fixed : ∀ g : Γ, g • P = P) (g h : Γ)
    (y : {y : E // N • y = x • P}) :
    divisionTranslate N P x fixed (g * h) y =
      divisionTranslate N P x fixed g (divisionTranslate N P x fixed h y) :=
  Subtype.ext (mul_smul g h y.val)

end Q484.Height
