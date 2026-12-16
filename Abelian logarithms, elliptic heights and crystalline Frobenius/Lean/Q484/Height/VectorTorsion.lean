import Mathlib

namespace Q484.Height

variable {V E A : Type*} [AddCommGroup V] [AddCommGroup E] [AddCommGroup A]

/-- The subgroup of geometric points annihilated by N. -/
def killedBy (N : ℕ) (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {x | N • x = 0}
  zero_mem' := smul_zero N
  add_mem' := by
    intro x y hx hy
    change N • x = 0 at hx
    change N • y = 0 at hy
    change N • (x + y) = 0
    rw [smul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    change N • x = 0 at hx
    change N • (-x) = 0
    rw [smul_neg, hx, neg_zero]

variable (N : ℕ) (i : V →+ E) (p : E →+ A)
  (hi : Function.Injective i) (hp : Function.Surjective p)
  (hex : ∀ z, p z = 0 ↔ ∃ v, i v = z)
  (hN : Function.Bijective (fun v : V => N • v))

def torsionProjection (N : ℕ) (p : E →+ A) : killedBy N E →+ killedBy N A where
  toFun x := ⟨p x.val, by
    change N • p x.val = 0
    rw [← map_nsmul, show N • x.val = 0 from x.property, map_zero]⟩
  map_zero' := Subtype.ext (map_zero p)
  map_add' x y := Subtype.ext (map_add p x.val y.val)

include hi hp hex hN in
theorem torsionProjection_bijective : Function.Bijective (torsionProjection N p) := by
  constructor
  · intro x y he
    have he' : p x.val = p y.val := congrArg Subtype.val he
    obtain ⟨v,hv⟩ := (hex (x.val - y.val)).mp (by rw [map_sub, he', sub_self])
    have hv0 : v = 0 := by
      apply hN.1
      apply hi
      change i (N • v) = i (N • (0 : V))
      rw [map_nsmul, hv, smul_sub, show N • x.val = 0 from x.property,
        show N • y.val = 0 from y.property, sub_self, smul_zero, map_zero]
    rw [hv0, map_zero] at hv
    exact Subtype.ext (sub_eq_zero.mp hv.symm)
  · intro y
    obtain ⟨z,hz⟩ := hp y.val
    obtain ⟨v,hv⟩ := (hex (N • z)).mp (by
      rw [map_nsmul, hz]
      exact y.property)
    obtain ⟨w,hw⟩ := hN.2 v
    change N • w = v at hw
    refine ⟨⟨z - i w, ?_⟩, ?_⟩
    · change N • (z - i w) = 0
      rw [smul_sub, ← map_nsmul, hw, hv, sub_self]
    · apply Subtype.ext
      change p (z - i w) = y.val
      rw [map_sub, hz, (hex (i w)).mpr ⟨w,rfl⟩, sub_zero]

noncomputable def vectorTorsionEquiv
    (hinj : Function.Injective i) (hsurj : Function.Surjective p)
    (heq : ∀ z, p z = 0 ↔ ∃ v, i v = z)
    (hbij : Function.Bijective (fun v : V => N • v)) :
    killedBy N E ≃+ killedBy N A :=
  AddEquiv.ofBijective (torsionProjection N p)
    (torsionProjection_bijective N i p hinj hsurj heq hbij)

theorem rational_nsmul_bijective [Module ℚ V] (h : 0 < N) :
    Function.Bijective (fun v : V => N • v) := by
  have hn : (N : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  have hinv (v : V) : (N : ℚ)⁻¹ • (N • v) = v := by
    rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hn]
  constructor
  · intro x y he
    change N • x = N • y at he
    exact (hinv x).symm.trans ((congrArg (fun z : V => (N : ℚ)⁻¹ • z) he).trans (hinv y))
  · intro v
    refine ⟨(N : ℚ)⁻¹ • v, ?_⟩
    change N • ((N : ℚ)⁻¹ • v) = v
    rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ hn]

variable {Γ : Type*} [Group Γ] [DistribMulAction Γ E] [DistribMulAction Γ A]

def torsionTranslate {G : Type*} [AddCommGroup G] [DistribMulAction Γ G]
    (g : Γ) (x : killedBy N G) : killedBy N G :=
  ⟨g • x.val, by
    change N • (g • x.val) = 0
    rw [← smul_comm g N, show N • x.val = 0 from x.property, smul_zero]⟩

include hi hp hex hN in
theorem vectorTorsionEquiv_equivariant (comm : ∀ (g : Γ) x, p (g • x) = g • p x)
    (g : Γ) (x : killedBy N E) :
    vectorTorsionEquiv N i p hi hp hex hN (torsionTranslate N g x) =
      torsionTranslate N g (vectorTorsionEquiv N i p hi hp hex hN x) :=
  Subtype.ext (comm g x.val)

end Q484.Height
