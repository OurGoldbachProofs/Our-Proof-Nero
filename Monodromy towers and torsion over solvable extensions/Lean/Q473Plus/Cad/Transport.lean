import Q473Plus.Cad.Block

namespace Q473Plus.Cad

variable {G Γ ι : Type*} [Group G] [Group Γ] [MulAction G ι]

/-- The maps on the individual stalks of an induced representation. -/
structure StalkAction (G Γ ι : Type*) [Group G] [Group Γ] [MulAction G ι] where
  act : G → ι → Γ
  one : ∀ i, act 1 i = 1
  mul : ∀ a b i, act (a * b) i = act a (b • i) * act b i

namespace StalkAction

variable (A : StalkAction G Γ ι)

def onBlock (i : ι) : MulAction.stabilizer G i →* Γ where
  toFun x := A.act x i
  map_one' := A.one i
  map_mul' x y := by
    change A.act ((x : G) * (y : G)) i = A.act x i * A.act y i
    rw [A.mul, show (y : G) • i = i from y.property]

theorem act_conjugate (a g : G) (i : ι) (hg : g • i = i) :
    A.act (a * g * a⁻¹) (a • i) = A.act a i * A.act g i * (A.act a i)⁻¹ := by
  have hi : A.act a⁻¹ (a • i) * A.act a i = 1 := by
    rw [← A.mul, inv_mul_cancel, A.one]
  rw [A.mul, inv_smul_smul, A.mul, hg, eq_inv_of_mul_eq_one_left hi]

theorem mem_image (H : Subgroup G) (i : ι) (x : Γ) :
    x ∈ blockImage (MulAction.stabilizer G i) (A.onBlock i) H ↔
      ∃ g ∈ H, g • i = i ∧ A.act g i = x := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    exact ⟨g, hg, g.property, rfl⟩
  · rintro ⟨g, hg, hgi, rfl⟩
    exact ⟨⟨g, hgi⟩, hg, rfl⟩

theorem image_conjugate (H : Subgroup G) (a : G) (i : ι) :
    blockImage (MulAction.stabilizer G (a • i)) (A.onBlock (a • i))
      (H.map (MulAut.conj a).toMonoidHom) =
    (blockImage (MulAction.stabilizer G i) (A.onBlock i) H).map
      (MulAut.conj (A.act a i)).toMonoidHom := by
  ext x
  rw [A.mem_image]
  constructor
  · rintro ⟨_, ⟨g, hg, rfl⟩, hfix, rfl⟩
    change (a * g * a⁻¹) • (a • i) = a • i at hfix
    rw [mul_smul, inv_smul_smul, mul_smul] at hfix
    have hgi := (MulAction.injective a) hfix
    refine ⟨A.act g i, (A.mem_image H i _).2 ⟨g, hg, hgi, rfl⟩, ?_⟩
    exact (A.act_conjugate a g i hgi).symm
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨g, hg, hgi, rfl⟩ := (A.mem_image H i y).1 hy
    refine ⟨a * g * a⁻¹, ⟨g, hg, rfl⟩, ?_, A.act_conjugate a g i hgi⟩
    rw [mul_smul, inv_smul_smul, mul_smul, hgi]

theorem finite_projected {X : Type*} [Finite ι] (R : Set (Subgroup G))
    (hR : R.Finite) (L : X → Subgroup G) (block : X → ι)
    (hr : ∀ x, ∃ H ∈ R, ∃ a : G, L x = H.map (MulAut.conj a).toMonoidHom) :
    ∃ T : Set (Subgroup Γ), T.Finite ∧ ∀ x, ∃ K ∈ T, ∃ γ : Γ,
      blockImage (MulAction.stabilizer G (block x)) (A.onBlock (block x)) (L x) =
        K.map (MulAut.conj γ).toMonoidHom := by
  apply finite_block_representatives (MulAction.stabilizer G) A.onBlock R hR
  intro x
  obtain ⟨H, hH, a, ha⟩ := hr x
  refine ⟨H, hH, a⁻¹ • block x, A.act a (a⁻¹ • block x), ?_⟩
  rw [ha]
  have hh := A.image_conjugate H a (a⁻¹ • block x)
  have he : a • (a⁻¹ • block x) = block x := by
    rw [← mul_smul, mul_inv_cancel, one_smul]
  rw [he] at hh
  exact hh

end StalkAction
end Q473Plus.Cad
