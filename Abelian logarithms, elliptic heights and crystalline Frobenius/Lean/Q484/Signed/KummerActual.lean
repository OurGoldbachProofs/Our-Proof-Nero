import Q484.Height.WeierstrassAction

namespace Q484.Signed
open WeierstrassCurve.Affine Q484.Height
noncomputable section

section
variable (p : ℕ) (V : Type*) [AddCommGroup V]

def galoisPrimary : AddSubgroup V where
  carrier := {x | ∃ n : ℕ, p ^ n • x = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  neg_mem' := by
    rintro x ⟨n, hn⟩
    exact ⟨n, by rw [smul_neg, hn, neg_zero]⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨m, hm⟩
    refine ⟨n + m, ?_⟩
    have h : p ^ (n + m) • x = 0 := by
      rw [pow_add, mul_comm, mul_smul, hn, smul_zero]
    rw [smul_add, h, zero_add, pow_add, mul_smul, hm, smul_zero]

theorem galoisPrimary_range (x : V) :
    x ∈ (galoisPrimary p V).subtype.range ↔ ∃ n : ℕ, p ^ n • x = 0 := by
  constructor
  · rintro ⟨m, rfl⟩
    exact m.property
  · exact fun h => ⟨⟨x, h⟩, rfl⟩

variable (G : Type*) [Group G] [DistribMulAction G V]

def galoisPrimaryAction : DistribMulAction G (galoisPrimary p V) where
  smul g x := ⟨g • x.val, by
    obtain ⟨n, hn⟩ := x.property
    exact ⟨n, by rw [smul_comm (p ^ n) g, hn, smul_zero]⟩⟩
  one_smul x := Subtype.ext (one_smul G x.val)
  mul_smul g h x := Subtype.ext (mul_smul g h x.val)
  smul_zero g := Subtype.ext (smul_zero g : g • (0 : V) = 0)
  smul_add g x y := Subtype.ext (smul_add g x.val y.val)

theorem galoisPrimary_equivariant :
    letI := galoisPrimaryAction p V G
    ∀ (g : G) (m : galoisPrimary p V),
      (galoisPrimary p V).subtype (g • m) = g • (galoisPrimary p V).subtype m :=
  fun _ _ => rfl

theorem galoisPrimary_continuous [TopologicalSpace G] [TopologicalSpace V]
    [ContinuousSMul G V] :
    letI := galoisPrimaryAction p V G
    ContinuousSMul G (galoisPrimary p V) := by
  letI := galoisPrimaryAction p V G
  constructor
  exact (continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _

end

local notation "Ω" => AlgebraicClosure ℚ

private theorem rational_of_all_fixed (x : Ω) (h : ∀ σ : Ω ≃ₐ[ℚ] Ω, σ x = x) :
    ∃ q : ℚ, algebraMap ℚ Ω q = x := by
  apply IntermediateField.mem_bot.mp
  rw [← InfiniteGalois.fixedField_fixingSubgroup (⊥ : IntermediateField ℚ Ω),
    IntermediateField.mem_fixedField_iff]
  exact fun σ _ => h σ

variable (E : WeierstrassCurve.Affine ℚ) [DecidableEq Ω]

theorem kummerPoint_injective : Function.Injective (weierstrassBasePoint E Ω) := by
  rintro (_ | ⟨x,y,h⟩) (_ | ⟨u,v,k⟩) he
  · rfl
  · contradiction
  · contradiction
  · change Point.some (algebraMap ℚ Ω x) (algebraMap ℚ Ω y)
        ((E.map_nonsingular (algebraMap ℚ Ω).injective x y).mpr h) =
      Point.some (algebraMap ℚ Ω u) (algebraMap ℚ Ω v)
        ((E.map_nonsingular (algebraMap ℚ Ω).injective u v).mpr k) at he
    rw [Point.some.injEq] at he ⊢
    exact ⟨(algebraMap ℚ Ω).injective he.1, (algebraMap ℚ Ω).injective he.2⟩

theorem kummerPoint_rational :
    letI := weierstrassAction E Ω
    ∀ z : Point (E.baseChange Ω), z ∈ (weierstrassBasePoint E Ω).range ↔
      ∀ g : Ω ≃ₐ[ℚ] Ω, g • z = z := by
  letI := weierstrassAction E Ω
  intro z
  constructor
  · rintro ⟨x, rfl⟩
    exact weierstrassBasePoint_fixed E Ω x
  · intro h
    cases z with
    | zero => exact ⟨0, rfl⟩
    | some x y hp =>
      have xy (g : Ω ≃ₐ[ℚ] Ω) : g x = x ∧ g y = y := by
        have he := h g
        change Point.map (W' := E) g.toAlgHom (Point.some x y hp) = Point.some x y hp at he
        rw [Point.map_some, Point.some.injEq] at he
        exact he
      obtain ⟨u, rfl⟩ := rational_of_all_fixed x (fun g => (xy g).1)
      obtain ⟨v, rfl⟩ := rational_of_all_fixed y (fun g => (xy g).2)
      exact ⟨.some u v ((E.map_nonsingular (algebraMap ℚ Ω).injective u v).mp hp), rfl⟩

end
end Q484.Signed
